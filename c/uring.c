/* Ledger transport: a single-threaded io_uring loop that only moves bytes.
 *
 * Trusted (T1, T2 in verification.md). Its duties:
 *   - accept connections, receive bytes, pass every connection's unconsumed bytes to Lean
 *     unchanged and in order (one call to lg_batch per loop iteration);
 *   - write the batch's file bytes (pages.dat, pages.idx, catalog.log, journal) in full
 *     BEFORE submitting any send of that batch (durability rule: 2xx only after write());
 *   - send Lean's response bytes unchanged.
 * On any failed file write the process exits: no response of that batch is ever sent.
 */
#define _GNU_SOURCE
#include <lean/lean.h>
#include <liburing.h>
#include <errno.h>
#include <fcntl.h>
#include <netinet/in.h>
#include <netinet/tcp.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <time.h>
#include <unistd.h>

#define MAX_CONN 65536
#define BUF_SZ 8192
#define NBUF 2048
#define BGID 7
#define MAX_IN (1u << 20)
#define TICK_MS 100

enum { UD_ACCEPT = 1, UD_RECV = 2, UD_SEND = 3 };
#define UD(t, idx, gen) (((uint64_t)(t) << 56) | ((uint64_t)((gen) & 0xffffff) << 32) | (uint32_t)(idx))
#define UD_T(u) ((int)((u) >> 56))
#define UD_GEN(u) ((uint32_t)(((u) >> 32) & 0xffffff))
#define UD_IDX(u) ((uint32_t)(u))

typedef struct {
  uint8_t *p;
  uint32_t len, cap;
} buf_t;

typedef struct {
  int active, closing, recv_armed, sending, dirty, close_after;
  uint32_t gen;
  buf_t in, out, pend;
  uint32_t out_sent;
} conn_t;

static conn_t *conns;
static struct io_uring ring;
static struct io_uring_buf_ring *br;
static uint8_t *bufs;
static int listen_fd = -1;
static int fd_catalog = -1, fd_journal = -1, fd_pages = -1, fd_pidx = -1, fd_pages_rd = -1;
static uint32_t cur_seg = 0, low_seg = 0;
static char data_dir[512];

/* --- the Lean side ------------------------------------------------------------------- */
extern lean_object *lg_batch(lean_object *w, lean_obj_arg inp, lean_obj_arg offs, uint64_t now,
                             uint64_t ms, lean_object *io);

static void die(const char *what) {
  perror(what);
  _exit(1);
}

static void buf_reserve(buf_t *b, uint32_t extra) {
  if (b->len + extra <= b->cap) return;
  uint32_t cap = b->cap ? b->cap : 512;
  while (cap < b->len + extra) cap *= 2;
  b->p = realloc(b->p, cap);
  if (!b->p) die("realloc");
  b->cap = cap;
}
static void buf_append(buf_t *b, const uint8_t *s, uint32_t n) {
  buf_reserve(b, n);
  memcpy(b->p + b->len, s, n);
  b->len += n;
}

static uint64_t mono_ms(void) {
  struct timespec ts;
  clock_gettime(CLOCK_MONOTONIC, &ts);
  return (uint64_t)ts.tv_sec * 1000 + ts.tv_nsec / 1000000;
}
static uint64_t unix_s(void) { return (uint64_t)time(NULL); }

static struct io_uring_sqe *sqe_get(void) {
  struct io_uring_sqe *s = io_uring_get_sqe(&ring);
  if (!s) {
    io_uring_submit(&ring);
    s = io_uring_get_sqe(&ring);
    if (!s) die("io_uring_get_sqe");
  }
  return s;
}

static void arm_accept(void) {
  struct io_uring_sqe *s = sqe_get();
  io_uring_prep_multishot_accept(s, listen_fd, NULL, NULL, 0);
  io_uring_sqe_set_data64(s, UD(UD_ACCEPT, 0, 0));
}

static void arm_recv(int fd) {
  conn_t *c = &conns[fd];
  struct io_uring_sqe *s = sqe_get();
  io_uring_prep_recv_multishot(s, fd, NULL, 0, 0);
  s->flags |= IOSQE_BUFFER_SELECT;
  s->buf_group = BGID;
  io_uring_sqe_set_data64(s, UD(UD_RECV, fd, c->gen));
  c->recv_armed = 1;
}

static void submit_send(int fd) {
  conn_t *c = &conns[fd];
  struct io_uring_sqe *s = sqe_get();
  io_uring_prep_send(s, fd, c->out.p + c->out_sent, c->out.len - c->out_sent, MSG_NOSIGNAL);
  io_uring_sqe_set_data64(s, UD(UD_SEND, fd, c->gen));
  c->sending = 1;
}

static void maybe_free(int fd) {
  conn_t *c = &conns[fd];
  if (!c->closing || c->recv_armed || c->sending) return;
  close(fd);
  c->active = 0;
  c->dirty = 0;
  c->in.len = c->out.len = c->pend.len = 0;
  c->out_sent = 0;
  /* keep the buffers allocated for the next connection on this fd */
}

static void conn_close(int fd) {
  conn_t *c = &conns[fd];
  if (!c->active || c->closing) return;
  c->closing = 1;
  shutdown(fd, SHUT_RDWR); /* completes the armed multishot recv */
  maybe_free(fd);
}

/* queue response bytes on a connection */
static void conn_send(int fd, const uint8_t *p, uint32_t n) {
  conn_t *c = &conns[fd];
  if (!c->active || c->closing || n == 0) return;
  if (c->sending) {
    buf_append(&c->pend, p, n);
    return;
  }
  c->out.len = 0;
  c->out_sent = 0;
  buf_append(&c->out, p, n);
  submit_send(fd);
}

static void on_send(int fd, int res) {
  conn_t *c = &conns[fd];
  c->sending = 0;
  if (res < 0) {
    if (res == -EINTR || res == -EAGAIN) {
      submit_send(fd);
      return;
    }
    conn_close(fd);
    maybe_free(fd);
    return;
  }
  c->out_sent += (uint32_t)res;
  if (c->out_sent < c->out.len) {
    submit_send(fd);
    return;
  }
  c->out.len = 0;
  c->out_sent = 0;
  if (c->pend.len) {
    buf_t t = c->out;
    c->out = c->pend;
    c->pend = t;
    c->pend.len = 0;
    submit_send(fd);
    return;
  }
  if (c->close_after) conn_close(fd);
  maybe_free(fd);
}

static void on_recv(int fd, struct io_uring_cqe *cqe) {
  conn_t *c = &conns[fd];
  int res = cqe->res;
  int more = cqe->flags & IORING_CQE_F_MORE;
  if (cqe->flags & IORING_CQE_F_BUFFER) {
    uint32_t bid = cqe->flags >> IORING_CQE_BUFFER_SHIFT;
    if (res > 0 && !c->closing) {
      if (c->in.len + (uint32_t)res > MAX_IN) {
        conn_close(fd);
      } else {
        buf_append(&c->in, bufs + (size_t)bid * BUF_SZ, (uint32_t)res);
        if (!c->dirty) c->dirty = 1;
      }
    }
    io_uring_buf_ring_add(br, bufs + (size_t)bid * BUF_SZ, BUF_SZ, bid, io_uring_buf_ring_mask(NBUF), 0);
    io_uring_buf_ring_advance(br, 1);
  }
  if (!more) {
    c->recv_armed = 0;
    if (res == 0 || (res < 0 && res != -ENOBUFS) || c->closing) {
      conn_close(fd);
      maybe_free(fd);
    } else {
      arm_recv(fd);
    }
  }
}

static void on_accept(int res, int more) {
  if (!more) arm_accept();
  if (res < 0) return;
  int fd = res;
  if (fd >= MAX_CONN) {
    close(fd);
    return;
  }
  int one = 1;
  setsockopt(fd, IPPROTO_TCP, TCP_NODELAY, &one, sizeof one);
  conn_t *c = &conns[fd];
  c->active = 1;
  c->closing = c->recv_armed = c->sending = c->dirty = c->close_after = 0;
  c->gen++;
  c->in.len = c->out.len = c->pend.len = 0;
  c->out_sent = 0;
  arm_recv(fd);
}

/* --- files --------------------------------------------------------------------------- */
static void write_all(int fd, const uint8_t *p, size_t n) {
  while (n) {
    ssize_t r = write(fd, p, n);
    if (r < 0) {
      if (errno == EINTR) continue;
      die("write");
    }
    p += r;
    n -= (size_t)r;
  }
}

static int open_append(const char *name) {
  char path[700];
  snprintf(path, sizeof path, "%s/%s", data_dir, name);
  int fd = open(path, O_WRONLY | O_APPEND | O_CREAT | O_CLOEXEC, 0644);
  if (fd < 0) die(path);
  return fd;
}

static void open_segment(uint32_t seg) {
  char name[64];
  snprintf(name, sizeof name, "journal/seg-%08u", seg);
  if (fd_journal >= 0) close(fd_journal);
  fd_journal = open_append(name);
  cur_seg = seg;
}

static void retire_below(uint32_t seg) {
  while (low_seg < seg && low_seg < cur_seg) {
    char path[700];
    snprintf(path, sizeof path, "%s/journal/seg-%08u", data_dir, low_seg);
    if (unlink(path) < 0 && errno != ENOENT) die("unlink");
    low_seg++;
  }
}

static inline uint32_t rd32(const uint8_t *p) {
  uint32_t v;
  memcpy(&v, p, 4);
  return v;
}

static inline const uint8_t *ba(lean_object *o) { return lean_sarray_cptr(o); }
static inline size_t ba_len(lean_object *o) { return lean_sarray_size(o); }

/* BatchOut field order must match Ledger/Server.lean `BatchOut`. */
enum { BO_RESP, BO_ROFFS, BO_JOURNAL, BO_CATALOG, BO_PAGES, BO_PIDX, BO_CTL };

static lean_object *g_world;
static int32_t *dirty_list;

static uint32_t ndirty;
static void mark_dirty(int fd) {
  conn_t *c = &conns[fd];
  if (c->dirty == 1) {
    c->dirty = 2; /* queued */
    dirty_list[ndirty++] = fd;
  }
}

static void call_lean(void) {
  size_t total = 0;
  uint32_t n = 0;
  for (uint32_t i = 0; i < ndirty; i++) {
    int fd = dirty_list[i];
    conn_t *c = &conns[fd];
    if (!c->active || c->closing || c->in.len == 0) {
      c->dirty = 0;
      continue;
    }
    dirty_list[n++] = fd;
    total += c->in.len;
  }
  ndirty = n;
  lean_object *inp = lean_alloc_sarray(1, total, total);
  lean_object *offs = lean_alloc_sarray(1, (size_t)n * 12, (size_t)n * 12);
  uint8_t *ip = lean_sarray_cptr(inp), *op = lean_sarray_cptr(offs);
  uint32_t pos = 0;
  for (uint32_t i = 0; i < n; i++) {
    conn_t *c = &conns[dirty_list[i]];
    memcpy(ip + pos, c->in.p, c->in.len);
    uint32_t rec[3] = {(uint32_t)dirty_list[i], pos, c->in.len};
    memcpy(op + 12 * i, rec, 12);
    pos += c->in.len;
    c->dirty = 0;
  }
  lean_object *res = lg_batch(g_world, inp, offs, unix_s(), mono_ms(), lean_io_mk_world());
  if (!lean_io_result_is_ok(res)) {
    lean_io_result_show_error(res);
    _exit(1);
  }
  lean_object *pair = lean_io_result_get_value(res);
  g_world = lean_ctor_get(pair, 0);
  lean_object *out = lean_ctor_get(pair, 1);
  lean_inc(g_world);
  lean_inc(out);
  lean_dec(res);

  lean_object *resp = lean_ctor_get(out, BO_RESP), *roffs = lean_ctor_get(out, BO_ROFFS);
  lean_object *jr = lean_ctor_get(out, BO_JOURNAL), *cat = lean_ctor_get(out, BO_CATALOG);
  lean_object *pg = lean_ctor_get(out, BO_PAGES), *pi = lean_ctor_get(out, BO_PIDX);
  lean_object *ctl = lean_ctor_get(out, BO_CTL);

  /* 1. durability: every file byte of this batch is written before any send.
   *    Order: catalog, journal, then pages.dat before pages.idx (an index entry must never point at
   *    a page that is not complete), then segment retirement. */
  if (ba_len(cat)) write_all(fd_catalog, ba(cat), ba_len(cat));
  uint32_t retire = low_seg;
  if (ba_len(ctl) >= 8) {
    uint32_t seg = rd32(ba(ctl));
    retire = rd32(ba(ctl) + 4);
    if (seg != cur_seg) open_segment(seg);
  }
  if (ba_len(jr)) write_all(fd_journal, ba(jr), ba_len(jr));
  if (ba_len(pg)) write_all(fd_pages, ba(pg), ba_len(pg));
  if (ba_len(pi)) write_all(fd_pidx, ba(pi), ba_len(pi));
  retire_below(retire);

  /* 2. responses */
  const uint8_t *rp = ba(resp), *rq = ba(roffs);
  size_t nr = ba_len(roffs) / 16;
  uint32_t rpos = 0;
  for (size_t i = 0; i < nr; i++) {
    uint32_t fd = rd32(rq + 16 * i), consumed = rd32(rq + 16 * i + 4), rlen = rd32(rq + 16 * i + 8),
             flags = rd32(rq + 16 * i + 12);
    if (fd >= MAX_CONN) continue;
    conn_t *c = &conns[fd];
    if (consumed > c->in.len) consumed = c->in.len;
    if (consumed) {
      memmove(c->in.p, c->in.p + consumed, c->in.len - consumed);
      c->in.len -= consumed;
    }
    if (rlen && (size_t)rpos + rlen <= ba_len(resp)) conn_send((int)fd, rp + rpos, rlen);
    rpos += rlen;
    if (flags & 1) {
      c->close_after = 1;
      if (!c->sending) conn_close((int)fd);
      maybe_free((int)fd);
    }
  }
  lean_dec(out);
  ndirty = 0;
}

/* --- entry point (called from Lean main) --------------------------------------------- */
LEAN_EXPORT lean_obj_res lg_run(lean_obj_arg world, b_lean_obj_arg dir, uint32_t port, uint32_t seg,
                                uint32_t lowseg, lean_obj_arg io) {
  (void)io;
  g_world = world;
  snprintf(data_dir, sizeof data_dir, "%s", lean_string_cstr(dir));
  signal(SIGPIPE, SIG_IGN);

  char jdir[600];
  snprintf(jdir, sizeof jdir, "%s/journal", data_dir);
  mkdir(data_dir, 0755);
  mkdir(jdir, 0755);
  fd_catalog = open_append("catalog.log");
  fd_pages = open_append("pages.dat");
  fd_pidx = open_append("pages.idx");
  {
    char path[700];
    snprintf(path, sizeof path, "%s/pages.dat", data_dir);
    fd_pages_rd = open(path, O_RDONLY | O_CLOEXEC);
    if (fd_pages_rd < 0) die("pages.dat");
  }
  low_seg = lowseg;
  open_segment(seg);

  conns = calloc(MAX_CONN, sizeof(conn_t));
  dirty_list = calloc(MAX_CONN, sizeof(int32_t));

  struct io_uring_params p;
  memset(&p, 0, sizeof p);
  p.flags = IORING_SETUP_SINGLE_ISSUER | IORING_SETUP_DEFER_TASKRUN | IORING_SETUP_COOP_TASKRUN |
            IORING_SETUP_CQSIZE | IORING_SETUP_SUBMIT_ALL;
  p.cq_entries = 16384;
  /* After a kill -9 the old ring's memory is released asynchronously; a quick restart can see
     ENOMEM for a moment. Retry for up to 10 s instead of dying. */
  int rc = -ENOMEM;
  for (int attempt = 0; attempt < 100; attempt++) {
    struct io_uring_params q = p;
    rc = io_uring_queue_init_params(4096, &ring, &q);
    if (rc != -ENOMEM && rc != -EAGAIN) { p = q; break; }
    if (attempt == 0) fprintf(stderr, "ledger: io_uring_queue_init: %s, retrying\n", strerror(-rc));
    usleep(100 * 1000);
  }
  if (rc < 0) {
    errno = -rc;
    die("io_uring_queue_init");
  }
  bufs = aligned_alloc(4096, (size_t)NBUF * BUF_SZ);
  if (!bufs) die("bufs");
  for (int attempt = 0; attempt < 100; attempt++) {
    br = io_uring_setup_buf_ring(&ring, NBUF, BGID, 0, &rc);
    if (br || (rc != -ENOMEM && rc != -EAGAIN)) break;
    usleep(100 * 1000);
  }
  if (!br) {
    errno = -rc;
    die("io_uring_setup_buf_ring");
  }
  for (int i = 0; i < NBUF; i++)
    io_uring_buf_ring_add(br, bufs + (size_t)i * BUF_SZ, BUF_SZ, i, io_uring_buf_ring_mask(NBUF), i);
  io_uring_buf_ring_advance(br, NBUF);

  listen_fd = socket(AF_INET, SOCK_STREAM | SOCK_CLOEXEC, 0);
  int one = 1;
  setsockopt(listen_fd, SOL_SOCKET, SO_REUSEADDR, &one, sizeof one);
  struct sockaddr_in a;
  memset(&a, 0, sizeof a);
  a.sin_family = AF_INET;
  a.sin_port = htons((uint16_t)port);
  a.sin_addr.s_addr = htonl(INADDR_ANY);
  if (bind(listen_fd, (struct sockaddr *)&a, sizeof a) < 0) die("bind");
  if (listen(listen_fd, 4096) < 0) die("listen");
  arm_accept();
  fprintf(stderr, "ledger: listening on :%u\n", port);

  uint64_t last_tick = mono_ms();
  for (;;) {
    struct io_uring_cqe *cqe;
    struct __kernel_timespec ts = {.tv_sec = 0, .tv_nsec = 20 * 1000000};
    rc = io_uring_submit_and_wait_timeout(&ring, &cqe, 1, &ts, NULL);
    if (rc < 0 && rc != -ETIME && rc != -EINTR) {
      errno = -rc;
      die("io_uring_wait");
    }
    unsigned head, seen = 0;
    io_uring_for_each_cqe(&ring, head, cqe) {
      uint64_t ud = cqe->user_data;
      seen++;
      int t = UD_T(ud);
      if (t == UD_ACCEPT) {
        on_accept(cqe->res, cqe->flags & IORING_CQE_F_MORE);
        continue;
      }
      uint32_t idx = UD_IDX(ud);
      if (idx >= MAX_CONN) continue;
      conn_t *c = &conns[idx];
      if ((c->gen & 0xffffff) != UD_GEN(ud)) {
        /* stale completion of an old connection on this slot: only recycle buffers */
        if (t == UD_RECV && (cqe->flags & IORING_CQE_F_BUFFER)) {
          uint32_t bid = cqe->flags >> IORING_CQE_BUFFER_SHIFT;
          io_uring_buf_ring_add(br, bufs + (size_t)bid * BUF_SZ, BUF_SZ, bid, io_uring_buf_ring_mask(NBUF), 0);
          io_uring_buf_ring_advance(br, 1);
        }
        continue;
      }
      if (t == UD_RECV) {
        on_recv((int)idx, cqe);
        if (c->dirty == 1) mark_dirty((int)idx);
      } else if (t == UD_SEND) {
        on_send((int)idx, cqe->res);
      }
    }
    io_uring_cq_advance(&ring, seen);
    uint64_t now = mono_ms();
    if (ndirty || now - last_tick >= TICK_MS) {
      if (now - last_tick >= TICK_MS) last_tick = now;
      call_lean();
    }
  }
  return lean_io_result_mk_ok(lean_box(0));
}

/* --- kind B shims called from Lean --------------------------------------------------- */

/* pread from pages.dat into a fresh ByteArray (len bytes, or fewer at EOF) */
LEAN_EXPORT lean_obj_res lg_pages_pread(uint64_t off, uint64_t len, lean_obj_arg io) {
  (void)io;
  lean_object *b = lean_alloc_sarray(1, 0, len);
  size_t got = 0;
  while (got < len) {
    ssize_t r = pread(fd_pages_rd, lean_sarray_cptr(b) + got, len - got, (off_t)(off + got));
    if (r < 0) {
      if (errno == EINTR) continue;
      break;
    }
    if (r == 0) break;
    got += (size_t)r;
  }
  lean_to_sarray(b)->m_size = got;
  return lean_io_result_mk_ok(b);
}
