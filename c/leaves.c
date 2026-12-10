/* Kind A leaves (each has a Lean reference body in Ledger/Leaves.lean, checked by --selftest)
 * and kind B shims. */
#define _GNU_SOURCE
#include <lean/lean.h>
#include <openssl/evp.h>
#include <nmmintrin.h>
#include <stdint.h>
#include <string.h>
#include <sys/random.h>
#include <errno.h>

static EVP_CIPHER_CTX *g_ctx;
static EVP_CIPHER *g_gcm;

LEAN_EXPORT lean_obj_res lg_gcm_open_pkt(b_lean_obj_arg keys, size_t koff, b_lean_obj_arg b, size_t off) {
  lean_object *out = lean_alloc_sarray(1, 0, 264);
  if (koff + 16 > lean_sarray_size(keys) || off + 301 > lean_sarray_size(b)) return out;
  if (!g_ctx) {
    g_ctx = EVP_CIPHER_CTX_new();
    g_gcm = EVP_CIPHER_fetch(NULL, "AES-128-GCM", NULL);
  }
  const uint8_t *k = lean_sarray_cptr(keys) + koff, *p = lean_sarray_cptr(b) + off;
  uint8_t *pt = lean_sarray_cptr(out);
  int len = 0, fin = 0;
  EVP_CIPHER_CTX *c = g_ctx;
  if (EVP_DecryptInit_ex(c, g_gcm, NULL, k, p + 9) != 1) return out;
  if (EVP_DecryptUpdate(c, NULL, &len, p, 9) != 1) return out;
  if (EVP_DecryptUpdate(c, pt, &len, p + 21, 264) != 1) return out;
  if (EVP_CIPHER_CTX_ctrl(c, EVP_CTRL_GCM_SET_TAG, 16, (void *)(p + 285)) != 1) return out;
  if (EVP_DecryptFinal_ex(c, pt + len, &fin) != 1) return out;
  lean_to_sarray(out)->m_size = 264;
  return out;
}

LEAN_EXPORT uint32_t lg_crc32c(b_lean_obj_arg b, size_t off, size_t len, uint32_t crc) {
  size_t sz = lean_sarray_size(b);
  if (off > sz) len = 0;
  else if (len > sz - off) len = sz - off;
  const uint8_t *p = lean_sarray_cptr(b) + off;
  uint64_t c = (uint32_t)~crc;
  while (len >= 8) {
    uint64_t v;
    memcpy(&v, p, 8);
    c = _mm_crc32_u64(c, v);
    p += 8;
    len -= 8;
  }
  uint32_t c32 = (uint32_t)c;
  while (len--) c32 = _mm_crc32_u8(c32, *p++);
  return ~c32;
}

LEAN_EXPORT lean_obj_res lg_scrypt(b_lean_obj_arg pw, b_lean_obj_arg salt) {
  lean_object *out = lean_alloc_sarray(1, 32, 32);
  if (EVP_PBE_scrypt((const char *)lean_sarray_cptr(pw), lean_sarray_size(pw), lean_sarray_cptr(salt),
                     lean_sarray_size(salt), 1u << 14, 8, 1, 64u << 20, lean_sarray_cptr(out), 32) != 1)
    memset(lean_sarray_cptr(out), 0, 32);
  return out;
}

LEAN_EXPORT lean_obj_res lg_random(size_t n, lean_obj_arg io) {
  (void)io;
  lean_object *out = lean_alloc_sarray(1, n, n);
  size_t got = 0;
  while (got < n) {
    ssize_t r = getrandom(lean_sarray_cptr(out) + got, n - got, 0);
    if (r < 0) {
      if (errno == EINTR) continue;
      return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string("getrandom failed")));
    }
    got += (size_t)r;
  }
  return lean_io_result_mk_ok(out);
}

/* truncate(2): cut a torn tail off pages.dat / pages.idx during recovery (kind B). */
#include <unistd.h>
LEAN_EXPORT lean_obj_res lg_truncate(b_lean_obj_arg path, uint64_t len, lean_obj_arg io) {
  (void)io;
  if (truncate(lean_string_cstr(path), (off_t)len) != 0)
    return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string("truncate failed")));
  return lean_io_result_mk_ok(lean_box(0));
}

#include <time.h>
LEAN_EXPORT uint64_t lg_unix_now(lean_obj_arg io) { (void)io; return (uint64_t)time(NULL); }
