# Deviations from the design (agent_ideas/3)

Each entry: what the design said, what Ledger does, and why.

1. **Port.** The design and judge default to 8080. On the dev machine port 8080 is held by an
   unrelated process, so all local runs use `18080` (`./bin/ledger 18080`). The binary takes the
   port as its first argument and defaults to 8080 on the target box.
2. **Exported batch function takes owned arguments.** Lean 4.36 refuses `@&` (borrowed) parameters
   on `@[export]` functions. `lg_batch` takes `inp`/`offs` owned; C hands over its references.
   No behaviour change.
3. **Link with gcc, not lake's bundled clang.** As in soonhokong's build, lake only emits C;
   `build.sh` compiles it and `c/*.c` with system gcc (`-O3 -march=native`) and links liburing and
   OpenSSL from the system. Lake's own link step is unused.
4. **Keyframes are reset records, not state snapshots.** The design puts a 392-byte codec-state
   snapshot in every 8th page and recovers each device's codec state by decoding from its last
   keyframe. Ledger instead marks a record as *reset* (1 flag bit): it is encoded against the null
   state, with every column absolute (4-bit scale + 32-bit value). Every 8th page starts with one,
   and a device's codec state simply starts invalid after a restart, so its next record is a reset.
   Recovery therefore never decodes values: it only decodes timestamps of journal records (to
   restore `lastTs`). Cost: one ~290-byte record per device per restart. W3 gets simpler (no state
   agreement across a crash is needed).
5. **No thread 2.** Sealed pages are written by the C loop on thread 1 in the same batch, right after
   the journal (`write()` to the page cache, a few KB per batch). Queries also run on thread 1:
   they decode at most 8 sealed pages plus the open page (~1 ms at the judge's query sizes). This
   removes the pending-page state and the cross-thread messages. Revisit if query p99 or thread-1
   CPU becomes the limit.
6. **Write order is catalog, journal, pages.dat, pages.idx, then segment unlinks**, all before any
   send. A page may therefore contain a record whose 2xx was never sent (crash after the page write,
   before the sends). That reading was really sent by the device, so it is not a corrupt or extra
   reading for the audit; it just becomes durable without an ack.
7. **Write failure = process exit**, not 503 + undo. C exits on any failed `write()`; no response of
   that batch is sent and the restart recovers from the files. The undo log of the design is not
   needed, and R2 needs no undo case.
8. **`/latest` renders from the codec state** (each column keeps its last (scale, k) or raw bits),
   and decodes the last record only when the state is invalid after a restart.
9. **SQPOLL ring by default.** The design has one C thread doing all socket work. Measured on the
   dev box: in that mode (DEFER_TASKRUN ring) the thread saturates at ~75k requests/s
   (~6 µs Lean + ~7 µs kernel loopback TCP per request), so the judge fails at 80k devices
   (p50 1.05 s). With `IORING_SETUP_SQPOLL` a kernel thread of the same process (same cgroup, so it
   counts against the 2-core quota) does submission and the socket work: 80k devices pass with
   ingest p99 52 ms. The cost is CPU: at 60k it uses 136% of one core instead of 60% (the SQ thread
   polls while busy and sleeps after 50 ms idle). `LEDGER_SQPOLL=0` restores the plain ring; if the
   kernel refuses SQPOLL the server falls back by itself.
