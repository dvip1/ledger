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
