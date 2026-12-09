# Ledger: progress

Resume from this file alone. Build: `./build.sh` (exe) / `./build.sh proofs` (Spec + Proofs).
Run: `./bin/ledger 18080` (port 8080 is taken on the dev machine). Judge binary is built from the
read-only repo with `go build -o $SCRATCH/judge .` in /home/dvip/Projects/load_generator_as_a_logger.
Load + CPU measurement: `tools/load.sh N DURATION` (server in a user systemd scope, CPUQuota=200%,
taskset 0,1; judge on cores 4-15).

## Milestones
| # | Status | Evidence |
|---|---|---|
| M0 box facts | SKIPPED | cannot be done from the dev machine (no Lightsail box) |
| M1 transport skeleton | DONE | see numbers below |
| M2 spec files | todo | |
| M3 ingest without codec | todo | |
| M4 codec | todo | |
| M5 pages/sealing/recovery | todo | |
| M6 storage proofs | todo | |

## Measured numbers (dev machine: 16 threads, Fedora, kernel 7.x; NOT the Lightsail box)
- M1 (health + 204 for data, dummy register): judge `-tokens` load, server pinned to 2 cores at
  CPUQuota=200%:
  - 5,000 devices × 30 s: 150,004 requests, 0 failed, p99 0.3 ms, **6.7 µs server CPU/request** (measured)
  - 20,000 devices × 30 s: 600,126 requests, 0 failed, p99 2.1 ms, **5.2 µs server CPU/request** (measured)
  - CPU = utime+stime of the server process; loopback softirq charged to the sender is not included.

## Theorems
none yet.

## Known bugs
none recorded.

## Next step
M3: packet parse, OpenSSL GCM leaf, fleet state, catalog, auth, journal, /latest, /readings.
