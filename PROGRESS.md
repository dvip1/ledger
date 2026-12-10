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
| M3 ingest without codec | DONE | conformance 21/21; crash-test PASS at 1k and 10k (raw journal) |
| M4 codec (implementation) | DONE | bit-exact selftest on 4 data kinds; 57.6 B/reading payload on a 2-decimal walk; encode 1.7 µs, decode 1.5 µs (measured, `--bench`) |
| M4 codec theorems C1-C7 | todo | |
| M5 pages/sealing/recovery | DONE (no thread 2, see DEVIATIONS) | crash-test PASS at 1k (1 m) and 10k (2 m) |
| M6 storage proofs | todo | |

## Measured numbers (dev machine: 16 threads, Fedora, kernel 7.x; NOT the Lightsail box)
- M1 (health + 204 for data, dummy register): judge `-tokens` load, server pinned to 2 cores at
  CPUQuota=200%:
  - 5,000 devices × 30 s: 150,004 requests, 0 failed, p99 0.3 ms, **6.7 µs server CPU/request** (measured)
  - 20,000 devices × 30 s: 600,126 requests, 0 failed, p99 2.1 ms, **5.2 µs server CPU/request** (measured)
  - CPU = utime+stime of the server process; loopback softirq charged to the sender is not included.

- M3 (raw journal), 20,000 devices, steady state: 11.6 µs server CPU per reading (measured).
- Lean batch path alone (`--bench`, 1000 devices × 20 rounds, includes OpenSSL GCM): 2.4 µs/request
  raw storage; 3.8 µs/request with the codec (measured).
- M5, 10,000 devices × 2 min + crash: PASS. ingest p99 1.7 ms, query p99 1.8 ms, restart to healthy
  0.87 s, ./data 86,536,527 B / 1,359,923 accepted = **63.6 B/reading** (measured; 2-minute run, so
  the two 288-B reset records per device weigh ~4 B/reading).

## Theorems (checked by `tools/check_proofs.sh`; no `sorry` anywhere in Proofs/)
| Id | Lean name | Status |
|---|---|---|
| C1 zigzag roundtrip | `unzigzag_zigzag` | PROVED (uses `bv_decide` native axiom) |
| C2 wrapping delta | `add_sub_wrap` | PROVED |
| C3 scale check sound | `decodeVal_scaleOk`, `scaleOkPacked_sound`, `findScale_sound`, `pow10Tab_get` | PROVED |
| C4 exact JSON (`pushScaled` parses back) | — | NOT PROVED (Spec.Json.parseDecimal written) |
| C5 bit I/O refinement | — | NOT PROVED |
| C6 record roundtrip | — | NOT PROVED (tested bit-exact: `--selftest`, 4 data kinds) |
| C7 stream roundtrip | — | NOT PROVED (tested) |
| P1+P2+R1 step: accepted ⇒ 301 B, v1, registered, not revoked, opens under Lean GCM spec with current key, ts > lastTs | `checkPacket_accepted`, `gcmOpenPkt_some` | PROVED |
| O3 revoked ⇒ never accepted | `revoked_never_accepted` | PROVED |
| O1 owner-only reads | `ownedDev_owner` | PROVED |
| R1 full (lastTs updated, across crashes), R2 | — | NOT PROVED |
| O2, A1 | — | NOT PROVED |
| J1 torn tails, J2 retirement safe, W3, W4, Q1 | — | NOT PROVED (crash-tested with the judge) |
| H1, H2 HTTP framing | — | NOT PROVED |

## Known bugs
none recorded.

## Next step
M3: packet parse, OpenSSL GCM leaf, fleet state, catalog, auth, journal, /latest, /readings.
