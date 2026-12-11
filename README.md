# Ledger

A LoggerBench server written in Lean 4, with a small C shell around io_uring. Loggers send one
encrypted 301-byte reading per second; Ledger authenticates it, compresses it to about 60 bytes and
stores it so a crash loses nothing that was acknowledged. Part of the code that decides what is
accepted and what comes back is proved correct in Lean.

```
./build.sh                 # Lean -> C -> bin/ledger (needs elan, gcc, liburing, libssl)
./bin/ledger --selftest    # C leaves vs. their Lean references, codec round trips
./bin/ledger 8080 ./data   # serve; dashboard at http://host:8080/
tools/check_proofs.sh      # check every proof, list each theorem with its axioms
sudo ./setup.sh            # fresh Ubuntu 24.04 box: packages, sysctls, swap, systemd unit
```

## How it works

```
 C (509 lines, trusted)                    Lean (pure except page reads, scrypt, RNG)
 ┌──────────────────────────┐   one call   ┌───────────────────────────────────────────┐
 │ io_uring: accept, recv,  │ ───────────▶ │ lg_batch(world, bytes of all connections) │
 │ send, write; 100 ms tick │   per loop   │   HTTP framing, auth, GCM open (OpenSSL), │
 │                          │ ◀─────────── │   codec, page sealing, responses          │
 │ writes files, then sends │  responses + │                                           │
 └──────────────────────────┘  file bytes  └───────────────────────────────────────────┘
```

One thread. Every loop iteration hands all received bytes to Lean, which returns the responses and
the bytes to append to the files. C writes every file first and sends responses only afterwards,
so a `2xx` is never sent for a reading that is not in the page cache. A failed write ends the
process, and the restart recovers from the files.

Storage, in `data/`:

| File | Content |
|---|---|
| `journal/seg-N` | every accepted reading as a compressed record, in CRC32C-framed batches |
| `pages.dat` | sealed pages: up to 4 KB of one device's records |
| `pages.idx` | 48 bytes per page: device, first sequence number, count, time range, CRC |
| `catalog.log` | users, tokens, devices (framed, CRC32C) |

A device's open page is sealed at 4 KB, after 120 s, or when the server has been quiet for 5 s.
Journal segments whose records are all in sealed pages are deleted. Restart reads the index, then
replays the journal tail; a torn last frame is cut off.

The codec stores each sensor as a decimal (`23.45` is the integer 2345 at scale 2) when, and only
when, that decimal turns back into exactly the float32 bits that were sent. It codes the change from
the previous reading with an adaptive Rice code. Values that are not short decimals (NaN, random
bits) are stored raw. Every 8th page starts with a self-contained record, so a query never decodes
more than 8 pages.

## What is proved

The theorems are about the functions the binary runs, not about a model of them.
`tools/check_proofs.sh` fails the build if any theorem uses `sorry` or an unexpected axiom; the
dashboard's Proofs page is generated from the same output.

| Guarantee | Theorem | |
|---|---|---|
| Zigzag mapping is lossless | `unzigzag_zigzag` | proved (`bv_decide`) |
| Wrapping deltas add back to the value | `add_sub_wrap` | proved |
| A value stored as a decimal decodes to the exact same bits | `decodeVal_scaleOk`, `scaleOkPacked_sound`, `findScale_sound` | proved |
| An accepted reading is 301 bytes, version 1, from a registered device on an unrevoked token, opens under the Lean AES-GCM spec with that device's key, and is newer than its last reading | `checkPacket_accepted` | proved |
| A revoked token's devices never get a reading accepted | `revoked_never_accepted` | proved |
| A user only reaches devices registered with their own tokens | `ownedDev_owner` | proved |
| Bit writer and reader agree: n ≤ 57 bits written come back unchanged | `readBits_wr` | proved |
| A whole record decodes back bit-exactly: timestamp, next codec state, and 64 values that render to exactly the float32 bits the device sent | `record_rt`, `record_roundtrip` | proved |
| A device's stream of records, anywhere in a byte array, decodes in order to its readings | `stream_roundtrip` | proved (models the page loop) |
| After an accept the device's newest timestamp is the packet's and strictly larger; replays are rejected | `accept_advances`, `replay_rejected` | proved (in-process; not across restarts) |
| Frames written to the journal are all recovered, in order, whatever torn or garbage bytes follow | `torn_tail_safe` | proved (C CRC leaf trusted) |
| Retirement bound is at or below every open page's journal segment | `minOpenSeg_le` | proved (one step, not the invariant across batches) |
| Encoding a reading touches only that device's codec state | `encodeRecord_frame` | proved |
| Within a batch, each device's sealed pages plus open page decode, through the `/readings` page decoder started from `emptyState`, to exactly its accepted readings in order, bit-exact | `query_readback`, `batch_readback`, `decodePage_streamK` | proved (crash-free; device starts the batch with an empty open page and an invalidated codec state; page walk and IO reads of `readingsBody` not covered) |
| `scan`'s age and quiet seals also lose, duplicate or reorder nothing | `storage_full` | proved (crash-free) |
| Recovery skips journal records already in sealed pages; each sealed-page index entry restores its device's sequence number and newest timestamp | `replay_below_sealed`, `applyIdxEntry_ok`, `applyIdx_other` | proved (per step) |
| After a crash, replaying the journal from the state the sealed-page index gives restores every device's sequence number, newest timestamp and open page to the live values | `crash_recovery` | proved, given that the index-derived state is the live state at the device's last sealed record (not yet proved from the live side) |
| The same with `scan`'s age and quiet seals during the run | `query_readback_full` | proved (crash-free; page walk of `readingsBody` not covered) |
| Each seal's index entry continues the device's record numbering, so applying it at recovery restores the live sequence number and newest timestamp after that seal | `seal_then_apply`, `fullRun_omInv` | proved (one seal at a time) |
| Over any run of readings and scans, the sealed-page index entries the run writes, applied at recovery (all valid, wherever they sit), give every device its live sealed record count, and its live newest timestamp when its open page is empty; `recover`'s `applyIdx` computes the same world | `fullRun_chains`, `applyIdx_applyN`, `applyN_add` | proved (one run from a related start); the recovered newest timestamp is the one at the device's last seal (`sealTs`) |
| After a crash, replaying one journal segment (any torn tail, scans between batches) from the index-derived state restores every device's sequence number, newest timestamp and open page to the live values | `crash_segment`, `crash_recoveryG` | proved for one segment, given the live history invariants, the index-derived state related to the live one, and J2 at the crash (not yet derived from the batch loop, the durability cut, or several segments) |
| From the live history since a journal segment began, plus J2 at the crash, the index-derived state meets exactly the starting conditions `crash_recovery` needs | `fullRun_hist`, `crash_hyps_all`, `open_after_base` | proved (base segment condition assumed; `crash_recovery` itself still over scan-free batches) |
| Each device's open page is exactly its last `omCount` records, in order | `fullRun_open`, `applyEvent_open` | proved (live side) |
| Unused codec-state bytes stay zero | `EncInv`, `liveRun_encInv`, `scan_encInv`, `applyEvent_encInv` | proved |
| `/readings` returns exactly the acknowledged readings in range | — | not proved end to end; checked by the judge's audit |
| Replaying the journal after a crash restores every device's sequence number and newest timestamp | `replay_segment`, `recovered_lastTs_seq` | proved (journal part; index step proved per entry, not chained) |
| Retirement never deletes a journal segment that holds an unsealed record | `J2Inv`, `appendReading_J2`, `scan_J2`, `sealPage_J2`, `applyEvent_J2` | proved (invariant) |
| Within a batch no record is lost, duplicated or reordered between open and sealed pages | `storage_run` | proved (crash-free, data batches) |
| Rendered decimals parse back to exactly the mantissa and scale | `parseDecimal_pushScaled` | proved |
| Re-registration moves the device and its history to the new owner and locks out the old one | `devReg_transfer` | proved |
| Access tokens verify only with the server's HMAC, unexpired, for the user they name | `verifyAccess_sound` | proved |
| Crash safety end to end (every acked reading returned after any crash) | — | not proved; own crash fuzzer (kill -9 at random points, torn tails, 100+ restarts) and judge `-crash-test` (80k devices) pass |
| HTTP framing matches the spec subset in `Spec/Http.lean` | — | not proved |

Trusted, not proved: the Lean compiler and runtime, the C loop, OpenSSL AES-GCM and the CRC32C
instruction (both compared against Lean references on every `--selftest`), and Linux.

## Numbers

Measured on a 16-thread development machine with the server limited to 2 cores (`CPUQuota=200%`,
`taskset 0,1`) and the judge on other cores. **Not measured on the Lightsail box.**

| Run | Result |
|---|---|
| Conformance | 21/21 |
| 30,000 devices, 60 s | PASS, 13.5 µs server CPU per reading, 41% of one core, ingest p99 11 ms |
| 60,000 devices, 60 s | PASS, 9.9 µs per reading, 59% of one core, ingest p99 43-219 ms (judge-side; server-side p99 0.6 ms) |
| 80,000 devices, 1 min, crash test (SQPOLL ring) | PASS, ingest p99 52 ms, query p99 46 ms, back up in 5.4 s |
| 100,000 devices, 1 min, crash test | FAIL (both cores at quota) |
| 40,000 devices, 1 min, crash test | PASS, back up in 2.0 s, 69 B stored per reading |
| 10,000 devices, 2 min, crash test | PASS, back up in 0.9 s, 64 B stored per reading, query p99 1.8 ms |

## Layout

`Ledger/` server (Lean), `c/` io_uring loop and crypto leaves, `Spec/` the contract written as Lean
definitions, `Proofs/` theorems, `web/` dashboard (embedded in the binary), `tools/` load, crash and
proof scripts, `docs/DEVIATIONS.md` where this differs from the design and why, `PROGRESS.md`
status and next steps.
