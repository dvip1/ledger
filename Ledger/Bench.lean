import Ledger.Codec
import Ledger.Leaves
import Ledger.Server
import Ledger.Selftest
/-! `ledger --bench`: micro-benchmarks of hot-path pieces (compiled code). -/
namespace Ledger.Bench
open Codec Render

def loopScale (u : UInt32) (n : Nat) (acc : UInt32) : UInt32 :=
  match n with
  | 0 => acc
  | n+1 => match scaleOk (u + (n % 3).toUInt32) 2 with
    | some k => loopScale u n (acc + k.toUInt32)
    | none => loopScale u n acc

def loopScaleP (u : UInt32) (n : Nat) (acc : UInt64) : UInt64 :=
  match n with
  | 0 => acc
  | n+1 => loopScaleP u n (acc + scaleOkPacked (u + (n % 3).toUInt32) 2)

def loopEnc (st pt : ByteArray) (n : Nat) (acc : Nat) : Nat × ByteArray :=
  match n with
  | 0 => (acc, st)
  | n+1 =>
    let pt := set64 pt 0 (rd64 pt 0 + 1)
    let (r, st) := encodeRecord st 0 pt 0 ((rd64 pt 0).toInt64 - 1)
    loopEnc st pt n (acc + r.size)

def loopDec (b : ByteArray) (pos : Nat) (st out : ByteArray) (prev : Int64) (n : Nat) : Nat :=
  match n with
  | 0 => pos
  | n+1 =>
    match decodeRecord b pos st 0 prev (.emptyWithCapacity 400) with
    | some (p, st, out, t) => loopDec b p st out t n
    | none => 0

def loopCls (st pt : ByteArray) (n : Nat) (acc : UInt64) : UInt64 :=
  match n with
  | 0 => acc
  | n+1 =>
    let (ks, m) := classifyCols st pt 0 0 0 (.emptyWithCapacity 256) 0 64
    loopCls st pt n (acc + m + ks.size.toUInt64)

def loopCrc (b : ByteArray) (n : Nat) (acc : UInt32) : UInt32 :=
  match n with | 0 => acc | n+1 => loopCrc b n (crc32c b 0 b.size.toUSize acc)

def time (name : String) (n : Nat) (f : Unit → IO String) : IO Unit := do
  let t0 ← IO.monoNanosNow
  let r ← f ()
  let t1 ← IO.monoNanosNow
  IO.println s!"{name}: {(t1 - t0) / n} ns/op ({r})"

/-- A Go-client-like data request. -/
def dataReq (pkt : ByteArray) : ByteArray :=
  "POST /api/v1/logger/data HTTP/1.1\r\nHost: localhost:18080\r\nUser-Agent: Go-http-client/1.1\r\nContent-Length: 301\r\nContent-Type: application/octet-stream\r\nAccept-Encoding: gzip\r\n\r\n".toUTF8 ++ pkt

/-- Full Lean batch path: `nd` devices, `rounds` batches of one request per device. -/
def batchBench (nd rounds : Nat) : IO Unit := do
  let mut w : World := { secret := ByteArray.mk (Array.replicate 32 1) }
  w := w.applyEvent (.signup "a@b" (ByteArray.mk (Array.replicate 16 0)) (ByteArray.mk (Array.replicate 32 0)))
  w := w.applyEvent (.tokNew 0 (ByteArray.mk (Array.replicate 16 9)) "t")
  let mut s : UInt64 := 77
  let mut inputs : Array (ByteArray × ByteArray) := #[]
  let mut keys : Array ByteArray := #[]
  for d in [0:nd] do
    let key := (Selftest.bytes (s + d.toUInt64) 16).1
    keys := keys.push key
    w := w.applyEvent (.devReg (d.toUInt64 + 1000) 0 key 0 0 "x")
  for r in [0:rounds] do
    let mut inp := ByteArray.empty
    let mut offs := ByteArray.empty
    for d in [0:nd] do
      let mut pt := push64 .empty (1794728950 + r).toUInt64
      for c in [0:64] do
        s := Selftest.next s
        pt := push32 pt (Float.toFloat32 ((20.0 + c.toFloat + (s % 100).toFloat / 100.0))).toBits
      let aad := push64 (ByteArray.mk #[1]) (d.toUInt64 + 1000)
      let nonce := (Selftest.bytes s 12).1
      let req := dataReq (aad ++ nonce ++ Gcm.sealRef keys[d]! nonce aad pt)
      offs := push32 (push32 (push32 offs d.toUInt32) inp.size.toUInt32) req.size.toUInt32
      inp := inp ++ req
    inputs := inputs.push (inp, offs)
  let mut tot := 0
  let mut acc := 0
  for (inp, offs) in inputs do
    let t0 ← IO.monoNanosNow
    let (w', out) ← batch w inp offs 1794728999 0
    let t1 ← IO.monoNanosNow
    w := w'; tot := tot + (t1 - t0); acc := acc + out.resp.size
  IO.println s!"batch (data requests, {nd} devices x {rounds}): {tot / (nd * rounds)} ns/request; accepted {w.accepted} ({acc} resp bytes)"

def run : IO UInt32 := do
  let u := (Float.toFloat32 23.45).toBits
  time "scaleOk" 1000000 fun _ => pure (toString (loopScale u 1000000 0))
  time "scaleOkPacked" 1000000 fun _ => pure (toString (loopScaleP u 1000000 0))
  let mut pt := push64 .empty 1794728950
  for c in [0:64] do pt := push32 pt (Float.toFloat32 (20.0 + c.toFloat * 0.37)).toBits
  let (r0, st0) := encodeRecord emptyState 0 pt 0 0
  time "encodeRecord (same values, steady state)" 100000 fun _ => do
    let (acc, _) := loopEnc st0 pt 100000 0
    pure s!"{acc / 100000} B"
  time "classifyCols (64 values)" 100000 fun _ => pure (toString (loopCls st0 pt 100000 0))
  -- a stream of identical-value records to decode
  let mut b := r0
  let mut st := st0
  let mut p := pt
  for _ in [0:1000] do
    p := set64 p 0 (rd64 p 0 + 1)
    let (r, st') := encodeRecord st 0 p 0 ((rd64 p 0).toInt64 - 1)
    st := st'; b := b ++ r
  time "decodeRecord" 1001 fun _ => pure (toString (loopDec b 0 emptyState (.emptyWithCapacity 400) 0 1001))
  let blk := ByteArray.mk (Array.replicate 4096 7)
  time "crc32c 4 KiB" 10000 fun _ => pure (toString (loopCrc blk 10000 0))
  batchBench 1000 20
  return 0

end Ledger.Bench
