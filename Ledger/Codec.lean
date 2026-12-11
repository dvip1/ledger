import Ledger.Bytes
import Ledger.Render
/-! DZR: decimal-scale, zigzag delta, adaptive Rice. A streaming per-device, per-column codec.

Codec state (one device): `stride` bytes = 8-byte header (byte 0: valid flag) + 64 columns of
12 bytes: prevK u32 | A u32 (Rice accumulator) | e u8 (scale 0..9, 15 = raw, 255 = none) | pad.

Record (bit string, LSB-first, padded to a byte):
```
bit  R                      1 = reset record (keyframe): state is ignored and rebuilt
R=1: ts raw 64 bits; then 64 × exception
R=0: ts: 0 → Δts = 1 | 1 v:4 → Δts = v+2 (v<15) | 1 1111 raw:64
     bit A: 1 = all columns regular; else mask:64 (bit c = column c is an exception)
     64 × (Rice_k(zigzag(k - prevK)) | exception)
exception := e:4 (0..9) L:6 zigzag(k):L | 1111 raw:32       (L = bit length of zigzag(k))
Rice_k(z) := q ones, 0, z mod 2^k (q = z >> k < 20) | 20 ones, z:32
```
Encoder and decoder share the state update (`adapt`, `kparam`), so after decoding a record the
decoder is in exactly the encoder's state (the property theorem C6 states). -/
namespace Ledger.Codec
open Render

def nCols : Nat := 64
def stride : Nat := 8 + 12 * nCols
def eNone : UInt8 := 255
def eRaw : UInt8 := 15
def initA : UInt32 := 512   -- kparam 512 = 4

/-! Bit writer. The writer state is three values `(buf, acc, n)`: `buf` holds finished bytes,
`acc` holds `n ≤ 64` pending bits (LSB-first). Helpers are `@[inline]` so the tuple never
allocates inside the tail-recursive loops below. -/
abbrev W := ByteArray × UInt64 × UInt64

@[inline] def wmask (width : UInt64) : UInt64 := (1 <<< width) - 1

/-- Append the low `width` (≤ 32) bits of `v`. -/
@[inline] def wr (w : W) (v width : UInt64) : W :=
  let (buf, acc, n) := w
  if n + width > 64 then
    let buf := push32 buf acc.toUInt32
    let acc := acc >>> 32
    let n := n - 32
    (buf, acc ||| ((v &&& wmask width) <<< n), n + width)
  else (buf, acc ||| ((v &&& wmask width) <<< n), n + width)

@[inline] def wr64 (w : W) (v : UInt64) : W := wr (wr w (v &&& 0xffffffff) 32) (v >>> 32) 32

/-- Push the low `k` bytes of `acc`, least significant first. -/
def pushLowBytes (buf : ByteArray) (acc : UInt64) : Nat → ByteArray
  | 0 => buf
  | k+1 => pushLowBytes (buf.push acc.toUInt8) (acc >>> 8) k

/-- Flush pending bits, padding the last byte with zeros. -/
def wfinish (w : W) : ByteArray := pushLowBytes w.1 w.2.1 ((w.2.2.toNat + 7) / 8)

/-! Bit reader -/

/-- Byte `i`, or 0 past the end (no panic). -/
@[inline] def byteZ (b : ByteArray) (i : Nat) : UInt8 := if h : i < b.size then b[i] else 0

/-- Little-endian u64 at byte `i`, zero-padded past the end. -/
@[inline] def rd64z (b : ByteArray) (i : Nat) : UInt64 :=
  if i + 8 ≤ b.size then rd64 b i else
    (byteZ b i).toUInt64 ||| ((byteZ b (i+1)).toUInt64 <<< 8) ||| ((byteZ b (i+2)).toUInt64 <<< 16) |||
    ((byteZ b (i+3)).toUInt64 <<< 24) ||| ((byteZ b (i+4)).toUInt64 <<< 32) |||
    ((byteZ b (i+5)).toUInt64 <<< 40) ||| ((byteZ b (i+6)).toUInt64 <<< 48) |||
    ((byteZ b (i+7)).toUInt64 <<< 56)

/-- Read `width` (≤ 32) bits at bit position `pos`. -/
@[inline] def readBits (b : ByteArray) (pos : Nat) (width : Nat) : UInt64 :=
  (rd64z b (pos / 8) >>> (pos % 8).toUInt64) &&& ((1 <<< width.toUInt64) - 1)

/-! Shared state update -/

@[inline] def zigzag (x : UInt32) : UInt32 := (x <<< 1) ^^^ (x.toInt32 >>> 31).toUInt32
@[inline] def unzigzag (z : UInt32) : UInt32 := (z >>> 1) ^^^ (0 - (z &&& 1))

/-- Rice parameter from the accumulator: bit length of A/32. -/
@[inline] def kparam (a : UInt32) : UInt64 :=
  let x := a >>> 5
  if x == 0 then 0 else (x.log2 + 1).toUInt64

/-- Accumulator update: decay by 1/16, add min(z, 2^20). -/
@[inline] def adapt (a z : UInt32) : UInt32 := a - (a >>> 4) + (if z < 0x100000 then z else 0x100000)

@[inline] def colOff (base c : Nat) : Nat := base + 8 + 12 * c

/-- Reset columns `c..` of the state at `base` (structural recursion, so proofs can follow it). -/
def resetCols (st : ByteArray) (base : Nat) (c : Nat) : (fuel : Nat) → ByteArray
  | 0 => st
  | fuel+1 =>
    if c < nCols then
      let o := colOff base c
      resetCols ((set32 (set32 st o 0) (o + 4) initA).set! (o + 8) eNone) base (c+1) fuel
    else st

/-- Initial (reset) column state. -/
def resetState (st : ByteArray) (base : Nat) : ByteArray := resetCols (st.set! base 1) base 0 nCols

/-- A fresh state region (invalid: the next record will be a reset). -/
def emptyState : ByteArray := ByteArray.mk (Array.replicate stride 0)

/-! Encoder -/

@[inline] def riceWrite (w : W) (z : UInt32) (k : UInt64) : W :=
  let q := (z.toUInt64 >>> k)
  if q < 20 then wr (wr w ((1 <<< q) - 1) (q + 1)) z.toUInt64 k   -- q ones, a zero, k low bits
  else wr (wr w 0xfffff 20) z.toUInt64 32

/-- Regular value at the sticky scale: bit 32 set = regular, low 32 bits = k. -/
@[inline] def classify (st : ByteArray) (o : Nat) (u : UInt32) : UInt64 :=
  let e := st.get! (o + 8)
  if e ≤ 9 then scaleOkPacked u e else 0

/-- Exception payload: (e, k) with e ≤ 9, or (15, raw bits). -/
@[inline] def exception (u : UInt32) : UInt8 × UInt32 :=
  match findScale u 2 with
  | some (e, k) => (e.toUInt8, k.toUInt32)
  | none => (eRaw, u)

/-- Bit length (0..32). -/
@[inline] def bitlen (z : UInt32) : UInt64 := if z == 0 then 0 else (z.log2 + 1).toUInt64

/-- Write an exception and update the column state. -/
@[inline] def writeExc (w : W) (st : ByteArray) (o : Nat) (u : UInt32) : W × ByteArray :=
  let (e, v) := exception u
  let w := if e ≤ 9 then
      let z := zigzag v
      let l := bitlen z
      wr (wr (wr w e.toUInt64 4) l 6) z.toUInt64 l
    else wr (wr w e.toUInt64 4) v.toUInt64 32
  let st := set32 (st.set! (o + 8) e) o v   -- for e = 15 the slot holds the raw bits
  (w, st)

/-- Reset record body: every column as an exception. The writer state travels as separate
    arguments (`buf`, `acc`, `n`) so that the scalars stay unboxed in the loop. -/
def encResetCols (pt : ByteArray) (po base : Nat) (c : Nat) (st : ByteArray)
    (buf : ByteArray) (acc n : UInt64) : (fuel : Nat) → W × ByteArray
  | 0 => ((buf, acc, n), st)
  | fuel+1 =>
    if c < nCols then
      let ((buf, acc, n), st) := writeExc (buf, acc, n) st (colOff base c) (rd32 pt (po + 8 + 4*c))
      encResetCols pt po base (c+1) st buf acc n fuel
    else ((buf, acc, n), st)

/-- Pass 1: classify every column. Writes k (or 0) into `ks`, returns the exception mask. -/
def classifyCols (st pt : ByteArray) (po base : Nat) (c : Nat) (ks : ByteArray) (mask : UInt64) :
    (fuel : Nat) → ByteArray × UInt64
  | 0 => (ks, mask)
  | fuel+1 =>
    if c < nCols then
      let r := classify st (colOff base c) (rd32 pt (po + 8 + 4*c))
      if r >>> 32 == 1 then classifyCols st pt po base (c+1) (push32 ks r.toUInt32) mask fuel
      else classifyCols st pt po base (c+1) (push32 ks 0) (mask ||| (1 <<< c.toUInt64)) fuel
    else (ks, mask)

/-- Pass 2: write every column. -/
def encCols (pt ks : ByteArray) (po base : Nat) (mask : UInt64) (c : Nat) (st : ByteArray)
    (buf : ByteArray) (acc n : UInt64) : (fuel : Nat) → W × ByteArray
  | 0 => ((buf, acc, n), st)
  | fuel+1 =>
    if c < nCols then
      let o := colOff base c
      if (mask >>> c.toUInt64) &&& 1 == 0 then
        let k := rd32 ks (4*c)
        let z := zigzag (k - rd32 st o)
        let a := rd32 st (o + 4)
        let (buf, acc, n) := riceWrite (buf, acc, n) z (kparam a)
        encCols pt ks po base mask (c+1) (set32 (set32 st o k) (o + 4) (adapt a z)) buf acc n fuel
      else
        let ((buf, acc, n), st) := writeExc (buf, acc, n) st o (rd32 pt (po + 8 + 4*c))
        encCols pt ks po base mask (c+1) st buf acc n fuel
    else ((buf, acc, n), st)

/-- The timestamp field: 1 bit for +1 s, 5 bits for +2..16 s, else 5 + 64 bits. -/
def encTs (w : W) (ts prevTs : Int64) : W :=
  let dts := ts - prevTs
  if dts == 1 then wr w 0 1
  else if 2 ≤ dts && dts ≤ 16 then wr w ((1 : UInt64) ||| ((dts - 2).toUInt64 <<< 1)) 5
  else wr64 (wr w 0x1f 5) ts.toUInt64

/-- The exception mask field: 1 bit if empty, else 1 + 64 bits. -/
def encMask (w : W) (mask : UInt64) : W := if mask == 0 then wr w 1 1 else wr64 (wr w 0 1) mask

/-- Encode one reading (`pt[po..po+264)`: ts i64 ‖ 64 × f32) against the state at `st[base..]`.
    Returns the record bytes and the updated state. A reset record is written when the state is
    invalid (byte `base` = 0). (Results are taken apart with projections, not pattern matches, so
    that the proofs never have to unfold the 64-column loops.) -/
def encodeRecord (st : ByteArray) (base : Nat) (pt : ByteArray) (po : Nat) (prevTs : Int64) :
    ByteArray × ByteArray :=
  let ts := (rd64 pt po).toInt64
  let w0 : W := (.emptyWithCapacity 80, 0, 0)
  if st.get! base == 0 then
    let w1 := wr64 (wr w0 1 1) ts.toUInt64
    let r := encResetCols pt po base 0 (resetState st base) w1.1 w1.2.1 w1.2.2 nCols
    (wfinish r.1, r.2)
  else
    let km := classifyCols st pt po base 0 (.emptyWithCapacity (4 * nCols)) 0 nCols
    let w3 := encMask (encTs (wr w0 0 1) ts prevTs) km.2
    let r := encCols pt km.1 po base km.2 0 st w3.1 w3.2.1 w3.2.2 nCols
    (wfinish r.1, r.2)

/-! Decoder. Output per reading (`decSize` bytes): ts i64 ‖ 64 × (e u8 ‖ v u32) where v = k for
    e ≤ 9 and the raw float bits for e = 15. -/

def decSize : Nat := 8 + 5 * nCols

/-- Read a Rice code at `pos`; returns (z, new pos). -/
@[inline] def riceRead (b : ByteArray) (pos : Nat) (k : Nat) : UInt32 × Nat :=
  let inv := (~~~(readBits b pos 21)) &&& 0x1fffff
  let t := if inv == 0 then 21 else (inv &&& (0 - inv)).log2.toNat   -- trailing ones
  if t ≥ 20 then ((readBits b (pos + 20) 32).toUInt32, pos + 52)
  else
    let r := readBits b (pos + t + 1) k
    (((t.toUInt64 <<< k.toUInt64) ||| r).toUInt32, pos + t + 1 + k)

@[inline] def readExc (b : ByteArray) (pos : Nat) (st : ByteArray) (o : Nat) (out : ByteArray) :
    Nat × ByteArray × ByteArray :=
  let e := (readBits b pos 4).toUInt8
  let (v, pos) := if e ≤ 9 then
      let l := (readBits b (pos + 4) 6).toNat
      (unzigzag (readBits b (pos + 10) l).toUInt32, pos + 10 + l)
    else ((readBits b (pos + 4) 32).toUInt32, pos + 36)
  let st := set32 (st.set! (o + 8) e) o v
  (pos, st, push32 (out.push e) v)

def decResetCols (b : ByteArray) (base : Nat) (c pos : Nat) (st out : ByteArray) :
    (fuel : Nat) → Nat × ByteArray × ByteArray
  | 0 => (pos, st, out)
  | fuel+1 =>
    if c < nCols then
      let (pos, st, out) := readExc b pos st (colOff base c) out
      decResetCols b base (c+1) pos st out fuel
    else (pos, st, out)

def decCols (b : ByteArray) (base : Nat) (mask : UInt64) (c pos : Nat) (st out : ByteArray) :
    (fuel : Nat) → Nat × ByteArray × ByteArray
  | 0 => (pos, st, out)
  | fuel+1 =>
    if c < nCols then
      let o := colOff base c
      if (mask >>> c.toUInt64) &&& 1 == 0 then
        let a := rd32 st (o + 4)
        let (z, pos) := riceRead b pos (kparam a).toNat
        let k := rd32 st o + unzigzag z
        let st := set32 (set32 st o k) (o + 4) (adapt a z)
        decCols b base mask (c+1) pos st (push32 (out.push (st.get! (o + 8))) k) fuel
      else
        let (pos, st, out) := readExc b pos st o out
        decCols b base mask (c+1) pos st out fuel
    else (pos, st, out)

@[inline] def rd64bits (b : ByteArray) (pos : Nat) : UInt64 :=
  (readBits b pos 32) ||| (readBits b (pos + 32) 32 <<< 32)

/-- The timestamp field. -/
def decTs (b : ByteArray) (pos : Nat) (prevTs : Int64) : Int64 × Nat :=
  if readBits b pos 1 == 0 then (prevTs + 1, pos + 1)
  else
    let v := readBits b (pos + 1) 4
    if v < 15 then (prevTs + (v + 2).toInt64, pos + 5)
    else ((rd64bits b (pos + 5)).toInt64, pos + 69)

/-- The exception mask field. -/
def decMask (b : ByteArray) (pos : Nat) : UInt64 × Nat :=
  if readBits b pos 1 == 1 then ((0 : UInt64), pos + 1) else (rd64bits b (pos + 1), pos + 65)

/-- Decode one record at bit `pos`. Returns (new pos, state, out, ts), or `none` if malformed. -/
def decodeRecord (b : ByteArray) (pos : Nat) (st : ByteArray) (base : Nat) (prevTs : Int64)
    (out : ByteArray) : Option (Nat × ByteArray × ByteArray × Int64) :=
  if pos + 8 > 8 * b.size then none else
  if readBits b pos 1 == 1 then
    let ts := (rd64bits b (pos + 1)).toInt64
    let r := decResetCols b base 0 (pos + 65) (resetState st base) (push64 out ts.toUInt64) nCols
    if r.1 > 8 * b.size then none else some ((r.1 + 7) / 8 * 8, r.2.1, r.2.2, ts)
  else if st.get! base == 0 then none
  else
    let t := decTs b (pos + 1) prevTs
    let m := decMask b t.2
    let r := decCols b base m.1 0 m.2 st (push64 out t.1.toUInt64) nCols
    if r.1 > 8 * b.size then none else some ((r.1 + 7) / 8 * 8, r.2.1, r.2.2, t.1)

/-- Only the timestamp of a record (no state needed beyond the previous ts). -/
def recordTs (b : ByteArray) (pos : Nat) (prevTs : Int64) : Int64 :=
  if readBits b pos 1 == 1 then ((readBits b (pos + 1) 32) ||| (readBits b (pos + 33) 32 <<< 32)).toInt64
  else if readBits b (pos + 1) 1 == 0 then prevTs + 1
  else
    let v := readBits b (pos + 2) 4
    if v < 15 then prevTs + (v + 2).toInt64
    else ((readBits b (pos + 6) 32) ||| (readBits b (pos + 38) 32 <<< 32)).toInt64

/-- Float bits of a decoded column. -/
def colBits (e : UInt8) (v : UInt32) : UInt32 :=
  if e ≤ 9 then decodeVal e.toNat v.toInt32 else v

/-- Render the latest reading straight from a valid codec state (each column's last (e, k) or
    raw bits) and its timestamp. -/
def pushFromState (o : ByteArray) (st : ByteArray) (base : Nat) (ts : Int64) : ByteArray := Id.run do
  let mut o := pushInt (pushStr o "{\"timestamp\":") ts.toInt
  o := pushStr o ",\"sensors\":["
  for c in [0:nCols] do
    if c > 0 then o := o.push 44
    let off := colOff base c
    let e := st.get! (off + 8)
    let v := rd32 st off
    o := if e ≤ 9 then pushScaled o v.toInt32.toInt e.toNat else pushExact o v
  return pushStr o "]}"

/-- Render a decoded reading (at `d[p..p+decSize)`) as JSON. -/
def pushDecoded (o : ByteArray) (d : ByteArray) (p : Nat) : ByteArray := Id.run do
  let mut o := pushInt (pushStr o "{\"timestamp\":") (rd64 d p).toInt64.toInt
  o := pushStr o ",\"sensors\":["
  for c in [0:nCols] do
    if c > 0 then o := o.push 44
    let e := d.get! (p + 8 + 5*c)
    let v := rd32 d (p + 9 + 5*c)
    o := if e ≤ 9 then pushScaled o v.toInt32.toInt e.toNat else pushExact o v
  return pushStr o "]}"

end Ledger.Codec
