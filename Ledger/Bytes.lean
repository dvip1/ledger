/-! Byte-level helpers used everywhere: little-endian loads/stores and an append-only
output builder. All total; out-of-range reads return 0 (callers check sizes first). -/
namespace Ledger

@[inline] def rd8 (b : ByteArray) (i : Nat) : UInt8 := b.get! i

@[inline] def rd16 (b : ByteArray) (i : Nat) : UInt16 :=
  (b.get! i).toUInt16 ||| ((b.get! (i+1)).toUInt16 <<< 8)

@[inline] def rd32 (b : ByteArray) (i : Nat) : UInt32 :=
  (b.get! i).toUInt32 ||| ((b.get! (i+1)).toUInt32 <<< 8) |||
  ((b.get! (i+2)).toUInt32 <<< 16) ||| ((b.get! (i+3)).toUInt32 <<< 24)

@[inline] def rd64 (b : ByteArray) (i : Nat) : UInt64 :=
  (rd32 b i).toUInt64 ||| ((rd32 b (i+4)).toUInt64 <<< 32)

@[inline] def push16 (b : ByteArray) (v : UInt16) : ByteArray :=
  (b.push v.toUInt8).push (v >>> 8).toUInt8

@[inline] def push32 (b : ByteArray) (v : UInt32) : ByteArray :=
  (((b.push v.toUInt8).push (v >>> 8).toUInt8).push (v >>> 16).toUInt8).push (v >>> 24).toUInt8

@[inline] def push64 (b : ByteArray) (v : UInt64) : ByteArray :=
  push32 (push32 b v.toUInt32) (v >>> 32).toUInt32

/-- Overwrite 4 bytes at `i` (little-endian). -/
@[inline] def set32 (b : ByteArray) (i : Nat) (v : UInt32) : ByteArray :=
  (((b.set! i v.toUInt8).set! (i+1) (v >>> 8).toUInt8).set! (i+2) (v >>> 16).toUInt8).set! (i+3) (v >>> 24).toUInt8

@[inline] def set64 (b : ByteArray) (i : Nat) (v : UInt64) : ByteArray :=
  set32 (set32 b i v.toUInt32) (i+4) (v >>> 32).toUInt32

/-- Append the ASCII bytes of a string literal. -/
@[inline] def pushStr (b : ByteArray) (s : String) : ByteArray := b ++ s.toUTF8

/-- Append a slice `src[off, off+len)`. -/
@[inline] def pushSlice (b : ByteArray) (src : ByteArray) (off len : Nat) : ByteArray :=
  src.copySlice off b b.size len false

/-- Decimal digits of a natural number, most significant first (as a list, for proofs). -/
def natDigits (n : Nat) : List UInt8 :=
  if h : n < 10 then [(48 + n).toUInt8]
  else natDigits (n / 10) ++ [(48 + n % 10).toUInt8]
termination_by n
decreasing_by omega

/-- Append the decimal form of `n`. -/
def pushNat (b : ByteArray) (n : Nat) : ByteArray :=
  if n < 10 then b.push (48 + n).toUInt8
  else (pushNat b (n / 10)).push (48 + n % 10).toUInt8
termination_by n
decreasing_by omega

def pushInt (b : ByteArray) (i : Int) : ByteArray :=
  if i < 0 then pushNat (b.push 45) i.natAbs else pushNat b i.toNat

def hexDigit (n : UInt8) : UInt8 := if n < 10 then 48 + n else 87 + n

def pushHex (b : ByteArray) (src : ByteArray) : ByteArray := Id.run do
  let mut o := b
  for x in src do
    o := (o.push (hexDigit (x >>> 4))).push (hexDigit (x &&& 15))
  return o

def hexVal (c : UInt8) : Option UInt8 :=
  if 48 ≤ c && c ≤ 57 then some (c - 48)
  else if 97 ≤ c && c ≤ 102 then some (c - 87)
  else if 65 ≤ c && c ≤ 70 then some (c - 55)
  else none

/-- Parse exactly `2*n` hex chars at `b[off..]` into n bytes. -/
def parseHex (b : ByteArray) (off n : Nat) : Option ByteArray := Id.run do
  if off + 2*n > b.size then return none
  let mut o := ByteArray.emptyWithCapacity n
  for i in [0:n] do
    match hexVal (b.get! (off + 2*i)), hexVal (b.get! (off + 2*i + 1)) with
    | some h, some l => o := o.push ((h <<< 4) ||| l)
    | _, _ => return none
  return some o

/-- Equality of `b[off, off+s.size)` with `s`. -/
def sliceEq (b : ByteArray) (off : Nat) (s : ByteArray) : Bool := Id.run do
  if off + s.size > b.size then return false
  for i in [0:s.size] do
    if b.get! (off + i) != s.get! i then return false
  return true

def lower (c : UInt8) : UInt8 := if 65 ≤ c && c ≤ 90 then c + 32 else c

/-- Case-insensitive equality of `b[off, off+s.size)` with lowercase `s`. -/
def sliceEqCI (b : ByteArray) (off : Nat) (s : ByteArray) : Bool := Id.run do
  if off + s.size > b.size then return false
  for i in [0:s.size] do
    if lower (b.get! (off + i)) != s.get! i then return false
  return true

/-- Base64 (standard alphabet, padded). -/
def b64Char (n : UInt8) : UInt8 :=
  if n < 26 then 65 + n else if n < 52 then 71 + n else if n < 62 then n - 4
  else if n == 62 then 43 else 47

def pushBase64 (o : ByteArray) (src : ByteArray) : ByteArray := Id.run do
  let mut o := o
  let n := src.size
  let mut i := 0
  for _ in [0:(n + 2) / 3] do
    let b0 := src.get! i
    let b1 := if i + 1 < n then src.get! (i+1) else 0
    let b2 := if i + 2 < n then src.get! (i+2) else 0
    o := o.push (b64Char (b0 >>> 2))
    o := o.push (b64Char (((b0 &&& 3) <<< 4) ||| (b1 >>> 4)))
    o := o.push (if i + 1 < n then b64Char (((b1 &&& 15) <<< 2) ||| (b2 >>> 6)) else 61)
    o := o.push (if i + 2 < n then b64Char (b2 &&& 63) else 61)
    i := i + 3
  return o

/-- URL-safe base64 without padding (for access tokens). -/
def b64uChar (n : UInt8) : UInt8 :=
  if n < 26 then 65 + n else if n < 52 then 71 + n else if n < 62 then n - 4
  else if n == 62 then 45 else 95

def b64uVal (c : UInt8) : Option UInt8 :=
  if 65 ≤ c && c ≤ 90 then some (c - 65)
  else if 97 ≤ c && c ≤ 122 then some (c - 71)
  else if 48 ≤ c && c ≤ 57 then some (c + 4)
  else if c == 45 then some 62 else if c == 95 then some 63 else none

def pushB64u (o : ByteArray) (src : ByteArray) : ByteArray := Id.run do
  let mut o := o
  let n := src.size
  let mut i := 0
  for _ in [0:(n + 2) / 3] do
    let b0 := src.get! i
    let b1 := if i + 1 < n then src.get! (i+1) else 0
    let b2 := if i + 2 < n then src.get! (i+2) else 0
    o := o.push (b64uChar (b0 >>> 2))
    o := o.push (b64uChar (((b0 &&& 3) <<< 4) ||| (b1 >>> 4)))
    if i + 1 < n then o := o.push (b64uChar (((b1 &&& 15) <<< 2) ||| (b2 >>> 6)))
    if i + 2 < n then o := o.push (b64uChar (b2 &&& 63))
    i := i + 3
  return o

/-- Decode unpadded URL-safe base64 from `b[off, off+len)`. -/
def parseB64u (b : ByteArray) (off len : Nat) : Option ByteArray := Id.run do
  let mut o := ByteArray.emptyWithCapacity (len * 3 / 4 + 3)
  let mut acc : UInt32 := 0
  let mut nb : Nat := 0
  for i in [0:len] do
    match b64uVal (b.get! (off + i)) with
    | none => return none
    | some v =>
      acc := (acc <<< 6) ||| v.toUInt32
      nb := nb + 6
      if nb ≥ 8 then
        nb := nb - 8
        o := o.push (acc >>> nb.toUInt32).toUInt8
        acc := acc &&& ((1 <<< nb.toUInt32) - 1)
  return some o

end Ledger
