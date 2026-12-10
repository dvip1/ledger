import Ledger.Bytes
/-! Exact JSON rendering of float32 sensor values, and the decimal-scale check the codec shares.

`scaleOk u e` accepts the decimal scale `e` for the float32 bits `u` only if the decoder
`decodeVal e k` reproduces `u` bit for bit (theorem C3: `decodeVal_scaleOk`). The value is then
printed as the integer `k` with the decimal point shifted `e` places: integer-to-text only. When
no scale ≤ 9 works, the exact decimal expansion of the float is printed (always finite for a
binary float). NaN and ±Inf have no JSON form and print as `null`. -/
namespace Ledger.Render

/-- 10^e as a double; exact for e ≤ 22. Scales are 0..9. -/
def pow10 : Nat → Float
  | 0 => 1.0 | 1 => 10.0 | 2 => 100.0 | 3 => 1000.0 | 4 => 10000.0 | 5 => 100000.0
  | 6 => 1000000.0 | 7 => 10000000.0 | 8 => 100000000.0 | _ => 1000000000.0

/-- 2^31 as a double. A top-level constant: written inline inside an `@[inline]` function the
    literal is rebuilt from a bignum on every call (measured: ~50 ns). -/
def two31 : Float := 2147483648.0

/-- Decoder: float32 nearest to f64(k) / 10^e. -/
def decodeVal (e : Nat) (k : Int32) : UInt32 := (Float.toFloat32 (k.toFloat / pow10 e)).toBits

/-- Encoder check: the scale `e` works for bits `u` iff the decoder gives `u` back. -/
def scaleOk (u : UInt32) (e : Nat) : Option Int32 :=
  let x := (Float32.ofBits u).toFloat
  let kv := (x * pow10 e).round
  if kv.abs < two31 then
    let k := kv.toInt32
    if decodeVal e k == u then some k else none
  else none

def pow10Tab : FloatArray :=
  ⟨#[1.0, 10.0, 100.0, 1000.0, 10000.0, 100000.0, 1000000.0, 10000000.0, 100000000.0, 1000000000.0]⟩

/-- `scaleOk` without allocation: bit 32 set = accepted, low 32 bits = k. Same arithmetic, with
    `pow10` read from a table (`pow10Tab_eq` relates the two). -/
@[inline] def scaleOkPacked (u : UInt32) (e : UInt8) : UInt64 :=
  let p := pow10Tab.get! e.toNat
  let x := (Float32.ofBits u).toFloat
  let kv := (x * p).round
  if kv.abs < two31 then
    let k := kv.toInt32
    if (Float.toFloat32 (k.toFloat / p)).toBits == u then ((1 : UInt64) <<< 32) ||| k.toUInt32.toUInt64 else 0
  else 0

/-- Smallest scale in [0, 10) that works, trying the sticky guess `e0` first. -/
def findScale (u : UInt32) (e0 : Nat) : Option (Nat × Int32) :=
  let r := scaleOkPacked u e0.toUInt8
  if r >>> 32 == 1 then some (e0, r.toUInt32.toInt32) else go 0 10
where
  go (e : Nat) : Nat → Option (Nat × Int32)
    | 0 => none
    | fuel+1 =>
      let r := scaleOkPacked u e.toUInt8
      if r >>> 32 == 1 then some (e, r.toUInt32.toInt32) else go (e+1) fuel

/-- Append `k · 10^-e` in plain decimal: 2345,2 ↦ "23.45"; -5,3 ↦ "-0.005"; 7,0 ↦ "7". -/
def pushScaled (o : ByteArray) (k : Int) (e : Nat) : ByteArray :=
  let o := if k < 0 then o.push 45 else o
  let n := k.natAbs
  if e == 0 then pushNat o n else
  let p := 10 ^ e
  let o := (pushNat o (n / p)).push 46
  let fd := natDigits (n % p)
  let o := (List.replicate (e - fd.length) (48 : UInt8)).foldl (fun o c => o.push c) o
  fd.foldl (fun o c => o.push c) o

/-- Exact decimal expansion of a finite float32 given by bits; `null` for NaN/Inf. -/
def pushExact (o : ByteArray) (u : UInt32) : ByteArray :=
  let neg := u >>> 31 == 1
  let ex := ((u >>> 23) &&& 0xff).toNat
  let fr := (u &&& 0x7fffff).toNat
  if ex == 255 then pushStr o "null" else
  let (m, q) : Nat × Int := if ex == 0 then (fr, -149) else (fr + 0x800000, (ex : Int) - 150)
  let o := if neg then o.push 45 else o
  if q ≥ 0 then pushNat o (m * 2 ^ q.toNat)
  else
    let s := q.natAbs
    pushScaled o (m * 5 ^ s) s

/-- Render float32 bits as a JSON number (or `null`). -/
def pushF32 (o : ByteArray) (u : UInt32) : ByteArray :=
  match findScale u 2 with
  | some (e, k) => pushScaled o k.toInt e
  | none => pushExact o u

end Ledger.Render
