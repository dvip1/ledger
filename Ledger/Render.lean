import Ledger.Bytes
/-! Exact JSON rendering of float32 sensor values.

`scaleOk u e` accepts the decimal scale `e` for the float32 bits `u` only if the decoder
`decodeVal e k` reproduces `u` bit for bit (theorem C3: `decodeVal_scaleOk`). The value is then
printed as the integer `k` with the decimal point shifted `e` places: integer-to-text only. When
no scale ≤ 9 works, the exact decimal expansion of the float is printed (always finite for a
binary float). NaN and ±Inf have no JSON form and print as `null`. -/
namespace Ledger.Render

def pow10 (e : Nat) : Float := Float.ofNat (10 ^ e)

/-- Decoder: float32 nearest to f64(k) / 10^e. -/
def decodeVal (e : Nat) (k : Int) : UInt32 := (Float.toFloat32 (Float.ofInt k / pow10 e)).toBits

/-- Encoder check: the scale `e` works for bits `u` iff the decoder gives `u` back. -/
def scaleOk (u : UInt32) (e : Nat) : Option Int :=
  let x := (Float32.ofBits u).toFloat
  let kv := (x * pow10 e).round
  if kv.abs < 2147483648.0 then
    let k := kv.toInt64.toInt
    if decodeVal e k == u then some k else none
  else none

/-- Smallest scale in [from, 10) that works, starting with the sticky guess `e0`. -/
def findScale (u : UInt32) (e0 : Nat) : Option (Nat × Int) :=
  match scaleOk u e0 with
  | some k => some (e0, k)
  | none => go 0 10
where
  go (e : Nat) : Nat → Option (Nat × Int)
    | 0 => none
    | fuel+1 => match scaleOk u e with
      | some k => some (e, k)
      | none => go (e+1) fuel

/-- Append `k · 10^-e` in plain decimal: 2345,2 ↦ "23.45"; -5,3 ↦ "-0.005"; 7,0 ↦ "7". -/
def pushScaled (o : ByteArray) (k : Int) (e : Nat) : ByteArray :=
  let o := if k < 0 then o.push 45 else o
  let n := k.natAbs
  if e == 0 then pushNat o n else
  let p := 10 ^ e
  let ip := n / p
  let fp := n % p
  let o := (pushNat o ip).push 46
  -- fractional part with leading zeros to exactly e digits
  let fd := natDigits fp
  let o := Id.run do
    let mut o := o
    for _ in [0:e - fd.length] do o := o.push 48
    return o
  fd.foldl (fun o c => o.push c) o

/-- Exact decimal expansion of a finite float32 given by bits. -/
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
  | some (e, k) => pushScaled o k e
  | none => pushExact o u

end Ledger.Render
