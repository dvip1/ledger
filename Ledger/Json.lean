import Ledger.Bytes
/-! A small JSON reader for flat request objects (`{"k": "str" | number | true | false | null}`)
and JSON string escaping for output (RFC 8259 subset). -/
namespace Ledger.Json

inductive Val
  | str (s : String)
  | num (neg : Bool) (mant : Nat) (exp : Int)   -- value = ±mant · 10^exp
  | lit
  deriving Inhabited

def Val.toFloat? : Val → Option Float
  | .num neg m e =>
    let f := if e ≥ 0 then Float.ofScientific (m * 10 ^ e.toNat) false 0
             else Float.ofScientific m true e.natAbs
    some (if neg then -f else f)
  | _ => none

def isWs (c : UInt8) : Bool := c == 32 || c == 9 || c == 10 || c == 13

def skipWs (b : ByteArray) (i stop : Nat) : Nat :=
  if i < stop then (if isWs (b.get! i) then skipWs b (i+1) stop else i) else stop
termination_by stop - i

def pushUtf8 (o : ByteArray) (cp : Nat) : ByteArray :=
  if cp < 0x80 then o.push cp.toUInt8
  else if cp < 0x800 then (o.push (0xC0 + cp / 64).toUInt8).push (0x80 + cp % 64).toUInt8
  else if cp < 0x10000 then
    ((o.push (0xE0 + cp / 4096).toUInt8).push (0x80 + (cp / 64) % 64).toUInt8).push (0x80 + cp % 64).toUInt8
  else (((o.push (0xF0 + cp / 262144).toUInt8).push (0x80 + (cp / 4096) % 64).toUInt8).push
          (0x80 + (cp / 64) % 64).toUInt8).push (0x80 + cp % 64).toUInt8

def hex4 (b : ByteArray) (i : Nat) : Option Nat := do
  let a ← hexVal (b.get! i); let c ← hexVal (b.get! (i+1))
  let d ← hexVal (b.get! (i+2)); let e ← hexVal (b.get! (i+3))
  return a.toNat * 4096 + c.toNat * 256 + d.toNat * 16 + e.toNat

/-- Parse a string starting after the opening quote at `i`. Returns (bytes, index after the
    closing quote). -/
def str (b : ByteArray) (i stop : Nat) (acc : ByteArray) : Nat → Option (ByteArray × Nat)
  | 0 => none
  | fuel+1 =>
    if i ≥ stop then none else
    let c := b.get! i
    if c == 34 then some (acc, i+1)
    else if c < 32 then none
    else if c == 92 then
      if i + 1 ≥ stop then none else
      let e := b.get! (i+1)
      if e == 117 then
        if i + 6 > stop then none else
        match hex4 b (i+2) with
        | none => none
        | some cp => str b (i+6) stop (pushUtf8 acc (if 0xD800 ≤ cp && cp < 0xE000 then 0xFFFD else cp)) fuel
      else
        let r := if e == 34 then some 34 else if e == 92 then some 92 else if e == 47 then some 47
          else if e == 98 then some 8 else if e == 102 then some 12 else if e == 110 then some 10
          else if e == 114 then some 13 else if e == 116 then some 9 else none
        match r with
        | some x => str b (i+2) stop (acc.push x) fuel
        | none => none
    else str b (i+1) stop (acc.push c) fuel

def digits (b : ByteArray) (i stop : Nat) (acc cnt : Nat) : Nat → Nat × Nat × Nat
  | 0 => (acc, cnt, i)
  | fuel+1 =>
    if i < stop && 48 ≤ b.get! i && b.get! i ≤ 57 then
      digits b (i+1) stop (acc * 10 + (b.get! i - 48).toNat) (cnt+1) fuel
    else (acc, cnt, i)

/-- JSON number at `i`. -/
def num (b : ByteArray) (i stop : Nat) : Option (Val × Nat) := do
  let neg := i < stop && b.get! i == 45
  let i := if neg then i + 1 else i
  let (ip, ni, i) := digits b i stop 0 0 64
  if ni == 0 || ni > 40 then none
  let (fp, nf, i) ← if i < stop && b.get! i == 46 then
      let r := digits b (i+1) stop ip 0 64
      if r.2.1 == 0 then none else pure r
    else pure (ip, 0, i)
  let (ex, i) ← if i < stop && (b.get! i == 101 || b.get! i == 69) then
      let i := i + 1
      let eneg := i < stop && b.get! i == 45
      let i := if i < stop && (b.get! i == 45 || b.get! i == 43) then i + 1 else i
      let (e, ne, i) := digits b i stop 0 0 6
      if ne == 0 then none else pure ((if eneg then -(e : Int) else e), i)
    else pure (0, i)
  return (.num neg fp (ex - nf), i)

/-- Parse a flat object; values that are arrays/objects are rejected. -/
def object (b : ByteArray) (start stop : Nat) : Option (Array (String × Val)) := do
  let mut i := skipWs b start stop
  if i ≥ stop || b.get! i != 123 then none
  i := skipWs b (i+1) stop
  let mut out : Array (String × Val) := #[]
  if i < stop && b.get! i == 125 then return out
  for _ in [0:64] do
    if i ≥ stop || b.get! i != 34 then none
    let (k, j) ← str b (i+1) stop .empty (stop - i)
    i := skipWs b j stop
    if i ≥ stop || b.get! i != 58 then none
    i := skipWs b (i+1) stop
    if i ≥ stop then none
    let c := b.get! i
    let (v, j) ← if c == 34 then
        (str b (i+1) stop .empty (stop - i)).map fun (s, j) => (Val.str (String.fromUTF8? s |>.getD ""), j)
      else if c == 116 && sliceEq b i "true".toUTF8 then some (Val.lit, i+4)
      else if c == 102 && sliceEq b i "false".toUTF8 then some (Val.lit, i+5)
      else if c == 110 && sliceEq b i "null".toUTF8 then some (Val.lit, i+4)
      else num b i stop
    out := out.push (String.fromUTF8? k |>.getD "", v)
    i := skipWs b j stop
    if i < stop && b.get! i == 44 then i := skipWs b (i+1) stop
    else if i < stop && b.get! i == 125 then
      if skipWs b (i+1) stop != stop then none
      return out
    else none
  none

def get? (o : Array (String × Val)) (k : String) : Option Val := (o.find? (·.1 == k)).map (·.2)
def getStr? (o : Array (String × Val)) (k : String) : Option String :=
  match get? o k with | some (.str s) => some s | _ => none

/-- Append `s` as a JSON string literal. -/
def pushStr (o : ByteArray) (s : String) : ByteArray := Id.run do
  let mut o := o.push 34
  for c in s.toUTF8 do
    if c == 34 then o := (o.push 92).push 34
    else if c == 92 then o := (o.push 92).push 92
    else if c < 32 then o := (Ledger.pushStr o "\\u00").push (hexDigit (c >>> 4)) |>.push (hexDigit (c &&& 15))
    else o := o.push c
  return o.push 34

end Ledger.Json
