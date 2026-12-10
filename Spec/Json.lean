/-! # Spec: the JSON number subset Ledger prints (RFC 8259 §6)

`number = [ "-" ] int [ frac ]`, `int = "0" / digit1-9 *digit`, `frac = "." 1*digit`.
`parseDecimal` reads such text as an integer mantissa and a count of fraction digits:
"23.45" ↦ (2345, 2), "-0.005" ↦ (-5, 3), "7" ↦ (7, 0). A correctly rounded client (Go's
`strconv.ParseFloat`, assumption T5) then gets the double nearest to `m · 10^-e`. -/
namespace Spec.Json

def isDigit (c : UInt8) : Bool := 48 ≤ c && c ≤ 57

/-- Digits to a natural number, most significant first. -/
def digitsVal : List UInt8 → Nat → Nat
  | [], acc => acc
  | c :: cs, acc => digitsVal cs (acc * 10 + (c - 48).toNat)

/-- `int` part: "0" or a non-zero digit followed by digits. -/
def validInt (ds : List UInt8) : Bool :=
  match ds with
  | [] => false
  | [c] => isDigit c
  | c :: _ => isDigit c && c != 48 && ds.all isDigit

/-- Parse `[-] int [. digits]` into (mantissa, fraction digits). -/
def parseDecimal (s : List UInt8) : Option (Int × Nat) :=
  let (neg, s) := match s with
    | 45 :: t => (true, t)
    | t => (false, t)
  let ip := s.takeWhile (· != 46)
  let rest := s.dropWhile (· != 46)
  if !validInt ip then none else
  match rest with
  | [] => let m := digitsVal ip 0; some (if neg then -(m : Int) else m, 0)
  | _ :: fp =>
    if fp.isEmpty || !fp.all isDigit then none else
    let m := digitsVal (ip ++ fp) 0
    some (if neg then -(m : Int) else m, fp.length)

end Spec.Json
