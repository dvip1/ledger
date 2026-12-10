/-! # Spec: the LoggerBench contract (template.md), transcribed

This file is meant to be read side by side with
`load_generator_as_a_logger/template.md`. It states *what* must hold, with no implementation.
The theorems in `Proofs/` are about the definitions in `Ledger/` and refer to these. -/
namespace Spec

/-- A device serial number: the 16 hex characters as 8 raw bytes (little-endian u64 here). -/
abbrev Srno := UInt64

/-- A reading as the device sent it. Sensors are float32 **bit patterns**: "comes back exactly"
    (template.md, rule 1 and "Sensor values come back as exactly the float32 values the device
    sent") means bit equality. -/
structure Reading where
  ts      : Int64
  sensors : Array UInt32       -- exactly 64 entries
  deriving DecidableEq, Repr

/-- template.md `POST /api/v1/logger/data`: a fixed 301-byte packet.
    | 0 | 1 | version (1) | 1 | 8 | srno | 9 | 12 | nonce | 21 | 280 | ciphertext (264) + tag (16) |
    Additional data = bytes 0..8. -/
def packetSize : Nat := 301
def plainSize : Nat := 264
def aadRange : Nat × Nat := (0, 9)
def nonceRange : Nat × Nat := (9, 21)
def ctRange : Nat × Nat := (21, 301)

/-- The status classes the judge distinguishes. -/
inductive Status | ok2xx | client4xx | other
  deriving DecidableEq

/-- The observable behaviour: per device, the readings that were acknowledged with 2xx, in ack
    order. -/
structure Observed where
  acked : Srno → List Reading

/-- What `/readings?from&to&limit` must return (template.md "User Endpoints"):
    `from ≤ ts ≤ to`, oldest first, at most `limit` (and `limit ≤ 1000`). -/
def readingsSpec (o : Observed) (d : Srno) (lo hi : Int64) (limit : Nat) : List Reading :=
  ((o.acked d).filter (fun r => lo ≤ r.ts ∧ r.ts ≤ hi)).take (min limit 1000)

/-- Timestamps of one device only go up; a replay "may be rejected or ignored, but must never
    show up as a second reading". -/
def strictlyIncreasing (xs : List Int64) : Prop := xs.Pairwise (· < ·)

/-- Ownership (template.md): "A user only reaches their own tokens and devices. Anyone else's: 4xx."
    A device belongs to the owner of the token it last registered with. -/
structure Ownership (User Token : Type) where
  tokenOwner : Token → Option User
  deviceToken : Srno → Option Token

def Ownership.ownerOf {U T : Type} (o : Ownership U T) (d : Srno) : Option U :=
  o.deviceToken d >>= o.tokenOwner

end Spec
