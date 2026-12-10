import Std.Data.HashMap
import Ledger.Bytes
import Ledger.Leaves
import Ledger.Codec
/-! The single owner of all mutable state, and the catalog event log (users, tokens, devices).

The catalog is event-sourced: live handlers build an `Event`, apply it with `applyEvent`, and
append `encodeEvent` to `catalog.log`. Recovery folds `applyEvent` over the decoded log, so the
in-memory catalog after a restart is the same function of the same events. -/
namespace Ledger

structure User where
  email : String
  salt  : ByteArray
  hash  : ByteArray
  deriving Inhabited

structure Tok where
  owner   : Nat
  name    : String
  secret  : String
  revoked : Bool
  deriving Inhabited

structure Dev where
  srno : UInt64
  name : String
  lat  : Float
  lon  : Float
  deriving Inhabited

inductive Event
  | signup (email : String) (salt hash : ByteArray)
  | tokNew (owner : Nat) (secret : ByteArray) (name : String)
  | tokRevoke (tok : Nat)
  | devReg (srno : UInt64) (tok : Nat) (key : ByteArray) (lat lon : Float) (name : String)

/-- Per-device hot metadata, 16 bytes: token u32 | seq u32 (records ever accepted) | lastTs i64. -/
def dmetaStride : Nat := 16
def omStride : Nat := 32
def pageEntry : Nat := 32

structure World where
  secret  : ByteArray := .empty
  users   : Array User := #[]
  emails  : Std.HashMap String Nat := {}
  toks    : Array Tok := #[]
  tokIdx  : Std.HashMap String Nat := {}
  devIdx  : Std.HashMap UInt64 Nat := {}
  devs    : Array Dev := #[]
  keys    : ByteArray := .empty        -- 16 B per device: current AES key
  dmeta    : ByteArray := .empty        -- 16 B per device (dmetaStride)
  /-- Codec state per device (`Codec.stride` bytes each). -/
  enc     : ByteArray := .empty
  /-- The open page of each device: encoded records not yet sealed. -/
  opens   : Array ByteArray := #[]
  /-- Open-page metadata, 32 B per device (`omStride`): firstSeq u32 | count u32 | openSeg u32 |
      sinceKey u32 (bit 31: page starts with a reset record) | openedAt u64 | firstTs i64. -/
  omet    : ByteArray := .empty
  /-- Sealed pages per device: 32-B entries off u64 | len u32 | count u16 | flags u16 |
      firstTs i64 | lastTs i64, oldest first. -/
  pages   : Array ByteArray := #[]
  pagesSize : Nat := 0
  lastDataMs : UInt64 := 0
  nextScanMs : UInt64 := 0
  /-- Journal: current segment, bytes written to it, oldest segment still on disk. -/
  jseg    : UInt32 := 0
  jsize   : Nat := 0
  lowSeg  : UInt32 := 0
  accepted : Nat := 0
  requests : Nat := 0

namespace World

def nDevs (w : World) : Nat := w.devs.size

@[inline] def devTok (w : World) (d : Nat) : Nat := (rd32 w.dmeta (dmetaStride * d)).toNat
@[inline] def lastTs (w : World) (d : Nat) : Int64 := (rd64 w.dmeta (dmetaStride * d + 8)).toInt64
@[inline] def setLastTs (w : World) (d : Nat) (ts : Int64) : World :=
  { w with dmeta := set64 w.dmeta (dmetaStride * d + 8) ts.toUInt64 }

@[inline] def seq (w : World) (d : Nat) : UInt32 := rd32 w.dmeta (dmetaStride * d + 4)
@[inline] def omCount (w : World) (d : Nat) : UInt32 := rd32 w.omet (omStride * d + 4)

def tokRevoked (w : World) (t : Nat) : Bool := (w.toks[t]?.map (·.revoked)).getD true
def tokOwner (w : World) (t : Nat) : Option Nat := w.toks[t]?.map (·.owner)
def devOwner (w : World) (d : Nat) : Option Nat := w.tokOwner (w.devTok d)

/-- Apply a catalog event. Total: malformed references are ignored. -/
def applyEvent (w : World) : Event → World
  | .signup email salt hash =>
    if w.emails.contains email then w else
    { w with users := w.users.push { email, salt, hash }, emails := w.emails.insert email w.users.size }
  | .tokNew owner secret name =>
    let s := String.fromUTF8? (pushHex .empty secret) |>.getD ""
    { w with toks := w.toks.push { owner, name, secret := s, revoked := false },
             tokIdx := w.tokIdx.insert s w.toks.size }
  | .tokRevoke t =>
    { w with toks := w.toks.modify t fun k => { k with revoked := true } }
  | .devReg srno tok key lat lon name =>
    match w.devIdx[srno]? with
    | some d =>
      let w := { w with keys := key.copySlice 0 w.keys (16 * d) 16,
                        dmeta := set32 w.dmeta (dmetaStride * d) tok.toUInt32,
                        devs := w.devs.modify d fun v => { v with name, lat, lon } }
      w
    | none =>
      let d := w.devs.size
      { w with devIdx := w.devIdx.insert srno d,
               devs := w.devs.push { srno, name, lat, lon },
               keys := w.keys ++ key.extract 0 16,
               dmeta := push64 (push32 (push32 w.dmeta tok.toUInt32) 0) (0x8000000000000000 : UInt64),
               enc := w.enc ++ Codec.emptyState,
               opens := w.opens.push (.emptyWithCapacity 4400),
               omet := w.omet ++ ByteArray.mk (Array.replicate omStride 0),
               pages := w.pages.push .empty }

end World

/-! Event encoding. Each event is framed like journal frames: len u32 | crc32c u32 | payload. -/

def pushLStr (b : ByteArray) (s : String) : ByteArray :=
  let u := s.toUTF8
  let u := if u.size > 1024 then u.extract 0 1024 else u
  pushSlice (push16 b u.size.toUInt16) u 0 u.size

def readLStr (b : ByteArray) (o : Nat) : String × Nat :=
  let n := (rd16 b o).toNat
  (String.fromUTF8? (b.extract (o+2) (o+2+n)) |>.getD "", o + 2 + n)

def encodeEventPayload : Event → ByteArray
  | .signup email salt hash => pushSlice (pushSlice (pushLStr (ByteArray.mk #[1]) email) salt 0 16) hash 0 32
  | .tokNew owner secret name => pushLStr (pushSlice (push32 (ByteArray.mk #[2]) owner.toUInt32) secret 0 16) name
  | .tokRevoke t => push32 (ByteArray.mk #[3]) t.toUInt32
  | .devReg srno tok key lat lon name =>
    pushLStr (push64 (push64 (pushSlice (push32 (push64 (ByteArray.mk #[4]) srno) tok.toUInt32) key 0 16)
      lat.toBits) lon.toBits) name

def decodeEventPayload (p : ByteArray) : Option Event :=
  match p.get! 0 with
  | 1 => let (email, o) := readLStr p 1
         if o + 48 > p.size then none else some (.signup email (p.extract o (o+16)) (p.extract (o+16) (o+48)))
  | 2 => if p.size < 23 then none else
         some (.tokNew (rd32 p 1).toNat (p.extract 5 21) (readLStr p 21).1)
  | 3 => if p.size < 5 then none else some (.tokRevoke (rd32 p 1).toNat)
  | 4 => if p.size < 47 then none else
         some (.devReg (rd64 p 1) (rd32 p 9).toNat (p.extract 13 29) (Float.ofBits (rd64 p 29))
                (Float.ofBits (rd64 p 37)) (readLStr p 45).1)
  | _ => none

/-- Append a frame (len | crc32c | payload). -/
def pushFrame (out : ByteArray) (payload : ByteArray) : ByteArray :=
  let out := push32 out payload.size.toUInt32
  let out := push32 out (crc32c payload 0 payload.size.toUSize 0)
  pushSlice out payload 0 payload.size

/-- Split a log into frame payloads; stops at the first frame that is truncated or fails its CRC.
    Returns the payloads and the byte length of the valid prefix. -/
def parseFrames (b : ByteArray) (o : Nat) (acc : Array (Nat × Nat)) : (fuel : Nat) → Array (Nat × Nat) × Nat
  | 0 => (acc, o)
  | fuel+1 =>
    if o + 8 > b.size then (acc, o) else
    let len := (rd32 b o).toNat
    if len == 0 || o + 8 + len > b.size then (acc, o) else
    if crc32c b (o+8).toUSize len.toUSize 0 != rd32 b (o+4) then (acc, o) else
    parseFrames b (o + 8 + len) (acc.push (o+8, len)) fuel

end Ledger
