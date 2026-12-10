import Ledger.World
import Ledger.Codec
/-! Storage: encode at ingest, open pages, sealing, journal retirement, and history queries.

Life of a reading: `appendReading` encodes it against the device's codec state, appends the
bits to the device's open page, and appends a journal record (dev, seq, bits) to the batch's
journal buffer. C writes the journal before any response of the batch is sent. When an open page
reaches `sealBytes`, is `maxAgeS` old, or the server has been quiet for `quietMs`, `sealPage` copies
it unchanged into the batch's `pages.dat` bytes and adds a `pages.idx` entry. Once no device has
an open record in a journal segment, the segment is deleted (`scan`).

Every `keyEvery`-th page of a device starts with a reset record (a keyframe), so a query decodes
at most `keyEvery` pages before the range it wants.

Hot fields are detached from the `World` before they are updated (`let enc := w.enc; let w :=
{ w with enc := .empty }`), so no second reference exists and every update is in place. -/
namespace Ledger

structure Out where
  resp    : ByteArray
  jrec    : ByteArray
  catalog : ByteArray
  pages   : ByteArray
  pidx    : ByteArray

def keyEvery : UInt32 := 8
def sealBytes : Nat := 4096
def maxAgeS : UInt64 := 120
def quietMs : UInt64 := 5000
def idxEntry : Nat := 48
def segBytes : Nat := 64 * 1024 * 1024

/-- Seal device `d`'s open page into the batch output (no-op if it is empty). -/
def sealPage (w : World) (o : Out) (d : Nat) : World × Out :=
  let mo := omStride * d
  let cnt := rd32 w.omet (mo + 4)
  if cnt == 0 then (w, o) else
  let opens := w.opens
  let enc := w.enc
  let omet := w.omet
  let pages := w.pages
  let w := { w with opens := #[], enc := .empty, omet := .empty, pages := #[] }
  let page := opens[d]!
  let opens := opens.set! d (.emptyWithCapacity 4400)
  let off := w.pagesSize + o.pages.size
  let firstSeq := rd32 omet mo
  let sk := rd32 omet (mo + 12)
  let flags := sk >>> 31
  let firstTs := rd64 omet (mo + 24)
  let lastTs := rd64 w.dmeta (dmetaStride * d + 8)
  let crc := crc32c page 0 page.size.toUSize 0
  let pidx := push64 (push64 (push32 (push32 (push64 (push32 (push32 (push32 (push32 o.pidx d.toUInt32)
    firstSeq) cnt) flags) off.toUInt64) page.size.toUInt32) crc) firstTs) lastTs
  let ent := push64 (push64 (push16 (push16 (push32 (push64 .empty off.toUInt64) page.size.toUInt32)
    cnt.toUInt16) flags.toUInt16) firstTs) lastTs
  let pages := pages.modify d (· ++ ent)
  let since := (sk &&& 0x7fffffff) + 1
  let (enc, since) := if since ≥ keyEvery then (enc.set! (Codec.stride * d) 0, 0) else (enc, since)
  let omet := set32 (set32 omet (mo + 4) 0) (mo + 12) since
  ({ w with opens, enc, omet, pages },
   { o with pages := pushSlice o.pages page 0 page.size, pidx })

/-- Encode an accepted reading (`pt`: 264-byte plaintext) for device `d` and append it. -/
def appendReading (w : World) (o : Out) (d : Nat) (pt : ByteArray) (now ms : UInt64) : World × Out :=
  let enc := w.enc
  let opens := w.opens
  let omet := w.omet
  let dmeta := w.dmeta
  let w := { w with enc := .empty, opens := #[], omet := .empty, dmeta := .empty }
  let ts := (rd64 pt 0).toInt64
  let dm := dmetaStride * d
  let prevTs := (rd64 dmeta (dm + 8)).toInt64
  let seq := rd32 dmeta (dm + 4)
  let (rec, enc) := Codec.encodeRecord enc (Codec.stride * d) pt 0 prevTs
  let mo := omStride * d
  let cnt := rd32 omet (mo + 4)
  let omet := if cnt == 0 then
      let reset : UInt32 := if rec.get! 0 &&& 1 == 1 then 0x80000000 else 0
      let sk := (rd32 omet (mo + 12) &&& 0x7fffffff) ||| reset
      set64 (set64 (set32 (set32 (set32 omet mo seq) (mo + 8) w.jseg) (mo + 12) sk) (mo + 16) now) (mo + 24) ts.toUInt64
    else omet
  let omet := set32 omet (mo + 4) (cnt + 1)
  let opens := opens.modify d (fun p => pushSlice p rec 0 rec.size)
  let full := (opens[d]!).size ≥ sealBytes
  let dmeta := set64 (set32 dmeta (dm + 4) (seq + 1)) (dm + 8) ts.toUInt64
  let jrec := pushSlice (push16 (push32 (push32 (o.jrec.push 2) d.toUInt32) seq) rec.size.toUInt16) rec 0 rec.size
  let w := { w with enc, opens, omet, dmeta, accepted := w.accepted + 1, lastDataMs := ms }
  let o := { o with jrec }
  if full then sealPage w o d else (w, o)

/-- Seal every device whose page is old enough (or all, when `all`). -/
def sealWhere (w : World) (o : Out) (now : UInt64) (all : Bool) (d : Nat) : (fuel : Nat) → World × Out
  | 0 => (w, o)
  | fuel+1 =>
    if d < w.nDevs then
      let mo := omStride * d
      if rd32 w.omet (mo + 4) != 0 && (all || now - rd64 w.omet (mo + 16) ≥ maxAgeS) then
        let (w, o) := sealPage w o d
        sealWhere w o now all (d+1) fuel
      else sealWhere w o now all (d+1) fuel
    else (w, o)

/-- Minimum of `m` and the journal segment of every open page among devices `d, d+1, ...`. -/
def minOpenFrom (w : World) (m : UInt32) (d : Nat) : (fuel : Nat) → UInt32
  | 0 => m
  | fuel+1 =>
    let mo := omStride * d
    let m := if rd32 w.omet (mo + 4) != 0 && rd32 w.omet (mo + 8) < m then rd32 w.omet (mo + 8) else m
    minOpenFrom w m (d+1) fuel

/-- Lowest journal segment that still holds an open (unsealed) record; `w.jseg` if none. -/
def minOpenSeg (w : World) : UInt32 := minOpenFrom w w.jseg 0 w.nDevs

/-- When quiet, start a new journal segment so the old one can be retired. -/
def bumpSeg (w : World) (quiet : Bool) : World :=
  if quiet && w.jsize > 0 then { w with jseg := w.jseg + 1, jsize := 0 } else w

/-- Raise the retirement bound to the lowest segment that still holds an open record. -/
def raiseLow (w : World) : World :=
  let low := minOpenSeg w
  if low > w.lowSeg then { w with lowSeg := low } else w

/-- Once a second: age seals, the quiet seal-all, segment rotation and retirement. -/
def scan (w : World) (o : Out) (now ms : UInt64) : World × Out :=
  if ms < w.nextScanMs then (w, o) else
  let w := { w with nextScanMs := ms + 1000 }
  let quiet := ms - w.lastDataMs ≥ quietMs
  let r := sealWhere w o now quiet 0 w.nDevs
  (raiseLow (bumpSeg r.1 quiet), r.2)

/-! Queries -/

/-- First page index whose lastTs ≥ lo. -/
def firstPageFrom (p : ByteArray) (np : Nat) (lo : Int) : Nat := Id.run do
  let mut a := 0
  let mut b := np
  for _ in [0:64] do
    if a < b then
      let m := (a + b) / 2
      if (rd64 p (pageEntry * m + 24)).toInt64.toInt < lo then a := m + 1 else b := m
  return a

structure QState where
  st    : ByteArray
  prev  : Int64
  body  : ByteArray
  cnt   : Nat
  done  : Bool
  scratch : ByteArray

/-- Decode every record of `b` (one page), rendering those with lo ≤ ts ≤ hi. -/
def decodePage (b : ByteArray) (lo hi : Int) (lim : Nat) (q : QState) (pos : Nat) : (fuel : Nat) → QState
  | 0 => q
  | fuel+1 =>
    if q.done || pos + 8 > 8 * b.size then q else
    let scratch := q.scratch
    let st := q.st
    let q := { q with scratch := .empty, st := .empty }
    match Codec.decodeRecord b pos st 0 q.prev (scratch.extract 0 0) with
    | none => { q with done := true }
    | some (pos', st, out, ts) =>
      let t := ts.toInt
      if t > hi then { q with st, scratch := out, done := true } else
      let q := if t ≥ lo then
          { q with body := Codec.pushDecoded (if q.cnt > 0 then q.body.push 44 else q.body) out 0,
                   cnt := q.cnt + 1 }
        else q
      let q := { q with st, prev := ts, scratch := out, done := q.cnt ≥ lim }
      decodePage b lo hi lim q pos' fuel

/-- Bytes of a sealed page: from `pages.dat`, or from this batch's not-yet-written page bytes
    `pend` (which C appends at offset `w.pagesSize`). -/
def pageBytes (w : World) (pend : ByteArray) (off len : Nat) : IO ByteArray :=
  if off ≥ w.pagesSize then pure (pend.extract (off - w.pagesSize) (off - w.pagesSize + len))
  else pagesPread off.toUInt64 len.toUInt64

/-- JSON body of `/readings` for device `d`. -/
def readingsBody (w : World) (pend : ByteArray) (d : Nat) (lo hi : Int) (lim : Nat) : IO ByteArray := do
  let p := w.pages[d]!
  let np := p.size / pageEntry
  let i0 := firstPageFrom p np lo
  let openKey := (rd32 w.omet (omStride * d + 12)) >>> 31 == 1
  -- start at a keyframe page at or before i0 (or at the open page if it starts with a reset)
  let mut j := if i0 ≥ np then (if openKey then np else np - 1) else i0
  if np == 0 then j := 0
  for _ in [0:np] do
    if j < np && j > 0 && (rd16 p (pageEntry * j + 14)).toNat &&& 1 == 0 then j := j - 1
  let mut q : QState := { st := Codec.emptyState, prev := 0, body := "{\"readings\":[".toUTF8, cnt := 0,
                          done := lim == 0, scratch := .emptyWithCapacity Codec.decSize }
  for k in [j:np] do
    if !q.done then
      let e := pageEntry * k
      if (rd64 p (e + 16)).toInt64.toInt > hi then q := { q with done := true }
      else
        let b ← pageBytes w pend (rd64 p e).toNat (rd32 p (e + 8)).toNat
        q := decodePage b lo hi lim q 0 (8 * b.size)
  if !q.done then
    let b := w.opens[d]!
    q := decodePage b lo hi lim q 0 (8 * b.size)
  return pushStr q.body "]}"

/-- JSON of `/latest`, or `none` if the device has no reading. -/
def latestBody (w : World) (pend : ByteArray) (d : Nat) : IO (Option ByteArray) := do
  if rd32 w.dmeta (dmetaStride * d + 4) == 0 then return none
  let ts := w.lastTs d
  if w.enc.get! (Codec.stride * d) != 0 then
    return some (Codec.pushFromState .empty w.enc (Codec.stride * d) ts)
  -- codec state not valid (after a restart): decode the last reading
  let b ← readingsBody w pend d ts.toInt ts.toInt 1
  -- strip the wrapper {"readings":[ ... ]}
  let n := "{\"readings\":[".utf8ByteSize
  if b.size ≤ n + 2 then return none
  return some (b.extract n (b.size - 2))

end Ledger
