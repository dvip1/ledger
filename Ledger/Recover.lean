import Ledger.Server
/-! Startup: rebuild the `World` from `./data` before the transport starts (so `/health`
answers only after recovery has finished).

1. `secret` (32 B HMAC key; created on first start).
2. `catalog.log`: fold `applyEvent` over the valid frame prefix; a torn tail is cut off so later
   appends never land behind garbage.
3. `pages.idx`: the valid prefix of 48-byte entries whose pages lie inside `pages.dat` gives each
   device its sealed pages, its sealed record count (`seq`) and its last timestamp. Both files are
   truncated to what the entries cover (C writes pages.dat before pages.idx, so an entry always
   points at a complete page).
4. `journal/seg-*` in order: a record whose `seq` is below the device's sealed count is already in
   a page and is skipped without decoding; the others rebuild the open pages byte for byte (only
   the timestamp is decoded). Each start opens a fresh segment, so a torn tail in an old segment
   is never followed by new frames.
5. Every codec state starts invalid, so each device's next record is a reset record. -/
namespace Ledger

/-- Apply one sealed-page index entry at `idx[e..e+48)`. Returns the world and whether the entry
    was valid (the world is always returned: no second reference is kept). -/
def applyIdxEntry (w : World) (idx : ByteArray) (e : Nat) (pdSize : Nat) : World × Bool :=
  let d := (rd32 idx e).toNat
  let firstSeq := rd32 idx (e + 4)
  let cnt := rd32 idx (e + 8)
  let flags := rd32 idx (e + 12)
  let off := rd64 idx (e + 16)
  let len := rd32 idx (e + 24)
  let firstTs := rd64 idx (e + 32)
  let lastTs := rd64 idx (e + 40)
  if d ≥ w.nDevs || off.toNat + len.toNat > pdSize || cnt == 0 then (w, false) else
  if firstSeq != w.seq d then (w, false) else
  let ent := push64 (push64 (push16 (push16 (push32 (push64 .empty off) len) cnt.toUInt16) flags.toUInt16)
    firstTs) lastTs
  let dm := dmetaStride * d
  let dmeta := w.dmeta
  let pages := w.pages
  let w := { w with dmeta := .empty, pages := #[] }
  ({ w with dmeta := set64 (set32 dmeta (dm + 4) (firstSeq + cnt)) (dm + 8) lastTs,
            pages := pages.modify d (· ++ ent),
            accepted := w.accepted + cnt.toNat }, true)

/-- Apply one journal record at `p[o..]` (kind 2: dev u32 | seq u32 | len u16 | bits). Returns
    the world and the next offset (`stop` when malformed). -/
def replayRecord (w : World) (p : ByteArray) (o stop : Nat) (seg : UInt32) (now : UInt64) : World × Nat :=
  if o + 11 > stop || p.get! o != 2 then (w, stop) else
  let d := (rd32 p (o + 1)).toNat
  let seq := rd32 p (o + 5)
  let len := (rd16 p (o + 9)).toNat
  let next := o + 11 + len
  if next > stop then (w, stop) else
  if d ≥ w.nDevs || seq != w.seq d then (w, next) else      -- sealed already (or a gap)
  let rcd := p.extract (o + 11) next
  let prevTs := w.lastTs d
  let ts := Codec.recordTs rcd 0 prevTs
  if ts ≤ prevTs then (w, next) else                         -- defensive: never a duplicate
  let opens := w.opens
  let omet := w.omet
  let dmeta := w.dmeta
  let w := { w with opens := #[], omet := .empty, dmeta := .empty }
  let mo := omStride * d
  let cnt := rd32 omet (mo + 4)
  let omet := if cnt == 0 then
      let reset : UInt32 := if rcd.get! 0 &&& 1 == 1 then 0x80000000 else 0
      set64 (set64 (set32 (set32 (set32 omet mo seq) (mo + 8) seg) (mo + 12) ((keyEvery - 1) ||| reset))
        (mo + 16) now) (mo + 24) ts.toUInt64
    else omet
  let dm := dmetaStride * d
  ({ w with opens := opens.modify d (fun b => pushSlice b rcd 0 rcd.size),
            omet := set32 omet (mo + 4) (cnt + 1),
            dmeta := set64 (set32 dmeta (dm + 4) (seq + 1)) (dm + 8) ts.toUInt64,
            accepted := w.accepted + 1 }, next)

def replayFrame (w : World) (p : ByteArray) (o stop : Nat) (seg : UInt32) (now : UInt64) : (fuel : Nat) → World
  | 0 => w
  | fuel+1 =>
    if o ≥ stop then w else
    let (w, o') := replayRecord w p o stop seg now
    replayFrame w p o' stop seg now fuel

def applyIdx (w : World) (idx : ByteArray) (pdSize : Nat) (i n : Nat) (maxEnd : Nat) : (fuel : Nat) → World × Nat × Nat
  | 0 => (w, i, maxEnd)
  | fuel+1 =>
    if i ≥ n then (w, i, maxEnd) else
    let (w, ok) := applyIdxEntry w idx (idxEntry * i) pdSize
    if !ok then (w, i, maxEnd) else
    let e := idxEntry * i
    applyIdx w idx pdSize (i + 1) n (max maxEnd ((rd64 idx (e + 16)).toNat + (rd32 idx (e + 24)).toNat)) fuel

def segName (n : Nat) : String :=
  let s := toString n
  "seg-" ++ String.ofList (List.replicate (8 - s.length) '0') ++ s

def fileSize (p : System.FilePath) : IO Nat := do
  if ← p.pathExists then return (← p.metadata).byteSize.toNat else return 0

def recover (dir : System.FilePath) (now : UInt64) : IO World := do
  IO.FS.createDirAll (dir / "journal")
  let t0 ← IO.monoMsNow
  -- 1. secret
  let sp := dir / "secret"
  let secret ← if ← sp.pathExists then IO.FS.readBinFile sp else do
    let s ← randomBytes 32
    IO.FS.writeBinFile (dir / "secret.tmp") s
    IO.FS.rename (dir / "secret.tmp") sp
    pure s
  let mut w : World := { secret }
  -- 2. catalog
  let cp := dir / "catalog.log"
  if ← cp.pathExists then
    let cat ← IO.FS.readBinFile cp
    let (frames, valid) := parseFrames cat 0 #[] cat.size
    for (o, len) in frames do
      if let some ev := decodeEventPayload (cat.extract o (o + len)) then w := w.applyEvent ev
    if valid < cat.size then
      IO.eprintln s!"recover: catalog.log torn tail cut at {valid} of {cat.size} bytes"
      truncateFile cp.toString valid.toUInt64
  -- 3. sealed pages
  let pd := dir / "pages.dat"
  let pi := dir / "pages.idx"
  let pdSize ← fileSize pd
  let idx ← if ← pi.pathExists then IO.FS.readBinFile pi else pure .empty
  let nEnt := idx.size / idxEntry
  let (w', nValid, maxEnd) := applyIdx w idx pdSize 0 nEnt 0 nEnt
  w := { w' with pagesSize := maxEnd }
  if nValid * idxEntry < idx.size then
    IO.eprintln s!"recover: pages.idx cut to {nValid} entries ({idx.size} bytes before)"
    truncateFile pi.toString (nValid * idxEntry).toUInt64
  if maxEnd < pdSize then
    IO.eprintln s!"recover: pages.dat cut to {maxEnd} bytes ({pdSize} before)"
    truncateFile pd.toString maxEnd.toUInt64
  let sealedReadings := w.accepted
  let t1 ← IO.monoMsNow
  -- 4. journal segments
  let ents ← (dir / "journal").readDir
  let segs := (ents.filterMap fun e =>
    if e.fileName.startsWith "seg-" then (e.fileName.drop 4).toNat? else none).qsort (· < ·)
  let mut frames := 0
  for s in segs do
    let seg ← IO.FS.readBinFile (dir / "journal" / segName s)
    let (fs, valid) := parseFrames seg 0 #[] seg.size
    if valid < seg.size then IO.eprintln s!"recover: {segName s} torn tail at {valid} of {seg.size}"
    frames := frames + fs.size
    for (o, len) in fs do
      w := replayFrame w seg o (o + len) s.toUInt32 now len
  let next := (segs.back?.map (· + 1)).getD 0
  let low := (segs[0]?).getD next
  let t2 ← IO.monoMsNow
  IO.eprintln s!"recover: {w.users.size} users, {w.toks.size} tokens, {w.nDevs} devices; {sealedReadings} readings in {nEnt} pages ({t1 - t0} ms), {w.accepted - sealedReadings} from {frames} journal frames in {segs.size} segments ({t2 - t1} ms)"
  return { w with jseg := next.toUInt32, lowSeg := low.toUInt32 }

end Ledger
