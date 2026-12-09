import Ledger.Server
/-! Startup: rebuild the `World` from `./data` before the transport starts (so `/health`
answers only after recovery has finished).

1. `secret` (32 B HMAC key; created on first start).
2. `catalog.log`: fold `applyEvent` over the valid frame prefix; a torn tail is cut off so later
   appends never land behind garbage.
3. `journal/seg-*` in order: replay every record of every valid frame. Each start opens a fresh
   segment, so a torn tail in an old segment is never followed by new frames. -/
namespace Ledger

/-- Apply one journal record at `p[o..]`; returns the world and the next offset (`stop` when the
    record is malformed). The world is always returned (never an `Option`), so the caller holds
    no second reference to it and every update stays in place. -/
def replayRecord (w : World) (p : ByteArray) (o stop : Nat) : World × Nat :=
  if o + 5 > stop then (w, stop) else
  match p.get! o with
  | 1 =>
    if o + 5 + recSize > stop then (w, stop) else
    let d := (rd32 p (o+1)).toNat
    if d ≥ w.nDevs then (w, o + 5 + recSize) else
    let ts := (rd64 p (o+5)).toInt64
    if ts ≤ w.lastTs d then (w, o + 5 + recSize) else   -- defensive: never a duplicate
    let w := w.setLastTs d ts
    ({ w with hist := w.hist.modify d (fun h => pushSlice h p (o+5) recSize),
              accepted := w.accepted + 1 }, o + 5 + recSize)
  | _ => (w, stop)

def replayFrame (w : World) (p : ByteArray) (o stop : Nat) : (fuel : Nat) → World
  | 0 => w
  | fuel+1 =>
    if o ≥ stop then w else
    let (w, o') := replayRecord w p o stop
    replayFrame w p o' stop fuel

def segName (n : Nat) : String :=
  let s := toString n
  "seg-" ++ String.ofList (List.replicate (8 - s.length) '0') ++ s

def recover (dir : System.FilePath) : IO World := do
  IO.FS.createDirAll (dir / "journal")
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
      IO.FS.writeBinFile (dir / "catalog.tmp") (cat.extract 0 valid)
      IO.FS.rename (dir / "catalog.tmp") cp
  -- 3. journal segments
  let ents ← (dir / "journal").readDir
  let segs := (ents.filterMap fun e =>
    if e.fileName.startsWith "seg-" then (e.fileName.drop 4).toNat? else none).qsort (· < ·)
  for s in segs do
    let t0 ← IO.monoMsNow
    let seg ← IO.FS.readBinFile (dir / "journal" / segName s)
    let (frames, valid) := parseFrames seg 0 #[] seg.size
    let t1 ← IO.monoMsNow
    if valid < seg.size then IO.eprintln s!"recover: {segName s} torn tail at {valid} of {seg.size}"
    for (o, len) in frames do
      w := replayFrame w seg o (o + len) len
    let t2 ← IO.monoMsNow
    IO.eprintln s!"recover: {segName s}: {frames.size} frames, read+parse {t1-t0} ms, replay {t2-t1} ms"
  let next := (segs.back?.map (· + 1)).getD 0
  let low := (segs[0]?).getD next
  IO.eprintln s!"recover: {w.users.size} users, {w.toks.size} tokens, {w.nDevs} devices, {w.accepted} readings, segments {segs.size}"
  return { w with jseg := next.toUInt32, lowSeg := low.toUInt32 }

end Ledger
