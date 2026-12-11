import Proofs.Hist
/-! # Crash replay over batches with anything between them

`crash_recovery` chains batches as `liveRun` results directly (`liveSeq`). The live server does more
between two batches' readings: a `scan` tick (seals, segment bump, retirement bound) and the
`pagesSize`/`jsize`/`jseg` updates of `batch`. None of those touch `dmeta` (`seq`, `lastTs`) or
the device table, which is all journal replay looks at. `ChainG` therefore links batch `i`'s
start world to batch `i+1`'s only through `dmeta` and `devs`; `replay_segment_crashG` and
`crash_recoveryG` are `replay_segment_crash` and `crash_recovery` for such chains. -/
set_option linter.unusedSimpArgs false

namespace Ledger.Proofs
open Ledger

/-- A batch: the live world its readings start from, its (empty-journal) output buffer, and its
    accepted readings. -/
abbrev Batch := World × Out × List (Nat × ByteArray)

/-- Consecutive batches: each starts from a world with the `dmeta` and device table the previous
    batch's readings left (anything else may have changed in between); `vf` likewise after the
    last. -/
def ChainG (now ms : UInt64) : World → List Batch → World → Prop
  | v0, [], vf => vf.dmeta = v0.dmeta ∧ vf.devs = v0.devs
  | v0, (v, o, rs) :: t, vf => v.dmeta = v0.dmeta ∧ v.devs = v0.devs ∧ o.jrec = .empty ∧ RunOk now ms v o rs ∧
      ChainG now ms (liveRun v o now ms rs).1 t vf

def payloadsG (now ms : UInt64) : List Batch → List ByteArray
  | [] => []
  | (v, o, rs) :: t => (liveRun v o now ms rs).2.jrec :: payloadsG now ms t

def allRsG : List Batch → List (Nat × ByteArray)
  | [] => []
  | (_, _, rs) :: t => rs ++ allRsG t

def segRecsG (now ms : UInt64) : List Batch → List (Nat × ByteArray)
  | [] => []
  | (v, o, rs) :: t => runRecs now ms v o rs ++ segRecsG now ms t

theorem segRecsG_tags (now ms : UInt64) : ∀ (bs : List Batch),
    (segRecsG now ms bs).map Prod.fst = (allRsG bs).map Prod.fst := by
  intro bs
  induction bs with
  | nil => rfl
  | cons b t ih => obtain ⟨v, o, rs⟩ := b; simp [segRecsG, allRsG, runRecs_tags, ih]

theorem replay_segment_crashG (now ms : UInt64) (sg : UInt32) (now' : UInt64) (fut : List (Nat × ByteArray)) :
    ∀ (bs : List Batch) (A T : ByteArray) (w v0 vf : World) (K : Nat → Nat),
    w.devs = v0.devs → dmetaStride * w.nDevs ≤ w.dmeta.size → dmetaStride * v0.nDevs ≤ v0.dmeta.size →
    ChainG now ms v0 bs vf → (∀ x ∈ allRsG bs, x.1 < w.opens.size) →
    (∀ d, d < w.nDevs → StatusK w.dmeta v0.dmeta (allRsG bs ++ fut) d (K d)) →
    let R := replayEntries w (A ++ (frames (payloadsG now ms bs) ++ T)) sg now' (entries A.size (payloadsG now ms bs))
    (∀ d, d < w.nDevs → StatusK R.dmeta vf.dmeta fut d (K d - (allRsG bs).length)) ∧
    (∀ d, d < w.nDevs → R.opens[d]! = w.opens[d]! ++ devCat d ((segRecsG now ms bs).drop (K d))) ∧
    R.devs = w.devs ∧ R.dmeta.size = w.dmeta.size ∧ R.opens.size = w.opens.size := by
  intro bs
  induction bs with
  | nil =>
    intro A T w v0 vf K _ _ _ hc _ hS
    simp only [payloadsG, entries, frames, replayEntries, allRsG, segRecsG, List.nil_append, List.length_nil,
      Nat.sub_zero]
    refine ⟨fun d hd => by rw [hc.1]; simpa [allRsG] using hS d hd, fun d _ => by simp [devCat], ?_, ?_, ?_⟩ <;> simp
  | cons b t ih =>
    intro A T w v0 vf K hdv hwz hvz hok hops hS
    obtain ⟨v, o, rs⟩ := b
    obtain ⟨hvd, hvv, hj, hrun, hok'⟩ := hok
    simp only [payloadsG, entries, frames, replayEntries, allRsG, segRecsG]
    generalize hJ : (liveRun v o now ms rs).2.jrec = J
    have hfe := frame_eq J
    generalize hH : push32 (push32 .empty J.size.toUInt32) (crc32c J 0 J.size.toUSize 0) = Hd at hfe
    have hHs : Hd.size = 8 := by rw [← hH, size_push32, size_push32]; rfl
    have hb : A ++ (frame J ++ frames (payloadsG now ms t) ++ T) =
        (A ++ Hd) ++ J ++ (frames (payloadsG now ms t) ++ T) := by
      rw [hfe]; simp [ByteArray.append_assoc]
    rw [hb]
    have hst : ∀ d, d < w.nDevs → StatusK w.dmeta v.dmeta (rs ++ (allRsG t ++ fut)) d (K d) := by
      intro d hd; have := hS d hd; simp only [allRsG, List.append_assoc] at this; rw [hvd]; exact this
    have hvn : v.nDevs = v0.nDevs := by unfold World.nDevs; rw [hvv]
    have hrr := replay_run_crash now ms (A ++ Hd) sg now' (allRsG t ++ fut) rs w v o
      (frames (payloadsG now ms t) ++ T) J.size K (by rw [hdv, hvv]) hwz (by rw [hvn, hvd]; exact hvz) hrun
      (by have := liveRun_size now ms rs v o; rw [hJ] at this; omega)
      (fun x hx => hops x (by simp [allRsG, hx])) hst
    dsimp only at hrr
    rw [hJ, hj] at hrr
    simp only [ByteArray.size_append, hHs, ByteArray.size_empty, Nat.add_zero] at hrr
    obtain ⟨r1, r2, r3, r4, r5⟩ := hrr
    have hb2 : (A ++ Hd) ++ J ++ (frames (payloadsG now ms t) ++ T) =
        (A ++ frame J) ++ (frames (payloadsG now ms t) ++ T) := by
      rw [hfe]; simp [ByteArray.append_assoc]
    have hAs : (A ++ frame J).size = A.size + 8 + J.size := by rw [ByteArray.size_append, size_frame]; omega
    generalize hW : replayFrame w ((A ++ Hd) ++ J ++ (frames (payloadsG now ms t) ++ T))
        (A.size + 8) (A.size + 8 + J.size) sg now' J.size = W at r1 r2 r3 r4 r5
    have hWn : W.nDevs = w.nDevs := by unfold World.nDevs; rw [r3]
    have hln : (liveRun v o now ms rs).1.nDevs = v.nDevs := by unfold World.nDevs; rw [liveRun_devs]
    have := ih (A ++ frame J) T W (liveRun v o now ms rs).1 vf (fun d => K d - rs.length)
      (by rw [r3, hdv, liveRun_devs, hvv]) (by rw [hWn, r4]; exact hwz)
      (by rw [hln, liveRun_dmeta_size, hvn, hvd]; exact hvz) hok'
      (fun x hx => by rw [r5]; exact hops x (by simp [allRsG, hx])) (fun d hd => r1 d (by rw [← hWn]; exact hd))
    rw [hAs, ← hb2] at this
    obtain ⟨q1, q2, q3, q4, q5⟩ := this
    refine ⟨fun d hd => ?_, fun d hd => ?_, by rw [q3, r3], by rw [q4, r4], by rw [q5, r5]⟩
    · have := q1 d (by rw [hWn]; exact hd)
      rw [List.length_append, show K d - (rs.length + (allRsG t).length) = K d - rs.length - (allRsG t).length by omega]
      exact this
    · rw [q2 d (by rw [hWn]; exact hd), r2 d hd, ByteArray.append_assoc, List.drop_append, devCat_append',
        runRecs_length]

/-- **Crash recovery over a segment of batches with anything between them.** As `crash_recovery`,
    for batches chained by `ChainG` (scan ticks, `pagesSize`/`jseg` updates between batches allowed):
    replaying the segment from a recovered world `w` in which each device is `n d` readings into
    the segment gives every device the live `seq` and `lastTs` of `vf` (the world after the last
    batch), and an open page = its open page before replay ++ its segment records after the first
    `n d`. -/
theorem crash_recoveryG (now ms : UInt64) (sg : UInt32) (now' : UInt64) (bs : List Batch)
    (A T : ByteArray) (w v0 vf : World) (n : Nat → Nat)
    (hdv : w.devs = v0.devs) (hwz : dmetaStride * w.nDevs ≤ w.dmeta.size) (hvz : dmetaStride * v0.nDevs ≤ v0.dmeta.size)
    (hok : ChainG now ms v0 bs vf) (hops : ∀ x ∈ allRsG bs, x.1 < w.opens.size)
    (hn : ∀ d, d < w.nDevs → n d ≤ (devPts d (allRsG bs)).length ∧ (v0.seq d).toNat + n d < 2 ^ 32 ∧
      w.seq d = v0.seq d + (n d).toUInt32 ∧
      w.lastTs d = (if n d = 0 then v0.lastTs d else
        (((devPts d (allRsG bs))[n d - 1]?).map (fun pt => (rd64 pt 0).toInt64)).getD 0)) :
    let R := replayEntries w (A ++ (frames (payloadsG now ms bs) ++ T)) sg now' (entries A.size (payloadsG now ms bs))
    ∀ d, d < w.nDevs → R.seq d = vf.seq d ∧ R.lastTs d = vf.lastTs d ∧
      R.opens[d]! = w.opens[d]! ++ bcat ((devRecs d (segRecsG now ms bs)).drop (n d)) := by
  intro R
  have hex : ∀ d, ∃ k, d < w.nDevs → StatusK w.dmeta v0.dmeta (allRsG bs ++ []) d k ∧
      devCat d ((segRecsG now ms bs).drop k) = bcat ((devRecs d (segRecsG now ms bs)).drop (n d)) := by
    intro d
    by_cases hd : d < w.nDevs
    · obtain ⟨h1, h2, h3, h4⟩ := hn d hd
      have hnd : w.nDevs = v0.nDevs := by unfold World.nDevs; rw [hdv]
      have hsz : dmetaStride * d + dmetaStride ≤ v0.dmeta.size := by
        have := Nat.mul_le_mul_left dmetaStride (show d + 1 ≤ v0.nDevs by omega)
        rw [Nat.mul_add, Nat.mul_one] at this; omega
      obtain ⟨k, hk1, hk2⟩ := status_of_count w.dmeta d (allRsG bs ++ []) (segRecsG now ms bs) v0.dmeta (n d)
        (by rw [segRecsG_tags, List.append_nil]) (by simpa using h1) h2 hsz h3 (by simpa [tsAt, World.lastTs] using h4)
      exact ⟨k, fun _ => ⟨hk1, hk2⟩⟩
    · exact ⟨0, fun h => absurd h hd⟩
  let K := fun d => Classical.choose (hex d)
  have hK : ∀ d, d < w.nDevs → StatusK w.dmeta v0.dmeta (allRsG bs ++ []) d (K d) ∧
      devCat d ((segRecsG now ms bs).drop (K d)) = bcat ((devRecs d (segRecsG now ms bs)).drop (n d)) :=
    fun d hd => Classical.choose_spec (hex d) hd
  obtain ⟨r1, r2, _, _, _⟩ := replay_segment_crashG now ms sg now' [] bs A T w v0 vf K hdv hwz hvz hok hops
    (fun d hd => (hK d hd).1)
  intro d hd
  obtain ⟨k1, ⟨m1, m2⟩, _⟩ := r1 d hd
  simp only [List.length_nil, Nat.le_zero] at k1
  rw [k1] at m1 m2
  simp only [List.take_zero, dmRun] at m1 m2
  exact ⟨m1, m2, by rw [r2 d hd, (hK d hd).2]⟩

theorem devRecs_length_of_tags (d : Nat) : ∀ (L rs : List (Nat × ByteArray)), L.map Prod.fst = rs.map Prod.fst →
    (devRecs d L).length = (devPts d rs).length := by
  intro L
  induction L with
  | nil => intro rs h; cases rs with
    | nil => rfl
    | cons _ _ => simp at h
  | cons x t ih =>
    intro rs h
    cases rs with
    | nil => simp at h
    | cons y u =>
      obtain ⟨e, r⟩ := x; obtain ⟨e', pt⟩ := y
      simp only [List.map_cons, List.cons.injEq] at h
      obtain ⟨h1, h2⟩ := h
      subst h1
      simp only [devRecs, devPts]
      split <;> simp [ih u h2]

/-- **Crash recovery, one segment, composed.** Live: batches `bs` chained from the segment's base
    world `b` to the world `vf` at the crash (scans etc. between batches allowed, `ChainG`).
    Recovery: `W` is the world after the catalog and the sealed-page index (`Rel W vf`, which
    `fullRun_chains` gives for the index entries the run wrote), and the segment file holds the
    batches' journal frames followed by anything (`T`: torn or garbage tail). Assume the live
    history invariants `HistInv b vf` (from `fullRun_hist`) and `OpenInv vf` (from `fullRun_open`,
    history ending with the segment's records), J2 at the crash (`J2Inv vf`, first segment `s ≤
    lowSeg`, pages open at `b` name segments below `s`), and no `seq` wrap. Then replaying the
    segment as `recover` does gives every device exactly the live `seq` and `lastTs` at the crash,
    and an open page = its recovered open page before replay ++ its live open page at the crash.
    Scope: one journal segment; durability of exactly these frames and of the index entries behind
    `Rel` is assumed, not derived from the write order. -/
theorem crash_segment (now ms : UInt64) (sg : UInt32) (now' : UInt64) (bs : List Batch) (A T : ByteArray)
    (W b vf : World) (L0 : List (Nat × ByteArray)) (s : UInt32)
    (hok : ChainG now ms b bs vf) (hR : Rel W vf) (hbv : b.devs = vf.devs)
    (hbz : dmetaStride * b.nDevs ≤ b.dmeta.size)
    (H : HistInv b vf (allRsG bs)) (hO : OpenInv vf (L0 ++ segRecsG now ms bs))
    (hb : ∀ e, e < b.nDevs → b.omCount e ≠ 0 → rd32 b.omet (omStride * e + 8) < s)
    (hj : J2Inv vf) (hs : s ≤ vf.lowSeg)
    (hops : ∀ x ∈ allRsG bs, x.1 < W.opens.size)
    (hnw : ∀ d, d < vf.nDevs → (b.seq d).toNat + (devPts d (allRsG bs)).length < 2 ^ 32) :
    let R := replayEntries W (A ++ (frames (payloadsG now ms bs) ++ T)) sg now' (entries A.size (payloadsG now ms bs))
    ∀ d, d < W.nDevs → R.seq d = vf.seq d ∧ R.lastTs d = vf.lastTs d ∧ R.opens[d]! = W.opens[d]! ++ vf.opens[d]! := by
  intro R d hd
  obtain ⟨hWv, hwz, _, _⟩ := hR
  have hWn : W.nDevs = vf.nDevs := by unfold World.nDevs; rw [hWv]
  have hbn : b.nDevs = vf.nDevs := by unfold World.nDevs; rw [hbv]
  have hC := crash_hyps_all W vf b (allRsG bs) s ⟨hWv, hwz, by assumption, by assumption⟩ H hbn hb hj hs
  have hdv : d < vf.nDevs := by rw [← hWn]; exact hd
  have hfirst := open_after_base b vf (allRsG bs) d s hdv H hbn hb hj hs
  have main := crash_recoveryG now ms sg now' bs A T W b vf
    (fun d => (devPts d (allRsG bs)).length - (vf.omCount d).toNat) (by rw [hWv, hbv]) hwz hbz hok hops
    (fun d hd' => by
      have hd'' : d < vf.nDevs := by rw [← hWn]; exact hd'
      obtain ⟨c1, c2, c3⟩ := hC d hd''
      exact ⟨c1, by have := hnw d hd''; omega, c2, c3⟩) d hd
  obtain ⟨m1, m2, m3⟩ := main
  refine ⟨m1, m2, ?_⟩
  rw [m3]
  congr 1
  obtain ⟨o1, o2⟩ := hO d hdv
  rw [o2, devRecs_append, List.length_append]
  have hlen := devRecs_length_of_tags d (segRecsG now ms bs) (allRsG bs) (segRecsG_tags now ms bs)
  rw [hlen, show (devRecs d L0).length + (devPts d (allRsG bs)).length - (vf.omCount d).toNat =
      (devRecs d L0).length + ((devPts d (allRsG bs)).length - (vf.omCount d).toNat) by omega, List.drop_append,
    List.drop_of_length_le (l := devRecs d L0) (by omega), List.nil_append, Nat.add_sub_cancel_left]

end Ledger.Proofs
