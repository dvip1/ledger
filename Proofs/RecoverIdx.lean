import Proofs.ScanStore
import Proofs.RetireInv
/-! # W3 remainder: the pages.idx step and the sealed-record skip

* `replay_sealed_skip`: a journal record whose `seq` is below the device's sealed count (so its
  bytes are already in a sealed page) is skipped: the world is unchanged, replay moves on to the
  next record.
* `applyIdxEntry_ok` / `applyIdxEntry_bad`: a valid index entry that continues the device's
  sequence sets the device's `seq` to `firstSeq + cnt` and its `lastTs` to the entry's last
  timestamp, leaves every other device's `seq`/`lastTs` and every open page alone; an invalid one
  changes nothing and stops `applyIdx`.
* `applyIdx_dmeta_other`: `applyIdx` only changes devices named by applied entries. -/
set_option linter.unusedSimpArgs false

namespace Ledger.Proofs
open Ledger

theorem replay_sealed_skip (w : World) (p : ByteArray) (o stop : Nat) (seg : UInt32) (now : UInt64)
    (h1 : ¬ (o + 11 > stop)) (h2 : p.get! o = 2)
    (h3 : ¬ (o + 11 + (rd16 p (o + 9)).toNat > stop))
    (hseq : rd32 p (o + 5) ≠ w.seq (rd32 p (o + 1)).toNat) :
    replayRecord w p o stop seg now = (w, o + 11 + (rd16 p (o + 9)).toNat) := by
  unfold replayRecord
  have hb : (rd32 p (o + 5) != w.seq (rd32 p (o + 1)).toNat) = true := by simpa using hseq
  simp only [h1, h2, h3, hb, decide_false, Bool.false_or, Bool.or_true, bne_self_eq_false, Bool.false_eq_true,
    ite_false, ite_true]

/-- In particular a record with `seq` strictly below the device's count is skipped. -/
theorem replay_below_sealed (w : World) (p : ByteArray) (o stop : Nat) (seg : UInt32) (now : UInt64)
    (h1 : ¬ (o + 11 > stop)) (h2 : p.get! o = 2)
    (h3 : ¬ (o + 11 + (rd16 p (o + 9)).toNat > stop))
    (hlt : rd32 p (o + 5) < w.seq (rd32 p (o + 1)).toNat) :
    replayRecord w p o stop seg now = (w, o + 11 + (rd16 p (o + 9)).toNat) :=
  replay_sealed_skip w p o stop seg now h1 h2 h3 (fun h => by rw [h] at hlt; exact UInt32.lt_irrefl _ hlt)

theorem applyIdxEntry_bad (w : World) (idx : ByteArray) (e pdSize : Nat)
    (hbad : ((decide ((rd32 idx e).toNat ≥ w.nDevs) || decide ((rd64 idx (e + 16)).toNat + (rd32 idx (e + 24)).toNat > pdSize)
      || rd32 idx (e + 8) == 0) = true) ∨ rd32 idx (e + 4) ≠ w.seq (rd32 idx e).toNat) :
    applyIdxEntry w idx e pdSize = (w, false) := by
  unfold applyIdxEntry
  rcases hbad with h | h
  · simp only [h, ite_true]
  · have hb : (rd32 idx (e + 4) != w.seq (rd32 idx e).toNat) = true := by simpa using h
    simp only [hb, ite_true]
    split <;> rfl

theorem applyIdxEntry_ok (w : World) (idx : ByteArray) (e pdSize : Nat)
    (hgood : ((decide ((rd32 idx e).toNat ≥ w.nDevs) || decide ((rd64 idx (e + 16)).toNat + (rd32 idx (e + 24)).toNat > pdSize)
      || rd32 idx (e + 8) == 0) = false))
    (hs : rd32 idx (e + 4) = w.seq (rd32 idx e).toNat)
    (hsz : dmetaStride * (rd32 idx e).toNat + dmetaStride ≤ w.dmeta.size) :
    let d := (rd32 idx e).toNat
    let r := applyIdxEntry w idx e pdSize
    r.2 = true ∧ r.1.seq d = rd32 idx (e + 4) + rd32 idx (e + 8) ∧ r.1.lastTs d = (rd64 idx (e + 40)).toInt64 ∧
      (∀ d', d' ≠ d → r.1.seq d' = w.seq d' ∧ r.1.lastTs d' = w.lastTs d') ∧ r.1.opens = w.opens ∧
      r.1.devs = w.devs ∧ r.1.dmeta.size = w.dmeta.size := by
  intro d r
  have hb : (rd32 idx (e + 4) != w.seq (rd32 idx e).toNat) = false := by simp [hs]
  have hdm : r.1.dmeta = set64 (set32 w.dmeta (dmetaStride * d + 4) (rd32 idx (e + 4) + rd32 idx (e + 8)))
      (dmetaStride * d + 8) (rd64 idx (e + 40)) := by
    show (applyIdxEntry w idx e pdSize).1.dmeta = _
    unfold applyIdxEntry
    simp only [hgood, hb, Bool.false_eq_true, ite_false]
    rfl
  have hok : r.2 = true ∧ r.1.opens = w.opens ∧ r.1.devs = w.devs := by
    show (applyIdxEntry w idx e pdSize).2 = true ∧ (applyIdxEntry w idx e pdSize).1.opens = w.opens ∧
      (applyIdxEntry w idx e pdSize).1.devs = w.devs
    unfold applyIdxEntry
    simp only [hgood, hb, Bool.false_eq_true, ite_false]
    simp
  refine ⟨hok.1, ?_, ?_, fun d' hd' => ⟨?_, ?_⟩, hok.2.1, hok.2.2, by rw [hdm, size_set64, size_set32]⟩ <;>
    simp only [World.seq, World.lastTs] <;> rw [hdm] <;> unfold dmetaStride at * <;> dsimp only [d] at *
  · rw [rd32_set64_ne _ _ _ _ (by omega), rd32_set32_self _ _ _ (by omega)]
  · rw [rd64_set64_self _ _ _ (by rw [size_set32]; omega)]
  · rw [rd32_set64_ne _ _ _ _ (by omega), rd32_set32_ne _ _ _ _ (by omega)]
  · rw [rd64_set64_ne _ _ _ _ (by omega)]
    unfold rd64
    rw [rd32_set32_ne _ _ _ _ (by omega), rd32_set32_ne _ _ _ _ (by omega)]

/-- `applyIdx` keeps the open pages and devices, and the `seq`/`lastTs` of any device that no
    applied entry names. -/
theorem applyIdx_other (idx : ByteArray) (pdSize n : Nat) (d' : Nat) :
    ∀ (fuel : Nat) (w : World) (i maxEnd : Nat),
    dmetaStride * w.nDevs ≤ w.dmeta.size →
    (∀ j, i ≤ j → j < n → (rd32 idx (idxEntry * j)).toNat ≠ d') →
    (applyIdx w idx pdSize i n maxEnd fuel).1.seq d' = w.seq d' ∧
    (applyIdx w idx pdSize i n maxEnd fuel).1.lastTs d' = w.lastTs d' ∧
    (applyIdx w idx pdSize i n maxEnd fuel).1.opens = w.opens ∧
    (applyIdx w idx pdSize i n maxEnd fuel).1.devs = w.devs := by
  intro fuel
  induction fuel with
  | zero => intro w i m _ _; exact ⟨rfl, rfl, rfl, rfl⟩
  | succ f ih =>
    intro w i m hsz hne
    unfold applyIdx
    split
    · exact ⟨rfl, rfl, rfl, rfl⟩
    · next hi =>
      dsimp only
      by_cases hgood : ((decide ((rd32 idx (idxEntry * i)).toNat ≥ w.nDevs) ||
          decide ((rd64 idx (idxEntry * i + 16)).toNat + (rd32 idx (idxEntry * i + 24)).toNat > pdSize)
          || rd32 idx (idxEntry * i + 8) == 0) = true) ∨
          rd32 idx (idxEntry * i + 4) ≠ w.seq (rd32 idx (idxEntry * i)).toNat
      · rw [applyIdxEntry_bad _ _ _ _ hgood]
        exact ⟨rfl, rfl, rfl, rfl⟩
      · have hg1 : ((decide ((rd32 idx (idxEntry * i)).toNat ≥ w.nDevs) ||
            decide ((rd64 idx (idxEntry * i + 16)).toNat + (rd32 idx (idxEntry * i + 24)).toNat > pdSize)
            || rd32 idx (idxEntry * i + 8) == 0) = false) := by
          cases h : ((decide ((rd32 idx (idxEntry * i)).toNat ≥ w.nDevs) ||
            decide ((rd64 idx (idxEntry * i + 16)).toNat + (rd32 idx (idxEntry * i + 24)).toNat > pdSize)
            || rd32 idx (idxEntry * i + 8) == 0))
          · rfl
          · exact absurd (Or.inl h) hgood
        have hg2 : rd32 idx (idxEntry * i + 4) = w.seq (rd32 idx (idxEntry * i)).toNat :=
          Classical.byContradiction fun h => hgood (Or.inr h)
        have hdlt : (rd32 idx (idxEntry * i)).toNat < w.nDevs := by
          simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hg1; omega
        have hsz1 : dmetaStride * (rd32 idx (idxEntry * i)).toNat + dmetaStride ≤ w.dmeta.size := by
          have := Nat.mul_le_mul_left dmetaStride (show (rd32 idx (idxEntry * i)).toNat + 1 ≤ w.nDevs by omega)
          rw [Nat.mul_add, Nat.mul_one] at this; omega
        obtain ⟨k1, _, _, k4, k5, k6, k7⟩ := applyIdxEntry_ok w idx (idxEntry * i) pdSize hg1 hg2 hsz1
        rw [k1]
        simp only [Bool.not_true, Bool.false_eq_true, ite_false]
        obtain ⟨j1, j2, j3, j4⟩ := ih (applyIdxEntry w idx (idxEntry * i) pdSize).1 (i + 1) _
          (by unfold World.nDevs at *; rw [k6, k7]; exact hsz) (fun j h1 h2 => hne j (by omega) h2)
        have hn := hne i (Nat.le_refl _) (by omega)
        obtain ⟨s1, s2⟩ := k4 d' (Ne.symm hn)
        exact ⟨by rw [j1, s1], by rw [j2, s2], by rw [j3, k5], by rw [j4, k6]⟩

/-! R2 over runs with scan ticks -/

theorem sealWhere_dmeta (now : UInt64) (all : Bool) : ∀ (fuel : Nat) (w : World) (o : Out) (d : Nat),
    (sealWhere w o now all d fuel).1.dmeta = w.dmeta := by
  intro fuel
  induction fuel with
  | zero => intro w o d; rfl
  | succ f ih =>
    intro w o d
    unfold sealWhere
    split
    · dsimp only
      split
      · rw [ih, sealPage_dmeta]
      · exact ih w o (d + 1)
    · rfl

theorem bumpSeg_dmeta (w : World) (q : Bool) : (bumpSeg w q).dmeta = w.dmeta := by
  unfold bumpSeg; split <;> rfl

theorem raiseLow_dmeta (w : World) : (raiseLow w).dmeta = w.dmeta := by
  unfold raiseLow; dsimp only; split <;> rfl

set_option maxRecDepth 10000 in
theorem scan_dmeta (w : World) (o : Out) (now ms : UInt64) : (scan w o now ms).1.dmeta = w.dmeta := by
  unfold scan
  split
  · rfl
  · dsimp only
    rw [raiseLow_dmeta, bumpSeg_dmeta, sealWhere_dmeta]

/-- Readings for device `d` in a run of steps. -/
def stepPts (d : Nat) : List Step → List ByteArray
  | [] => []
  | .rd e pt _ _ :: t => if e = d then pt :: stepPts d t else stepPts d t
  | .tick _ _ :: t => stepPts d t

/-- **R2 (live, with scan ticks).** After any interleaving of accepted readings and scans, a
    device's `lastTs` is the timestamp of its last reading in the run, or unchanged if none. -/
theorem fullRun_lastTs (d : Nat) : ∀ (steps : List Step) (v : World) (o : Out),
    (∀ s ∈ steps, ∀ e pt now ms, s = .rd e pt now ms → dmetaStride * e + dmetaStride ≤ v.dmeta.size) →
    (fullRun v o steps).1.lastTs d =
      ((stepPts d steps).getLast?.map (fun pt => (rd64 pt 0).toInt64)).getD (v.lastTs d) := by
  intro steps
  induction steps with
  | nil => intro v o _; rfl
  | cons s t ih =>
    intro v o hsz
    cases s with
    | tick now ms =>
      simp only [fullRun, stepW, stepPts]
      have hl : (scan v o now ms).1.lastTs d = v.lastTs d := by
        unfold World.lastTs; rw [scan_dmeta]
      rw [ih _ _ (fun y hy e pt n m he => by rw [scan_dmeta]; exact hsz y (by simp [hy]) e pt n m he), hl]
    | rd e pt now ms =>
      have hsd := hsz (.rd e pt now ms) (by simp) e pt now ms rfl
      simp only [fullRun, stepW]
      rw [ih _ _ (fun y hy e' pt' n m he => by rw [appendReading_dmeta_size]; exact hsz y (by simp [hy]) e' pt' n m he),
        lastTs_append _ _ _ _ _ _ _ hsd]
      simp only [stepPts]
      by_cases hed : e = d
      · subst hed
        simp only [ite_true]
        cases h : (stepPts e t).getLast? with
        | none =>
          rw [List.getLast?_eq_none_iff] at h
          simp [h]
        | some l =>
          have hne : stepPts e t ≠ [] := by intro h0; rw [h0] at h; simp at h
          simp [List.getLast?_cons, h]
      · simp [hed]

end Ledger.Proofs
