import Proofs.Journal
/-! # J2 (step): retirement never passes an open record

`scan` raises `lowSeg` to `minOpenSeg`, and C deletes journal segments below `lowSeg`. The
journal segment of every device's open page is at least `minOpenSeg`, so no segment holding an
unsealed record is deleted by that step. (The invariant across all batches, that `lowSeg` never
exceeds an open record's segment later on, is not proved here.) -/
namespace Ledger.Proofs
open Ledger

theorem minOpenFrom_le_m (w : World) : ∀ (fuel d : Nat) (m : UInt32), minOpenFrom w m d fuel ≤ m := by
  intro fuel
  induction fuel with
  | zero => intro d m; exact UInt32.le_refl _
  | succ f ih =>
    intro d m
    simp only [minOpenFrom]
    refine UInt32.le_trans (ih _ _) ?_
    split
    · next h => simp at h; exact UInt32.le_of_lt h.2
    · exact UInt32.le_refl _

theorem minOpenFrom_le (w : World) : ∀ (fuel d : Nat) (m : UInt32) (e : Nat), d ≤ e → e < d + fuel →
    rd32 w.omet (omStride * e + 4) ≠ 0 → minOpenFrom w m d fuel ≤ rd32 w.omet (omStride * e + 8) := by
  intro fuel
  induction fuel with
  | zero => intro d m e h1 h2; omega
  | succ f ih =>
    intro d m e h1 h2 hopen
    simp only [minOpenFrom]
    by_cases he : e = d
    · subst he
      refine UInt32.le_trans (minOpenFrom_le_m w _ _ _) ?_
      split
      · exact UInt32.le_refl _
      · next h =>
        simp [hopen] at h
        exact h
    · exact ih (d+1) _ e (by omega) (by omega) hopen

/-- **J2 (step).** Every device with an open page has its journal segment at or above
    `minOpenSeg`, the bound `scan` gives to retirement. -/
theorem minOpenSeg_le (w : World) (d : Nat) (hd : d < w.nDevs) (hopen : rd32 w.omet (omStride * d + 4) ≠ 0) :
    minOpenSeg w ≤ rd32 w.omet (omStride * d + 8) :=
  minOpenFrom_le w w.nDevs 0 w.jseg d (by omega) (by omega) hopen

end Ledger.Proofs
