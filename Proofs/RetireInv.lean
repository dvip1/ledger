import Proofs.Retire
import Proofs.Replay
import Proofs.Recovery
/-! # J2: retirement never deletes a journal segment that holds an unsealed record

Invariant `J2Inv`: `lowSeg ≤ jseg`, and every device with an open page has its page's journal
segment at or above `lowSeg`. C deletes only segments below `lowSeg` (`retire_below`), so a
segment with an open (not yet sealed) record is never deleted. The invariant holds for the fresh
world and is preserved by `sealPage`, `appendReading` (new records go to segment `jseg`) and
`scan` (which raises `lowSeg` to `minOpenSeg` and may start a new segment). -/
set_option linter.unusedSimpArgs false

namespace Ledger.Proofs
open Ledger

def J2Inv (w : World) : Prop :=
  w.lowSeg ≤ w.jseg ∧ omStride * w.nDevs = w.omet.size ∧
    ∀ e, e < w.nDevs → rd32 w.omet (omStride * e + 4) ≠ 0 → w.lowSeg ≤ rd32 w.omet (omStride * e + 8)

theorem rd32_set64_ne (b : ByteArray) (i j : Nat) (v : UInt64) (h : j + 4 ≤ i ∨ i + 8 ≤ j) :
    rd32 (set64 b i v) j = rd32 b j := by
  unfold set64
  rw [rd32_set32_ne _ _ _ _ (by omega), rd32_set32_ne _ _ _ _ (by omega)]

theorem sep (d e : Nat) (k l : Nat) (hk : k + 4 ≤ 32) (hl : l + 4 ≤ 32) (h : d ≠ e) :
    omStride * e + l + 4 ≤ omStride * d + k ∨ omStride * d + k + 4 ≤ omStride * e + l := by
  unfold omStride; rcases Nat.lt_or_gt_of_ne h with h | h <;> omega

theorem sealPage_J2 (w : World) (o : Out) (d : Nat) (hd : d < w.nDevs) (h : J2Inv w) :
    J2Inv (sealPage w o d).1 := by
  obtain ⟨h1, h2, h3⟩ := h
  unfold sealPage
  dsimp only
  split
  · exact ⟨h1, h2, h3⟩
  · next hc =>
    generalize (if (rd32 w.omet (omStride * d + 12) &&& 2147483647) + 1 ≥ keyEvery then _ else _) = es
    obtain ⟨enc, since⟩ := es
    refine ⟨h1, ?_, ?_⟩
    · simp only [World.nDevs, size_set32] at h2 ⊢; exact h2
    · intro e he hopen
      simp only [World.nDevs] at he hd h3 ⊢
      have hm : omStride * d + 8 ≤ w.omet.size := by
        have : omStride * (d + 1) ≤ omStride * w.devs.size := Nat.mul_le_mul_left _ (by omega)
        unfold World.nDevs at h2; unfold omStride at *; omega
      by_cases hed : e = d
      · subst hed
        exfalso; apply hopen
        rw [rd32_set32_ne _ _ _ _ (by omega), rd32_set32_self _ _ _ (by omega)]
      · rw [rd32_set32_ne _ _ _ _ (sep d e 12 4 (by omega) (by omega) (Ne.symm hed)),
          rd32_set32_ne _ _ _ _ (sep d e 4 4 (by omega) (by omega) (Ne.symm hed))] at hopen
        rw [rd32_set32_ne _ _ _ _ (by unfold omStride; omega), rd32_set32_ne _ _ _ _ (by unfold omStride; omega)]
        exact h3 e he hopen

theorem append_shape (v W' : World) (d : Nat) (s0 s1 : UInt32) (s2 s3 : UInt64)
    (hd : d < v.nDevs) (h : J2Inv v)
    (hl : W'.lowSeg = v.lowSeg) (hj : W'.jseg = v.jseg) (hv : W'.devs = v.devs)
    (ho : W'.omet = set32 (if (rd32 v.omet (omStride * d + 4) == 0) = true then
          set64 (set64 (set32 (set32 (set32 v.omet (omStride * d) s0) (omStride * d + 8) v.jseg)
            (omStride * d + 12) s1) (omStride * d + 16) s2) (omStride * d + 24) s3
        else v.omet) (omStride * d + 4) (rd32 v.omet (omStride * d + 4) + 1)) : J2Inv W' := by
  obtain ⟨h1, h2, h3⟩ := h
  unfold World.nDevs at hd h2 h3
  have hm : omStride * d + 32 ≤ v.omet.size := by
    have : omStride * (d + 1) ≤ omStride * v.devs.size := Nat.mul_le_mul_left _ (by omega)
    unfold omStride at *; omega
  refine ⟨by rw [hl, hj]; exact h1, ?_, ?_⟩
  · unfold World.nDevs; rw [hv, ho]
    split <;> (try simp only [size_set32, size_set64]) <;> exact h2
  · intro e he hopen
    unfold World.nDevs at he
    rw [hv] at he
    rw [hl, ho]
    rw [ho] at hopen
    by_cases hed : e = d
    · subst hed
      rw [rd32_set32_ne _ _ _ _ (by omega)]
      split
      · rw [rd32_set64_ne _ _ _ _ (by omega), rd32_set64_ne _ _ _ _ (by omega), rd32_set32_ne _ _ _ _ (by omega),
          rd32_set32_self _ _ _ (by simp only [size_set32]; omega)]
        exact h1
      · next hc => exact h3 e he (by simpa using hc)
    · rw [rd32_set32_ne _ _ _ _ (sep d e 4 4 (by omega) (by omega) (Ne.symm hed))] at hopen
      rw [rd32_set32_ne _ _ _ _ (sep d e 4 8 (by omega) (by omega) (Ne.symm hed))]
      have hs : ∀ l, l + 4 ≤ 32 → rd32 (set64 (set64 (set32 (set32 (set32 v.omet (omStride * d) s0)
          (omStride * d + 8) v.jseg) (omStride * d + 12) s1) (omStride * d + 16) s2) (omStride * d + 24) s3)
          (omStride * e + l) = rd32 v.omet (omStride * e + l) := by
        intro l hl
        have s0' := sep d e 0 l (by omega) hl (Ne.symm hed)
        have s8 := sep d e 8 l (by omega) hl (Ne.symm hed)
        have s12 := sep d e 12 l (by omega) hl (Ne.symm hed)
        have s16 : omStride * e + l + 4 ≤ omStride * d + 16 ∨ omStride * d + 16 + 8 ≤ omStride * e + l := by
          unfold omStride; rcases Nat.lt_or_gt_of_ne hed with h | h <;> omega
        have s24 : omStride * e + l + 4 ≤ omStride * d + 24 ∨ omStride * d + 24 + 8 ≤ omStride * e + l := by
          unfold omStride; rcases Nat.lt_or_gt_of_ne hed with h | h <;> omega
        rw [rd32_set64_ne _ _ _ _ s24, rd32_set64_ne _ _ _ _ s16, rd32_set32_ne _ _ _ _ s12,
          rd32_set32_ne _ _ _ _ s8, rd32_set32_ne _ _ _ _ (by simpa using s0')]
      split
      · next hc =>
        rw [ite_eq_left_of_eq_true _ _ (eq_true hc), hs 4 (by omega)] at hopen
        rw [hs 8 (by omega)]; exact h3 e he hopen
      · next hc =>
        rw [ite_eq_right_of_eq_false _ _ (eq_false hc)] at hopen
        exact h3 e he hopen

theorem appendReading_J2 (v : World) (o : Out) (d : Nat) (pt : ByteArray) (now ms : UInt64)
    (hd : d < v.nDevs) (h : J2Inv v) : J2Inv (appendReading v o d pt now ms).1 := by
  have A := fun W' => append_shape v W' d (rd32 v.dmeta (dmetaStride * d + 4))
    ((rd32 v.omet (omStride * d + 12) &&& 2147483647) |||
      (if ((Codec.encodeRecord v.enc (Codec.stride * d) pt 0 (rd64 v.dmeta (dmetaStride * d + 8)).toInt64).1.get! 0 &&& 1 == 1) = true
        then 2147483648 else 0))
    now (rd64 pt 0).toInt64.toUInt64 hd h
  unfold appendReading
  dsimp only
  split
  · refine sealPage_J2 _ _ _ ?_ ?_
    · unfold World.nDevs at hd ⊢; exact hd
    · exact A _ rfl rfl rfl rfl
  · exact A _ rfl rfl rfl rfl

theorem sealPage_jseg (w : World) (o : Out) (d : Nat) : (sealPage w o d).1.jseg = w.jseg := by
  unfold sealPage; dsimp only; split <;> rfl

theorem sealWhere_J2 (now : UInt64) (all : Bool) : ∀ (fuel : Nat) (w : World) (o : Out) (d : Nat),
    J2Inv w → J2Inv (sealWhere w o now all d fuel).1 ∧ (sealWhere w o now all d fuel).1.jseg = w.jseg ∧
      (sealWhere w o now all d fuel).1.devs = w.devs := by
  intro fuel
  induction fuel with
  | zero => intro w o d h; exact ⟨h, rfl, rfl⟩
  | succ f ih =>
    intro w o d h
    unfold sealWhere
    split
    · next hd =>
      dsimp only
      split
      · obtain ⟨h1, h2, h3⟩ := ih (sealPage w o d).1 (sealPage w o d).2 (d + 1) (sealPage_J2 w o d hd h)
        exact ⟨h1, by rw [h2, sealPage_jseg], by rw [h3, sealPage_devs]⟩
      · exact ih w o (d + 1) h
    · exact ⟨h, rfl, rfl⟩

theorem minOpenSeg_le_jseg (w : World) : minOpenSeg w ≤ w.jseg := minOpenFrom_le_m w _ _ _

theorem bumpSeg_J2 (w : World) (q : Bool) (h : J2Inv w) (hj : w.jseg.toNat + 1 < 2 ^ 32) : J2Inv (bumpSeg w q) := by
  unfold bumpSeg
  split
  · obtain ⟨a, b, c⟩ := h
    refine ⟨?_, b, c⟩
    show w.lowSeg ≤ w.jseg + 1
    rw [UInt32.le_iff_toNat_le] at a ⊢
    rw [UInt32.toNat_add]; simp; omega
  · exact h

theorem raiseLow_J2 (w : World) (h : J2Inv w) : J2Inv (raiseLow w) := by
  unfold raiseLow
  dsimp only
  split
  · obtain ⟨_, b, _⟩ := h
    exact ⟨minOpenSeg_le_jseg w, b, fun e he hopen => minOpenSeg_le w e he hopen⟩
  · exact h

theorem bumpSeg_jseg_le (w : World) (q : Bool) : (bumpSeg w q).jseg.toNat ≤ w.jseg.toNat + 1 := by
  unfold bumpSeg; split
  · show (w.jseg + 1).toNat ≤ _; rw [UInt32.toNat_add]; simp; omega
  · omega

set_option maxRecDepth 10000 in
/-- **J2.** `scan` keeps the retirement invariant (given that the segment counter does not wrap
    around 2^32). -/
theorem scan_J2 (w : World) (o : Out) (now ms : UInt64) (h : J2Inv w) (hj : w.jseg.toNat + 1 < 2 ^ 32) :
    J2Inv (scan w o now ms).1 := by
  unfold scan
  split
  · exact h
  · dsimp only
    have := sealWhere_J2 now (decide (ms - w.lastDataMs ≥ quietMs)) (({ w with nextScanMs := ms + 1000 } : World).nDevs)
      { w with nextScanMs := ms + 1000 } o 0 ⟨h.1, h.2.1, h.2.2⟩
    exact raiseLow_J2 _ (bumpSeg_J2 _ _ this.1 (by rw [this.2.1]; exact hj))

/-- **J2 (fresh world).** The empty world satisfies the invariant. -/
theorem J2Inv_init (w : World) (h0 : w.lowSeg ≤ w.jseg) (hd : w.nDevs = 0) (ho : w.omet.size = 0) : J2Inv w :=
  ⟨h0, by rw [hd, ho, Nat.mul_zero], fun e he => by omega⟩

theorem rd32_zeros (n i : Nat) (h : i + 4 ≤ n) : rd32 (ByteArray.mk (Array.replicate n 0)) i = 0 := by
  unfold rd32
  have g : ∀ j, j < n → (ByteArray.mk (Array.replicate n 0)).get! j = 0 := by
    intro j hj; rw [get!_eq_byteZ]; unfold Codec.byteZ
    have h' : j < (ByteArray.mk (Array.replicate n (0 : UInt8))).size := by
      show j < (Array.replicate n (0 : UInt8)).size; simp; omega
    rw [dif_pos h']
    show (Array.replicate n (0 : UInt8))[j]'(by simpa using hj) = 0
    simp
  rw [g i (by omega), g (i+1) (by omega), g (i+2) (by omega), g (i+3) (by omega)]; rfl

/-- **J2.** Catalog events (sign-up, tokens, device registration) keep the invariant: a new
    device starts with no open page. -/
theorem applyEvent_J2 (w : World) (ev : Event) (h : J2Inv w) : J2Inv (w.applyEvent ev) := by
  obtain ⟨h1, h2, h3⟩ := h
  cases ev with
  | signup email salt hash =>
    simp only [World.applyEvent]
    by_cases hc : w.emails.contains email = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]; exact ⟨h1, h2, h3⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]; exact ⟨h1, h2, h3⟩
  | tokNew owner secret name => exact ⟨h1, h2, h3⟩
  | tokRevoke t => exact ⟨h1, h2, h3⟩
  | devReg srno tok key lat lon name =>
    simp only [World.applyEvent]
    split
    · exact ⟨h1, by simp [World.nDevs] at h2 ⊢; exact h2, fun e he => h3 e (by simpa [World.nDevs] using he)⟩
    · unfold World.nDevs at h2 h3
      refine ⟨h1, ?_, ?_⟩
      · have hz : (ByteArray.mk (Array.replicate omStride (0 : UInt8))).size = omStride := by
          show (Array.replicate omStride (0 : UInt8)).size = omStride; simp
        simp only [World.nDevs, ByteArray.size_append, hz, Array.size_push]; rw [← h2]; unfold omStride; omega
      · intro e he hopen
        simp [World.nDevs] at he
        dsimp only at hopen ⊢
        by_cases hlt : e < w.devs.size
        · have hb : omStride * e + 8 + 4 ≤ w.omet.size := by
            have : omStride * (e + 1) ≤ omStride * w.devs.size := Nat.mul_le_mul_left _ (by omega)
            unfold omStride at *; omega
          rw [rd32_append_left _ _ _ (by omega)] at hopen
          rw [rd32_append_left _ _ _ (by omega)]
          exact h3 e hlt hopen
        · exfalso; apply hopen
          have he' : e = w.devs.size := by omega
          subst he'
          rw [show omStride * w.devs.size + 4 = w.omet.size + 4 by rw [h2], rd32_append_right]
          exact rd32_zeros _ _ (by unfold omStride; omega)

end Ledger.Proofs