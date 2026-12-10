import Std.Tactic.BVDecide
import Ledger.Codec
/-! # Codec theorems (C1–C3 of verification.md)

All statements are about the definitions the binary runs (`Ledger/Codec.lean`,
`Ledger/Render.lean`). C1 uses `bv_decide`, whose proof certificate is checked by compiled code
(an extra axiom `*._native.bv_decide.*`, the same trust as `Lean.ofReduceBool`); see PROGRESS.md. -/
namespace Ledger.Proofs
open Ledger.Codec Ledger.Render

/-- C1. Zigzag roundtrip (32-bit, wrapping). -/
theorem unzigzag_zigzag (x : UInt32) : unzigzag (zigzag x) = x := by
  unfold unzigzag zigzag
  apply UInt32.eq_of_toBitVec_eq
  simp only [UInt32.toBitVec_xor, UInt32.toBitVec_shiftLeft, UInt32.toBitVec_shiftRight,
    UInt32.toBitVec_sub, UInt32.toBitVec_and]
  simp [UInt32.toInt32]
  have h : ({ toUInt32 := x } : Int32).toBitVec = x.toBitVec := rfl
  rw [h]
  bv_decide

/-- C2. Wrapping delta: the decoder's `prevK + (k - prevK)` is `k`. -/
theorem add_sub_wrap (a b : UInt32) : a + (b - a) = b := by
  apply UInt32.eq_of_toBitVec_eq; simp; bv_omega

/-- C3. The scale check is sound by construction: an accepted `(e, k)` decodes to the exact bits. -/
theorem decodeVal_scaleOk {u : UInt32} {e : Nat} {k : Int32} (h : scaleOk u e = some k) :
    decodeVal e k = u := by
  unfold scaleOk at h
  dsimp only at h
  split at h
  · split at h
    · simp_all
    · simp at h
  · simp at h

/-- The table the hot path reads equals the spec's `pow10` on scales 0..9. -/
theorem pow10Tab_get (e : Nat) (h : e < 10) : pow10Tab.get! e = pow10 e := by
  match e, h with
  | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl
  | 5, _ => rfl | 6, _ => rfl | 7, _ => rfl | 8, _ => rfl | 9, _ => rfl

theorem toUInt32_pack (k : UInt32) : (((1 : UInt64) <<< 32) ||| k.toUInt64).toUInt32 = k := by
  apply UInt32.eq_of_toBitVec_eq
  simp

/-- C3 for the allocation-free check the encoder uses: if it accepts, the decoder reproduces the
    bits. -/
theorem scaleOkPacked_sound (u : UInt32) (e : UInt8) (he : e.toNat < 10)
    (h : scaleOkPacked u e >>> 32 = 1) :
    decodeVal e.toNat (scaleOkPacked u e).toUInt32.toInt32 = u := by
  unfold scaleOkPacked at *
  dsimp only at *
  simp only [pow10Tab_get e.toNat he] at *
  split at h
  · split at h
    · rename_i h1 hb
      rw [if_pos h1, if_pos hb, toUInt32_pack]
      simp only [Int32.toInt32_toUInt32]
      unfold decodeVal
      simpa using hb
    · simp at h
  · simp at h

/-- `findScale` (used for exceptions and keyframes) only returns pairs that decode exactly. -/
theorem findScale_go_sound (u : UInt32) : ∀ (fuel e : Nat) (e' : Nat) (k : Int32),
    e + fuel ≤ 10 → findScale.go u e fuel = some (e', k) → decodeVal e' k = u := by
  intro fuel
  induction fuel with
  | zero => intro e e' k _ h; simp [findScale.go] at h
  | succ n ih =>
    intro e e' k hb h
    unfold findScale.go at h
    dsimp only at h
    split at h
    · rename_i hr
      simp at h
      obtain ⟨rfl, rfl⟩ := h
      have he : (e.toUInt8).toNat = e := by
        simp [Nat.toUInt8, UInt8.toNat_ofNat]; omega
      have := scaleOkPacked_sound u e.toUInt8 (by omega) (by simpa using hr)
      rwa [he] at this
    · exact ih (e+1) e' k (by omega) h

theorem findScale_sound (u : UInt32) (e0 : Nat) (he0 : e0 < 10) (e : Nat) (k : Int32)
    (h : findScale u e0 = some (e, k)) : decodeVal e k = u := by
  unfold findScale at h
  dsimp only at h
  split at h
  · rename_i hr
    simp at h
    obtain ⟨rfl, rfl⟩ := h
    have he : (e0.toUInt8).toNat = e0 := by simp [Nat.toUInt8, UInt8.toNat_ofNat]; omega
    have := scaleOkPacked_sound u e0.toUInt8 (by omega) (by simpa using hr)
    rwa [he] at this
  · exact findScale_go_sound u 10 0 e k (by omega) h

end Ledger.Proofs
