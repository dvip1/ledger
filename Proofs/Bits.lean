import Std.Tactic.BVDecide
import Ledger.Codec
/-! # C5: the bit writer and the bit reader agree

The writer state `(buf, acc, n)` denotes a bit stream: the bits of `buf` (byte 0 first, least
significant bit first), then the low `n` bits of `acc`. `stream w k` is bit `k` of it. We prove that
`wr` appends the low `width` bits of a value, that `wfinish` produces bytes carrying exactly that
stream, and that `readBits` at position `p` returns the `width` bits of the bytes from `p` on.
Together: a field written with `wr` reads back with `readBits` at the position it was written
(`readBits_wr`), whatever is written after it. -/
set_option linter.unusedSimpArgs false

namespace Ledger.Proofs
open Ledger Ledger.Codec

/-- Bit `k` of a byte array, LSB-first within each byte; `false` past the end. -/
def bitOf (b : ByteArray) (k : Nat) : Bool := (byteZ b (k / 8)).toBitVec.getLsbD (k % 8)

theorem byteZ_push (b : ByteArray) (x : UInt8) (i : Nat) :
    byteZ (b.push x) i = if i < b.size then byteZ b i else if i = b.size then x else 0 := by
  unfold byteZ
  simp only [ByteArray.size_push]
  by_cases h1 : i < b.size
  · have h2 : i < b.size + 1 := by omega
    simp only [h1, h2, dite_true, ite_true]
    have := ByteArray.getElem!_push b x i
    simp [Nat.ne_of_lt h1] at this
    rw [← getElem!_pos (b.push x) i (by simp; omega), this, getElem!_pos b i h1]
  · by_cases h3 : i = b.size
    · subst h3
      simp
      have := ByteArray.getElem!_push_eq b x
      rw [← getElem!_pos (b.push x) b.size (by simp)]; exact this
    · have h4 : ¬ i < b.size + 1 := by omega
      simp [h1, h3, h4]

theorem bitOf_push (b : ByteArray) (x : UInt8) (k : Nat) :
    bitOf (b.push x) k =
      if k < 8 * b.size then bitOf b k
      else if k < 8 * b.size + 8 then x.toBitVec.getLsbD (k - 8 * b.size) else false := by
  unfold bitOf
  rw [byteZ_push]
  by_cases h1 : k < 8 * b.size
  · have : k / 8 < b.size := by omega
    simp [h1, this]
  · have : ¬ k / 8 < b.size := by omega
    simp only [h1, this, ite_false]
    by_cases h2 : k < 8 * b.size + 8
    · have e : k / 8 = b.size := by omega
      have e2 : k % 8 = k - 8 * b.size := by omega
      simp [h2, e, e2]
    · have e : k / 8 ≠ b.size := by omega
      simp [h2, e]

theorem u8_bit (a : UInt64) (j : Nat) (h : j < 8) : a.toUInt8.toBitVec.getLsbD j = a.toBitVec.getLsbD j := by
  simp [h]

theorem shr8_bit (a : UInt64) (j : Nat) : (a >>> 8).toBitVec.getLsbD j = a.toBitVec.getLsbD (j + 8) := by
  simp [UInt64.toBitVec_shiftRight, BitVec.getLsbD_ushiftRight, Nat.add_comm]

theorem bitOf_ge (b : ByteArray) (k : Nat) (h : 8 * b.size ≤ k) : bitOf b k = false := by
  unfold bitOf byteZ
  have : ¬ k / 8 < b.size := by omega
  simp [this]

theorem bitOf_pushLowBytes (f : Nat) : ∀ (buf : ByteArray) (acc : UInt64) (k : Nat),
    bitOf (pushLowBytes buf acc f) k =
      if k < 8 * buf.size then bitOf buf k
      else if k < 8 * buf.size + 8 * f then acc.toBitVec.getLsbD (k - 8 * buf.size) else false := by
  induction f with
  | zero => intro buf acc k; simp [pushLowBytes]; intro h; simp [bitOf_ge buf k h]; omega
  | succ f ih =>
    intro buf acc k
    simp only [pushLowBytes]
    rw [ih, bitOf_push]
    simp only [ByteArray.size_push]
    by_cases h1 : k < 8 * buf.size
    · have : k < 8 * (buf.size + 1) := by omega
      simp [h1, this]
    · by_cases h2 : k < 8 * buf.size + 8
      · have : k < 8 * (buf.size + 1) := by omega
        have h3 : k < 8 * buf.size + 8 * (f + 1) := by omega
        simp only [this, h1, h2, h3, ite_true, ite_false]
        exact u8_bit acc _ (by omega)
      · have : ¬ k < 8 * (buf.size + 1) := by omega
        simp only [this, h1, h2, ite_false]
        by_cases h4 : k < 8 * (buf.size + 1) + 8 * f
        · have h5 : k < 8 * buf.size + 8 * (f + 1) := by omega
          simp only [h4, h5, ite_true, shr8_bit]
          congr 1; omega
        · have h5 : ¬ k < 8 * buf.size + 8 * (f + 1) := by omega
          simp only [h4, h5, ite_false]

theorem wmask_eq (w : UInt64) (h : w ≤ 32) (h0 : w ≠ 0) : wmask w = (0xFFFFFFFFFFFFFFFF : UInt64) >>> (64 - w) := by
  unfold wmask; bv_decide

theorem wmask_bit (w : UInt64) (h : w ≤ 32) (i : Nat) : (wmask w).toBitVec.getLsbD i = decide (i < w.toNat) := by
  by_cases h0 : w = 0
  · subst h0; simp [wmask]
  rw [wmask_eq w h h0]
  have : w.toNat ≤ 32 := by simpa [UInt64.le_iff_toNat_le] using h
  have : w.toNat ≠ 0 := by intro e; apply h0; exact UInt64.toNat_inj.mp (by simpa using e)
  simp [UInt64.toBitVec_shiftRight]
  have e : (18446744073709551616 - w.toNat) % 64 = 64 - w.toNat := by omega
  rw [e]
  have ao : (18446744073709551615#64) = BitVec.allOnes 64 := by decide
  rw [ao, BitVec.getLsbD_allOnes]
  by_cases hi : i < w.toNat <;> simp [hi] <;> omega

theorem ins_bit (acc v n width : UInt64) (hn : n.toNat < 64) (hw : width ≤ 32) (j : Nat) :
    (acc ||| ((v &&& wmask width) <<< n)).toBitVec.getLsbD j =
      (acc.toBitVec.getLsbD j || (decide (j < 64) && decide (n.toNat ≤ j) && decide (j < n.toNat + width.toNat) && v.toBitVec.getLsbD (j - n.toNat))) := by
  simp [UInt64.toBitVec_shiftLeft, wmask_bit width hw]
  rw [Nat.mod_eq_of_lt hn]
  by_cases a : j < 64 <;> by_cases b : n.toNat ≤ j <;> by_cases c : j < n.toNat + width.toNat <;>
    simp [a, b, c] <;> first | omega | (intro; omega) | skip
  all_goals
    have d : ¬ j < n.toNat := by omega
    have e : j - n.toNat < width.toNat := by omega
    simp [d, e]

theorem push32_eq (buf : ByteArray) (acc : UInt64) : push32 buf acc.toUInt32 = pushLowBytes buf acc 4 := by
  simp only [push32, pushLowBytes]
  have e1 : acc.toUInt32.toUInt8 = acc.toUInt8 := by bv_decide
  have e2 : (acc.toUInt32 >>> 8).toUInt8 = (acc >>> 8).toUInt8 := by bv_decide
  have e3 : (acc.toUInt32 >>> 16).toUInt8 = (acc >>> 8 >>> 8).toUInt8 := by bv_decide
  have e4 : (acc.toUInt32 >>> 24).toUInt8 = (acc >>> 8 >>> 8 >>> 8).toUInt8 := by bv_decide
  rw [e1, e2, e3, e4]

/-! Writer semantics -/

/-- Number of bits written. -/
def wlen (w : W) : Nat := 8 * w.1.size + w.2.2.toNat

/-- Writer invariant: at most 64 pending bits, and none set above them. -/
def WValid (w : W) : Prop := w.2.2.toNat ≤ 64 ∧ ∀ j, w.2.2.toNat ≤ j → w.2.1.toBitVec.getLsbD j = false

/-- The bit stream a writer denotes. -/
def stream (w : W) (k : Nat) : Bool :=
  if k < 8 * w.1.size then bitOf w.1 k else w.2.1.toBitVec.getLsbD (k - 8 * w.1.size)

theorem stream_ge (w : W) (hv : WValid w) (k : Nat) (hk : wlen w ≤ k) : stream w k = false := by
  unfold stream; unfold wlen at hk
  have : ¬ k < 8 * w.1.size := by omega
  simp only [this, ite_false]
  exact hv.2 _ (by omega)

/-- `wfinish` emits exactly the stream (and zeros after it). -/
theorem bitOf_wfinish (w : W) (hv : WValid w) (k : Nat) : bitOf (wfinish w) k = stream w k := by
  unfold wfinish stream
  rw [bitOf_pushLowBytes]
  by_cases h1 : k < 8 * w.1.size
  · simp [h1]
  · simp only [h1, ite_false]
    split
    · rfl
    · exact (hv.2 _ (by omega)).symm

theorem acc_shr32_bit (a : UInt64) (j : Nat) : (a >>> 32).toBitVec.getLsbD j = a.toBitVec.getLsbD (j + 32) := by
  simp [UInt64.toBitVec_shiftRight, BitVec.getLsbD_ushiftRight, Nat.add_comm]

/-- `wr` appends the low `width` bits of `v`. -/
theorem wr_spec (buf : ByteArray) (acc n v width : UInt64) (hv : WValid (buf, acc, n)) (hw : width ≤ 32) :
    WValid (wr (buf, acc, n) v width) ∧ wlen (wr (buf, acc, n) v width) = wlen (buf, acc, n) + width.toNat ∧
    ∀ k, stream (wr (buf, acc, n) v width) k =
      if k < wlen (buf, acc, n) then stream (buf, acc, n) k
      else if k < wlen (buf, acc, n) + width.toNat then v.toBitVec.getLsbD (k - wlen (buf, acc, n))
      else false := by
  obtain ⟨hn, hz⟩ := hv
  simp only at hn hz
  have hw' : width.toNat ≤ 32 := by simpa [UInt64.le_iff_toNat_le] using hw
  have hsum : (n + width).toNat = n.toNat + width.toNat := by
    rw [UInt64.toNat_add]; omega
  unfold wr
  simp only
  by_cases hf : n + width > 64
  · have hf' : n.toNat + width.toNat > 64 := by
      rw [GT.gt, UInt64.lt_iff_toNat_lt, hsum] at hf; simpa using hf
    simp only [hf, ite_true]
    have hn32 : (n - 32).toNat = n.toNat - 32 := by rw [UInt64.toNat_sub_of_le] <;> simp [UInt64.le_iff_toNat_le] <;> omega
    have hn' : (n - 32 + width).toNat = n.toNat - 32 + width.toNat := by
      rw [UInt64.toNat_add, hn32]; omega
    have hlt : (n - 32).toNat < 64 := by omega
    rw [push32_eq]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · simp only; omega
    · intro j hj; simp only at hj ⊢
      rw [ins_bit _ _ _ _ hlt hw, acc_shr32_bit, hz _ (by omega)]
      simp; omega
    · simp only [wlen]; rw [hn']
      simp [pushLowBytes, ByteArray.size_push]; omega
    · intro k
      simp only [stream, wlen]
      have hs : (pushLowBytes buf acc 4).size = buf.size + 4 := by simp [pushLowBytes, ByteArray.size_push]
      rw [hs]
      by_cases k1 : k < 8 * (buf.size + 4)
      · simp only [k1, ite_true]
        rw [bitOf_pushLowBytes]
        have k2 : k < 8 * buf.size + n.toNat := by omega
        simp only [k2, ite_true]
        by_cases k3 : k < 8 * buf.size
        · simp [k3]
        · have k4 : k < 8 * buf.size + 8 * 4 := by omega
          simp [k3, k4]
      · simp only [k1, ite_false]
        rw [ins_bit _ _ _ _ hlt hw, acc_shr32_bit, hn32]
        have k3 : ¬ k < 8 * buf.size := by omega
        simp only [k3, ite_false]
        by_cases k2 : k < 8 * buf.size + n.toNat
        · simp only [k2, ite_true]
          have e : k - 8 * (buf.size + 4) + 32 = k - 8 * buf.size := by omega
          rw [e]
          have : ¬ (n.toNat - 32 ≤ k - 8 * (buf.size + 4)) := by omega
          simp [this]
        · simp only [k2, ite_false]
          rw [hz _ (by omega)]
          by_cases k5 : k < 8 * buf.size + n.toNat + width.toNat
          · have a1 : k - 8 * (buf.size + 4) < 64 := by omega
            have a2 : n.toNat - 32 ≤ k - 8 * (buf.size + 4) := by omega
            have a3 : k - 8 * (buf.size + 4) < n.toNat - 32 + width.toNat := by omega
            have e : k - 8 * (buf.size + 4) - (n.toNat - 32) = k - (8 * buf.size + n.toNat) := by omega
            simp [k5, a1, a2, a3, e]
          · have a3 : ¬ k - 8 * (buf.size + 4) < n.toNat - 32 + width.toNat := by omega
            simp [k5, a3]
  · have hf' : ¬ n.toNat + width.toNat > 64 := by
      intro h; apply hf; rw [GT.gt, UInt64.lt_iff_toNat_lt, hsum]; simpa using h
    simp only [hf, ite_false]
    by_cases h64 : n.toNat < 64
    · refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
      · simp only; omega
      · intro j hj; simp only at hj ⊢
        rw [ins_bit _ _ _ _ h64 hw, hz _ (by omega)]
        simp; omega
      · simp only [wlen]; omega
      · intro k
        simp only [stream, wlen]
        by_cases k1 : k < 8 * buf.size
        · have : k < 8 * buf.size + n.toNat := by omega
          simp [k1, this]
        · simp only [k1, ite_false]
          rw [ins_bit _ _ _ _ h64 hw]
          by_cases k2 : k < 8 * buf.size + n.toNat
          · have : ¬ n.toNat ≤ k - 8 * buf.size := by omega
            simp [k2, this]
          · rw [hz _ (by omega)]
            by_cases k5 : k < 8 * buf.size + n.toNat + width.toNat
            · have a1 : k - 8 * buf.size < 64 := by omega
              have a2 : n.toNat ≤ k - 8 * buf.size := by omega
              have a3 : k - 8 * buf.size < n.toNat + width.toNat := by omega
              have e : k - 8 * buf.size - n.toNat = k - (8 * buf.size + n.toNat) := by omega
              simp [k2, k5, a1, a2, a3, e]
            · have a3 : ¬ k - 8 * buf.size < n.toNat + width.toNat := by omega
              simp [k2, k5, a3]
    · -- n = 64, so width = 0: nothing is appended
      have hw0 : width = 0 := by
        apply UInt64.toNat_inj.mp; simp; omega
      subst hw0
      have m0 : wmask 0 = 0 := by decide
      simp only [m0, UInt64.and_zero, UInt64.zero_shiftLeft, UInt64.or_zero, UInt64.add_zero]
      refine ⟨⟨hn, hz⟩, by simp [wlen], ?_⟩
      intro k
      simp only [UInt64.toNat_zero, Nat.add_zero]
      split
      · rfl
      · rename_i hk; exact stream_ge _ ⟨hn, hz⟩ k (by simp only [wlen] at hk ⊢; omega)

/-! Reader semantics -/

theorem get!_eq_byteZ (b : ByteArray) (i : Nat) : b.get! i = byteZ b i := by
  unfold byteZ
  split
  · rename_i h; simp [ByteArray.get!, h]; rfl
  · rename_i h; simp [ByteArray.get!, h]; rfl

def rd64e (x0 x1 x2 x3 x4 x5 x6 x7 : UInt8) : UInt64 :=
  x0.toUInt64 ||| (x1.toUInt64 <<< 8) ||| (x2.toUInt64 <<< 16) ||| (x3.toUInt64 <<< 24) |||
  (x4.toUInt64 <<< 32) ||| (x5.toUInt64 <<< 40) ||| (x6.toUInt64 <<< 48) ||| (x7.toUInt64 <<< 56)

theorem rd64e_bit (f : Nat → UInt8) (t : Nat) :
    (rd64e (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7)).toBitVec.getLsbD t =
      ((f (t / 8)).toBitVec.getLsbD (t % 8) && decide (t < 64)) := by
  simp [rd64e, UInt64.toBitVec_shiftLeft]
  by_cases hge : 64 ≤ t
  · have : ¬ t < 64 := by omega
    simp [this]
  have h64 : t < 64 := by omega
  by_cases c0 : 0 ≤ t ∧ t < 8
  · have hm : t % 8 = t - 0 := by omega
    have hd : t / 8 = 0 := by omega
    have f0 : t < 8 := by omega
    have f1 : t < 16 := by omega
    have f2 : t < 24 := by omega
    have f3 : t < 32 := by omega
    have f4 : t < 40 := by omega
    have f5 : t < 48 := by omega
    have f6 : t < 56 := by omega
    have f7 : t < 64 := by omega
    simp (disch := omega) [h64, hm, hd, f0, f1, f2, f3, f4, f5, f6, f7, BitVec.getLsbD_of_ge] <;> omega
  by_cases c1 : 8 ≤ t ∧ t < 16
  · have hm : t % 8 = t - 8 := by omega
    have hd : t / 8 = 1 := by omega
    have f0 : ¬ t < 8 := by omega
    have f1 : t < 16 := by omega
    have f2 : t < 24 := by omega
    have f3 : t < 32 := by omega
    have f4 : t < 40 := by omega
    have f5 : t < 48 := by omega
    have f6 : t < 56 := by omega
    have f7 : t < 64 := by omega
    simp (disch := omega) [h64, hm, hd, f0, f1, f2, f3, f4, f5, f6, f7, BitVec.getLsbD_of_ge] <;> omega
  by_cases c2 : 16 ≤ t ∧ t < 24
  · have hm : t % 8 = t - 16 := by omega
    have hd : t / 8 = 2 := by omega
    have f0 : ¬ t < 8 := by omega
    have f1 : ¬ t < 16 := by omega
    have f2 : t < 24 := by omega
    have f3 : t < 32 := by omega
    have f4 : t < 40 := by omega
    have f5 : t < 48 := by omega
    have f6 : t < 56 := by omega
    have f7 : t < 64 := by omega
    simp (disch := omega) [h64, hm, hd, f0, f1, f2, f3, f4, f5, f6, f7, BitVec.getLsbD_of_ge] <;> omega
  by_cases c3 : 24 ≤ t ∧ t < 32
  · have hm : t % 8 = t - 24 := by omega
    have hd : t / 8 = 3 := by omega
    have f0 : ¬ t < 8 := by omega
    have f1 : ¬ t < 16 := by omega
    have f2 : ¬ t < 24 := by omega
    have f3 : t < 32 := by omega
    have f4 : t < 40 := by omega
    have f5 : t < 48 := by omega
    have f6 : t < 56 := by omega
    have f7 : t < 64 := by omega
    simp (disch := omega) [h64, hm, hd, f0, f1, f2, f3, f4, f5, f6, f7, BitVec.getLsbD_of_ge] <;> omega
  by_cases c4 : 32 ≤ t ∧ t < 40
  · have hm : t % 8 = t - 32 := by omega
    have hd : t / 8 = 4 := by omega
    have f0 : ¬ t < 8 := by omega
    have f1 : ¬ t < 16 := by omega
    have f2 : ¬ t < 24 := by omega
    have f3 : ¬ t < 32 := by omega
    have f4 : t < 40 := by omega
    have f5 : t < 48 := by omega
    have f6 : t < 56 := by omega
    have f7 : t < 64 := by omega
    simp (disch := omega) [h64, hm, hd, f0, f1, f2, f3, f4, f5, f6, f7, BitVec.getLsbD_of_ge] <;> omega
  by_cases c5 : 40 ≤ t ∧ t < 48
  · have hm : t % 8 = t - 40 := by omega
    have hd : t / 8 = 5 := by omega
    have f0 : ¬ t < 8 := by omega
    have f1 : ¬ t < 16 := by omega
    have f2 : ¬ t < 24 := by omega
    have f3 : ¬ t < 32 := by omega
    have f4 : ¬ t < 40 := by omega
    have f5 : t < 48 := by omega
    have f6 : t < 56 := by omega
    have f7 : t < 64 := by omega
    simp (disch := omega) [h64, hm, hd, f0, f1, f2, f3, f4, f5, f6, f7, BitVec.getLsbD_of_ge] <;> omega
  by_cases c6 : 48 ≤ t ∧ t < 56
  · have hm : t % 8 = t - 48 := by omega
    have hd : t / 8 = 6 := by omega
    have f0 : ¬ t < 8 := by omega
    have f1 : ¬ t < 16 := by omega
    have f2 : ¬ t < 24 := by omega
    have f3 : ¬ t < 32 := by omega
    have f4 : ¬ t < 40 := by omega
    have f5 : ¬ t < 48 := by omega
    have f6 : t < 56 := by omega
    have f7 : t < 64 := by omega
    simp (disch := omega) [h64, hm, hd, f0, f1, f2, f3, f4, f5, f6, f7, BitVec.getLsbD_of_ge] <;> omega
  by_cases c7 : 56 ≤ t ∧ t < 64
  · have hm : t % 8 = t - 56 := by omega
    have hd : t / 8 = 7 := by omega
    have f0 : ¬ t < 8 := by omega
    have f1 : ¬ t < 16 := by omega
    have f2 : ¬ t < 24 := by omega
    have f3 : ¬ t < 32 := by omega
    have f4 : ¬ t < 40 := by omega
    have f5 : ¬ t < 48 := by omega
    have f6 : ¬ t < 56 := by omega
    have f7 : t < 64 := by omega
    simp (disch := omega) [h64, hm, hd, f0, f1, f2, f3, f4, f5, f6, f7, BitVec.getLsbD_of_ge] <;> omega
  omega

theorem rd64_eq (b : ByteArray) (i : Nat) :
    rd64 b i = rd64e (byteZ b i) (byteZ b (i+1)) (byteZ b (i+2)) (byteZ b (i+3))
      (byteZ b (i+4)) (byteZ b (i+5)) (byteZ b (i+6)) (byteZ b (i+7)) := by
  simp only [rd64, rd32, get!_eq_byteZ, rd64e]
  simp only [show i + 4 + 1 = i + 5 by omega, show i + 4 + 2 = i + 6 by omega, show i + 4 + 3 = i + 7 by omega]
  generalize byteZ b i = x0, byteZ b (i+1) = x1, byteZ b (i+2) = x2, byteZ b (i+3) = x3
  generalize byteZ b (i+4) = x4, byteZ b (i+5) = x5, byteZ b (i+6) = x6, byteZ b (i+7) = x7
  bv_decide

theorem rd64z_eq (b : ByteArray) (i : Nat) :
    rd64z b i = rd64e (byteZ b (i+0)) (byteZ b (i+1)) (byteZ b (i+2)) (byteZ b (i+3))
      (byteZ b (i+4)) (byteZ b (i+5)) (byteZ b (i+6)) (byteZ b (i+7)) := by
  unfold rd64z
  split
  · rw [rd64_eq]; rfl
  · rfl

theorem rd64z_bit (b : ByteArray) (i t : Nat) :
    (rd64z b i).toBitVec.getLsbD t = (bitOf b (8 * i + t) && decide (t < 64)) := by
  rw [rd64z_eq, rd64e_bit (fun j => byteZ b (i + j))]
  unfold bitOf
  have e1 : (8 * i + t) / 8 = i + t / 8 := by omega
  have e2 : (8 * i + t) % 8 = t % 8 := by omega
  rw [e1, e2]

theorem readBits_bit (b : ByteArray) (pos width : Nat) (hw : width ≤ 32) (j : Nat) :
    (readBits b pos width).toBitVec.getLsbD j = (decide (j < width) && bitOf b (pos + j)) := by
  unfold readBits
  have hm : ((1 : UInt64) <<< width.toUInt64) - 1 = wmask width.toUInt64 := rfl
  have hw64 : width.toUInt64 ≤ 32 := by
    rw [UInt64.le_iff_toNat_le]; simp; omega
  have hwn : width.toUInt64.toNat = width := by simp; omega
  rw [hm]
  simp only [UInt64.toBitVec_and, BitVec.getLsbD_and, wmask_bit _ hw64, hwn,
    UInt64.toBitVec_shiftRight, BitVec.getLsbD_ushiftRight]
  simp [Nat.mod_eq_of_lt (show pos % 8 < 64 by omega)]
  rw [rd64z_bit]
  have e : 8 * (pos / 8) + (pos % 8 + j) = pos + j := by omega
  rw [e]
  by_cases hj : j < width
  · have : pos % 8 + j < 64 := by omega
    simp [hj, this]
  · simp [hj]

/-! C5 -/

/-- `w'` continues `w`: every bit `w` wrote is still there. -/
def Extends (w w' : W) : Prop := wlen w ≤ wlen w' ∧ ∀ k, k < wlen w → stream w' k = stream w k

theorem Extends.refl (w : W) : Extends w w := ⟨Nat.le_refl _, fun _ _ => rfl⟩

theorem Extends.trans {a b c : W} (h1 : Extends a b) (h2 : Extends b c) : Extends a c :=
  ⟨Nat.le_trans h1.1 h2.1, fun k hk => by rw [h2.2 k (by have := h1.1; omega), h1.2 k hk]⟩

theorem wr_extends (buf : ByteArray) (acc n v width : UInt64) (hv : WValid (buf, acc, n)) (hw : width ≤ 32) :
    Extends (buf, acc, n) (wr (buf, acc, n) v width) := by
  obtain ⟨_, hl, hs⟩ := wr_spec buf acc n v width hv hw
  exact ⟨by omega, fun k hk => by rw [hs k]; simp [hk]⟩

/-- **C5.** A field of `width ≤ 32` bits written with `wr` at stream position `p = wlen w` is read
    back by `readBits` at `p` from the final bytes, however much is written after it. -/
theorem readBits_wr (buf : ByteArray) (acc n v : UInt64) (width : Nat) (hw : width ≤ 32)
    (hv : WValid (buf, acc, n)) (w' : W) (hv' : WValid w')
    (hext : Extends (wr (buf, acc, n) v width.toUInt64) w') :
    readBits (wfinish w') (wlen (buf, acc, n)) width = v &&& wmask width.toUInt64 := by
  have hw64 : width.toUInt64 ≤ 32 := by rw [UInt64.le_iff_toNat_le]; simp; omega
  have hwn : width.toUInt64.toNat = width := by simp; omega
  obtain ⟨_, hl, hs⟩ := wr_spec buf acc n v width.toUInt64 hv hw64
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [readBits_bit _ _ _ hw, bitOf_wfinish _ hv']
  simp only [UInt64.toBitVec_and, BitVec.getLsbD_and, wmask_bit _ hw64, hwn]
  by_cases hiw : i < width
  · have k1 : wlen (buf, acc, n) + i < wlen (wr (buf, acc, n) v width.toUInt64) := by omega
    rw [hext.2 _ k1, hs, hwn]
    have a1 : ¬ wlen (buf, acc, n) + i < wlen (buf, acc, n) := by omega
    have a2 : wlen (buf, acc, n) + i < wlen (buf, acc, n) + width := by omega
    have a3 : wlen (buf, acc, n) + i - wlen (buf, acc, n) = i := by omega
    simp only [a1, a2, a3, ite_false, ite_true, hiw, decide_true, Bool.and_true, Bool.true_and]
  · simp [hiw]

end Ledger.Proofs
