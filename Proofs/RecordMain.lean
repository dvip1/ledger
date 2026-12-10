import Std.Tactic.BVDecide
import Proofs.Record
/-! # C6: whole records (regular and reset) -/
set_option linter.unusedSimpArgs false

namespace Ledger.Proofs
open Ledger Ledger.Codec Ledger.Render

section
attribute [local irreducible] nCols

theorem encodeRecord_regular (st : ByteArray) (base : Nat) (pt : ByteArray) (po : Nat) (prevTs : Int64)
    (h0 : (st.get! base == 0) = false) :
    encodeRecord st base pt po prevTs =
      let ts := (rd64 pt po).toInt64
      let w1 : W := wr (.emptyWithCapacity 80, 0, 0) 0 1
      let km := classifyCols st pt po base 0 (.emptyWithCapacity (4 * nCols)) 0 nCols
      let w3 := encMask (encTs w1 ts prevTs) km.2
      let r := encCols pt km.1 po base km.2 0 st w3.1 w3.2.1 w3.2.2 nCols
      (wfinish r.1, r.2) := by
  simp only [encodeRecord, h0, Bool.false_eq_true, ite_false]
  rfl

theorem decodeRecord_eq (b : ByteArray) (pos : Nat) (st : ByteArray) (base : Nat) (prevTs : Int64) (out : ByteArray) :
    decodeRecord b pos st base prevTs out =
      if pos + 8 > 8 * b.size then none else
      if readBits b pos 1 == 1 then
        let ts := (rd64bits b (pos + 1)).toInt64
        let r := decResetCols b base 0 (pos + 65) (resetState st base) (push64 out ts.toUInt64) nCols
        if r.1 > 8 * b.size then none else some ((r.1 + 7) / 8 * 8, r.2.1, r.2.2, ts)
      else if st.get! base == 0 then none
      else
        let t := decTs b (pos + 1) prevTs
        let m := decMask b t.2
        let r := decCols b base m.1 0 m.2 st (push64 out t.1.toUInt64) nCols
        if r.1 > 8 * b.size then none else some ((r.1 + 7) / 8 * 8, r.2.1, r.2.2, t.1) := by
  unfold decodeRecord decTs decMask
  rfl

theorem encodeRecord_reset (st : ByteArray) (base : Nat) (pt : ByteArray) (po : Nat) (prevTs : Int64)
    (h0 : (st.get! base == 0) = true) :
    encodeRecord st base pt po prevTs =
      let ts := (rd64 pt po).toInt64
      let w1 : W := wr64 (wr (.emptyWithCapacity 80, 0, 0) 1 1) ts.toUInt64
      let r := encResetCols pt po base 0 (resetState st base) w1.1 w1.2.1 w1.2.2 nCols
      (wfinish r.1, r.2) := by
  simp only [encodeRecord, h0, ite_true]
  rfl

theorem w0_valid : WValid ((ByteArray.emptyWithCapacity 80, 0, 0) : W) := ⟨by decide, by intro j _; simp⟩
theorem w0_len : wlen ((ByteArray.emptyWithCapacity 80, 0, 0) : W) = 0 := by
  simp [wlen, ByteArray.emptyWithCapacity_eq_empty]

theorem wlen_le_size (w : W) : wlen w ≤ 8 * (wfinish w).size := by
  rw [size_wfinish]; unfold wlen; omega

theorem round_size (w : W) (p : Nat) : (8 * p + wlen w + 7) / 8 * 8 = 8 * (p + (wfinish w).size) := by
  rw [size_wfinish]; unfold wlen; omega

/-- **C6, regular records.** -/
theorem record_rt_regular (st : ByteArray) (base : Nat) (pt : ByteArray) (po : Nat) (prevTs : Int64)
    (b : ByteArray) (p : Nat) (out : ByteArray) (h0 : (st.get! base == 0) = false)
    (hemb : ∀ k, k < 8 * (encodeRecord st base pt po prevTs).1.size →
      bitOf b (8 * p + k) = bitOf (encodeRecord st base pt po prevTs).1 k)
    (hsz : p + (encodeRecord st base pt po prevTs).1.size ≤ b.size) :
    decodeRecord b (8 * p) st base prevTs out =
      some (8 * (p + (encodeRecord st base pt po prevTs).1.size), (encodeRecord st base pt po prevTs).2,
        encOutRecord st base pt po out, (rd64 pt po).toInt64) := by
  rw [encodeRecord_regular _ _ _ _ _ h0] at hemb hsz ⊢
  rw [decodeRecord_eq]
  unfold encOutRecord
  simp only [h0, Bool.false_eq_true, ite_false]
  dsimp only at hemb hsz ⊢
  generalize (rd64 pt po).toInt64 = ts at *
  generalize classifyCols st pt po base 0 (ByteArray.emptyWithCapacity (4 * nCols)) 0 nCols = km at *
  obtain ⟨ks, mask⟩ := km
  dsimp only at hemb hsz ⊢
  have ok1 := wr_ok _ 0 1 w0_valid (by decide)
  have hl1 : wlen (wr (ByteArray.emptyWithCapacity 80, 0, 0) 0 1) = 1 := by
    rw [wlen_wr _ _ _ w0_valid (by decide), w0_len]; rfl
  generalize wr (ByteArray.emptyWithCapacity 80, 0, 0) 0 1 = w1 at *
  have ok2 := encTs_ok w1 ts prevTs ok1.1
  generalize hw2 : encTs w1 ts prevTs = w2 at *
  have ok3 := encMask_ok w2 mask ok2.1
  generalize hw3 : encMask w2 mask = w3 at *
  obtain ⟨buf, acc, n⟩ := w3
  have okr := encCols_valid pt ks po base mask nCols 0 st buf acc n ok3.1
  generalize hr : encCols pt ks po base mask 0 st buf acc n nCols = r at *
  have hH : Holds b (8 * p) r.1 := holds_embed b (wfinish r.1) p r.1 okr.1 rfl hemb
  have E3 : Extends (buf, acc, n) r.1 := okr.2
  have E2 : Extends w2 r.1 := Extends.trans ok3.2 E3
  have E1 : Extends w1 r.1 := Extends.trans ok2.2 E2
  have hle := wlen_le_size r.1
  have hge : 1 ≤ wlen r.1 := by have := E1.1; omega
  rw [if_neg (by omega)]
  have hb0 : readBits b (8 * p) 1 = 0 := by
    have := readBits_field b (8 * p) _ r.1 0 1 (by omega) w0_valid hH E1
    rw [w0_len, Nat.add_zero] at this; rw [this]; decide
  rw [hb0]
  simp only [show ((0 : UInt64) == 1) = false from rfl, Bool.false_eq_true, ite_false, h0]
  have hts := ts_rt b (8 * p) w1 r.1 ts prevTs ok1.1 hH (by rw [hw2]; exact E2)
  rw [hw2, hl1] at hts
  simp only [hts]
  have hm := mask_rt b (8 * p) w2 r.1 mask ok2.1 hH (by rw [hw3]; exact E3)
  rw [hw3] at hm
  simp only [hm]
  have hc := cols_rt b (8 * p) r.1 pt ks po base mask hH nCols 0 st buf acc n (push64 out ts.toUInt64) ok3.1
    (by rw [hr]; exact Extends.refl _)
  rw [hr] at hc
  simp only [hc]
  rw [if_neg (by omega), round_size]

/-- **C6, reset records.** -/
theorem record_rt_reset (st : ByteArray) (base : Nat) (pt : ByteArray) (po : Nat) (prevTs : Int64)
    (b : ByteArray) (p : Nat) (out : ByteArray) (h0 : (st.get! base == 0) = true)
    (hemb : ∀ k, k < 8 * (encodeRecord st base pt po prevTs).1.size →
      bitOf b (8 * p + k) = bitOf (encodeRecord st base pt po prevTs).1 k)
    (hsz : p + (encodeRecord st base pt po prevTs).1.size ≤ b.size) :
    decodeRecord b (8 * p) st base prevTs out =
      some (8 * (p + (encodeRecord st base pt po prevTs).1.size), (encodeRecord st base pt po prevTs).2,
        encOutRecord st base pt po out, (rd64 pt po).toInt64) := by
  rw [encodeRecord_reset _ _ _ _ _ h0] at hemb hsz ⊢
  rw [decodeRecord_eq]
  unfold encOutRecord
  simp only [h0, ite_true]
  dsimp only at hemb hsz ⊢
  generalize (rd64 pt po).toInt64 = ts at *
  have ok1 := wr_ok _ 1 1 w0_valid (by decide)
  have hl1 : wlen (wr (ByteArray.emptyWithCapacity 80, 0, 0) 1 1) = 1 := by
    rw [wlen_wr _ _ _ w0_valid (by decide), w0_len]; rfl
  have E01 : Extends ((ByteArray.emptyWithCapacity 80, 0, 0) : W) (wr (ByteArray.emptyWithCapacity 80, 0, 0) 1 1) := ok1.2
  generalize hw1 : wr (ByteArray.emptyWithCapacity 80, 0, 0) 1 1 = w1 at *
  have ok2 := wr64_ok w1 ts.toUInt64 ok1.1
  generalize hw2 : wr64 w1 ts.toUInt64 = w2 at *
  obtain ⟨buf, acc, n⟩ := w2
  have okr := encResetCols_valid pt po base nCols 0 (resetState st base) buf acc n ok2.1
  generalize hr : encResetCols pt po base 0 (resetState st base) buf acc n nCols = r at *
  have hH : Holds b (8 * p) r.1 := holds_embed b (wfinish r.1) p r.1 okr.1 rfl hemb
  have E2 : Extends (buf, acc, n) r.1 := okr.2
  have E1 : Extends w1 r.1 := Extends.trans ok2.2.1 E2
  have hle := wlen_le_size r.1
  have hge : 1 ≤ wlen r.1 := by have := E1.1; omega
  rw [if_neg (by omega)]
  have hb1 : readBits b (8 * p) 1 = 1 := by
    have := readBits_field b (8 * p) _ r.1 1 1 (by omega) w0_valid hH (by rw [hw1]; exact E1)
    rw [w0_len, Nat.add_zero] at this; rw [this]; decide
  rw [hb1]
  simp only [show ((1 : UInt64) == 1) = true from rfl, ite_true]
  have hts := wr64_rt b (8 * p) w1 r.1 ts.toUInt64 ok1.1 hH (by rw [hw2]; exact E2)
  rw [hl1] at hts
  rw [hts]
  have hl2 : 8 * p + 65 = 8 * p + wlen (buf, acc, n) := by
    have := ok2.2.2; rw [hw2] at this; omega
  have hc := reset_rt b (8 * p) r.1 pt po base hH nCols 0 (resetState st base) buf acc n
    (push64 out ts.toUInt64) ok2.1 (by rw [hr]; exact Extends.refl _)
  rw [hr, ← hl2] at hc
  simp only [UInt64.toInt64_toUInt64] at *
  have : ts.toUInt64.toInt64 = ts := by simp
  rw [this, hc]
  dsimp only
  rw [if_neg (by omega), round_size]

/-- **C6.** A record placed at byte offset `p` of any byte array decodes, against the same codec
    state the encoder saw, to: the position right after it, the encoder's new state, the
    encoder-side description of the reading (`encOutRecord`), and the reading's timestamp. -/
theorem record_rt (st : ByteArray) (base : Nat) (pt : ByteArray) (po : Nat) (prevTs : Int64)
    (b : ByteArray) (p : Nat) (out : ByteArray)
    (hemb : ∀ k, k < 8 * (encodeRecord st base pt po prevTs).1.size →
      bitOf b (8 * p + k) = bitOf (encodeRecord st base pt po prevTs).1 k)
    (hsz : p + (encodeRecord st base pt po prevTs).1.size ≤ b.size) :
    decodeRecord b (8 * p) st base prevTs out =
      some (8 * (p + (encodeRecord st base pt po prevTs).1.size), (encodeRecord st base pt po prevTs).2,
        encOutRecord st base pt po out, (rd64 pt po).toInt64) := by
  cases h0 : (st.get! base == 0)
  · exact record_rt_regular st base pt po prevTs b p out h0 hemb hsz
  · exact record_rt_reset st base pt po prevTs b p out h0 hemb hsz

end

end Ledger.Proofs
