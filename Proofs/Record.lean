import Std.Tactic.BVDecide
import Proofs.Bits
import Proofs.Codec
/-! # C6: one record decodes to the reading it encodes

Built on C5 (`Proofs/Bits.lean`). The decoder never sees the writer; it sees bytes `b` in which the
record's bit stream sits at bit offset `P` (`Holds b P w`). Each lemma below says: if the final
writer extends the writer just after an operation, the matching read at the operation's start
position returns what was written and moves to the operation's end position. -/
set_option linter.unusedSimpArgs false

namespace Ledger.Proofs
open Ledger Ledger.Codec Ledger.Render

/-- Bytes `b` carry the stream of `w` at bit offset `P`. -/
def Holds (b : ByteArray) (P : Nat) (w : W) : Prop := ∀ k, k < wlen w → bitOf b (P + k) = stream w k

theorem holds_wfinish (w : W) (hv : WValid w) : Holds (wfinish w) 0 w := by
  intro k _; rw [Nat.zero_add, bitOf_wfinish _ hv]

theorem wr_spec' (w : W) (v width : UInt64) (hv : WValid w) (hw : width ≤ 32) :
    WValid (wr w v width) ∧ wlen (wr w v width) = wlen w + width.toNat ∧
    ∀ k, stream (wr w v width) k =
      if k < wlen w then stream w k
      else if k < wlen w + width.toNat then v.toBitVec.getLsbD (k - wlen w) else false := by
  obtain ⟨buf, acc, n⟩ := w
  exact wr_spec buf acc n v width hv hw

theorem wr_valid (w : W) (v width : UInt64) (hv : WValid w) (hw : width ≤ 32) : WValid (wr w v width) :=
  (wr_spec' w v width hv hw).1

theorem wlen_wr (w : W) (v width : UInt64) (hv : WValid w) (hw : width ≤ 32) :
    wlen (wr w v width) = wlen w + width.toNat := (wr_spec' w v width hv hw).2.1

theorem wr_extends' (w : W) (v width : UInt64) (hv : WValid w) (hw : width ≤ 32) : Extends w (wr w v width) := by
  obtain ⟨_, hl, hs⟩ := wr_spec' w v width hv hw
  exact ⟨by omega, fun k hk => by rw [hs k]; simp [hk]⟩

/-- Bit `j` of the bytes at the position of a field written by `wr`. -/
theorem field_bit (b : ByteArray) (P : Nat) (w wF : W) (v width : UInt64) (hv : WValid w) (hw : width ≤ 32)
    (hH : Holds b P wF) (hE : Extends (wr w v width) wF) (j : Nat) (hj : j < width.toNat) :
    bitOf b (P + wlen w + j) = v.toBitVec.getLsbD j := by
  obtain ⟨_, hl, hs⟩ := wr_spec' w v width hv hw
  have k1 : wlen w + j < wlen (wr w v width) := by omega
  rw [Nat.add_assoc, hH _ (by have := hE.1; omega), hE.2 _ k1, hs]
  have a1 : ¬ wlen w + j < wlen w := by omega
  have a2 : wlen w + j < wlen w + width.toNat := by omega
  simp [a1, a2]

/-- C5 in embedded form: the field reads back. -/
theorem readBits_field (b : ByteArray) (P : Nat) (w wF : W) (v : UInt64) (width : Nat) (hw : width ≤ 32)
    (hv : WValid w) (hH : Holds b P wF) (hE : Extends (wr w v width.toUInt64) wF) :
    readBits b (P + wlen w) width = v &&& wmask width.toUInt64 := by
  have hw64 : width.toUInt64 ≤ 32 := by rw [UInt64.le_iff_toNat_le]; simp; omega
  have hwn : width.toUInt64.toNat = width := by simp; omega
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [readBits_bit _ _ _ hw]
  simp only [UInt64.toBitVec_and, BitVec.getLsbD_and, wmask_bit _ hw64, hwn]
  by_cases hiw : i < width
  · rw [field_bit b P w wF v width.toUInt64 hv hw64 hH hE i (by omega)]
    simp [hiw]
  · simp [hiw]

/-! Rice codes -/

def trail (x : UInt64) : Nat :=
  let inv := (~~~x) &&& (0x1fffff : UInt64)
  if inv == 0 then 21 else (inv &&& (0 - inv)).log2.toNat

theorem isolate (x q : UInt64) (hq : q < 20) (h : x &&& wmask (q + 1) = wmask q) :
    ((~~~x) &&& (0x1fffff : UInt64)) &&& ((0 : UInt64) - ((~~~x) &&& (0x1fffff : UInt64))) = 1 <<< q := by
  unfold wmask at h; bv_decide

theorem log2_pow (q : UInt64) (hq : q < 20) : ((1 : UInt64) <<< q).log2.toNat = q.toNat := by
  have : q.toNat < 20 := by simpa [UInt64.lt_iff_toNat_lt] using hq
  obtain ⟨n, hn⟩ : ∃ n : Fin 20, q = n.val.toUInt64 := ⟨⟨q.toNat, this⟩, by simp⟩
  subst hn
  revert n; decide

theorem riceRead_eq (b : ByteArray) (pos k : Nat) :
    riceRead b pos k =
      if trail (readBits b pos 21) ≥ 20 then ((readBits b (pos + 20) 32).toUInt32, pos + 52)
      else (((trail (readBits b pos 21)).toUInt64 <<< k.toUInt64 |||
              readBits b (pos + trail (readBits b pos 21) + 1) k).toUInt32,
            pos + trail (readBits b pos 21) + 1 + k) := rfl

theorem trail_normal (x q : UInt64) (hq : q < 20) (h : x &&& wmask (q + 1) = wmask q) :
    trail x = q.toNat := by
  unfold trail
  have hi := isolate x q hq h
  have hne : ((~~~x) &&& (0x1fffff : UInt64)) ≠ 0 := by
    intro h0; rw [h0] at hi; revert hi hq; bv_decide
  simp only [hne, beq_iff_eq, ite_false, hi, log2_pow q hq]

theorem trail_escape (x : UInt64) (h : x &&& 0xfffff = 0xfffff) : 20 ≤ trail x := by
  unfold trail
  have : ((~~~x) &&& (0x1fffff : UInt64)) = 0 ∨
      ((~~~x) &&& (0x1fffff : UInt64)) &&& ((0 : UInt64) - ((~~~x) &&& (0x1fffff : UInt64))) = (1 : UInt64) <<< 20 := by
    revert h; bv_decide
  rcases this with h0 | h1
  · simp [h0]
  · have hne : ((~~~x) &&& (0x1fffff : UInt64)) ≠ 0 := by
      intro h0; rw [h0] at h1; revert h1; decide
    simp only [hne, beq_iff_eq, ite_false, h1]
    decide

theorem low_bits_eq (x m : UInt64) (q : Nat) (hq : q < 64)
    (h : ∀ j, j < q → x.toBitVec.getLsbD j = m.toBitVec.getLsbD j)
    (hm : ∀ j, q ≤ j → m.toBitVec.getLsbD j = false) (wq : UInt64) (hwq : wq ≤ 32) (hwqn : wq.toNat = q) :
    x &&& wmask wq = m := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [UInt64.toBitVec_and, BitVec.getLsbD_and, wmask_bit _ hwq, hwqn]
  by_cases hiq : i < q
  · simp [hiq, h i hiq]
  · simp [hiq, hm i (by omega)]

theorem rice_combine (z : UInt32) (k : UInt64) (hk : k ≤ 32) :
    (((z.toUInt64 >>> k) <<< k) ||| (z.toUInt64 &&& wmask k)).toUInt32 = z := by
  unfold wmask; bv_decide

theorem kq_le (z : UInt32) (k : UInt64) (hq : z.toUInt64 >>> k < 20) : z.toUInt64 >>> k + 1 ≤ 32 := by
  revert hq; bv_decide

/-- Rice code round trip. -/
theorem rice_rt (b : ByteArray) (P : Nat) (w wF : W) (z : UInt32) (k : UInt64) (hk : k ≤ 32)
    (hv : WValid w) (hH : Holds b P wF) (hE : Extends (riceWrite w z k) wF) :
    riceRead b (P + wlen w) k.toNat = (z, P + wlen (riceWrite w z k)) := by
  have hkn : k.toNat.toUInt64 = k := by simp
  have hk' : k.toNat ≤ 32 := by simpa [UInt64.le_iff_toNat_le] using hk
  rw [riceRead_eq]
  unfold riceWrite at hE ⊢
  by_cases hq : z.toUInt64 >>> k < 20
  · simp only [hq, ite_true] at hE ⊢
    generalize hQ : z.toUInt64 >>> k = q at hq hE ⊢
    have hq1 : q + 1 ≤ 32 := by rw [← hQ]; exact kq_le z k (by rw [hQ]; exact hq)
    have hqn : q.toNat < 20 := by simpa [UInt64.lt_iff_toNat_lt] using hq
    have hq1n : (q + 1).toNat = q.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
    have hq32 : q ≤ 32 := by rw [UInt64.le_iff_toNat_le]; simp; omega
    have hv1 := wr_valid w ((1 <<< q) - 1) (q + 1) hv hq1
    have hl1 := wlen_wr w ((1 <<< q) - 1) (q + 1) hv hq1
    have hE1 : Extends (wr w ((1 <<< q) - 1) (q + 1)) wF :=
      Extends.trans (wr_extends' _ _ _ hv1 hk) hE
    -- the unary part
    have hx : readBits b (P + wlen w) 21 &&& wmask (q + 1) = wmask q := by
      apply low_bits_eq _ _ (q.toNat + 1) (by omega)
      · intro j hj
        rw [readBits_bit _ _ _ (by omega), field_bit b P w wF _ _ hv hq1 hH hE1 j (by omega)]
        simp [show j < 21 by omega]
        rfl
      · intro j hj; rw [wmask_bit _ hq32]; simp; omega
      · exact hq1
      · exact hq1n
    rw [trail_normal _ q hq hx]
    have : ¬ q.toNat ≥ 20 := by omega
    simp only [this, ite_false]
    have hpos : P + wlen w + q.toNat + 1 = P + wlen (wr w ((1 <<< q) - 1) (q + 1)) := by omega
    rw [hpos, readBits_field b P _ wF z.toUInt64 k.toNat hk' hv1 hH (by rw [hkn]; exact hE), hkn]
    have hqq : q.toNat.toUInt64 = q := by simp
    have hc : ((q <<< k) ||| (z.toUInt64 &&& wmask k)).toUInt32 = z := by
      rw [← hQ]; exact rice_combine z k hk
    rw [hqq, hc]
    rw [wlen_wr _ _ _ hv1 hk]
    simp only [Prod.mk.injEq, true_and]
    omega
  · simp only [hq, ite_false] at hE ⊢
    have h20 : (20 : UInt64) ≤ 32 := by decide
    have h32 : (32 : UInt64) ≤ 32 := by decide
    have hv1 := wr_valid w 0xfffff 20 hv h20
    have hl1 := wlen_wr w 0xfffff 20 hv h20
    have hE1 : Extends (wr w 0xfffff 20) wF := Extends.trans (wr_extends' _ _ _ hv1 h32) hE
    have hx : readBits b (P + wlen w) 21 &&& wmask 20 = 0xfffff := by
      apply low_bits_eq _ _ 20 (by omega)
      · intro j hj
        rw [readBits_bit _ _ _ (by omega), field_bit b P w wF _ _ hv h20 hH hE1 j (by simp; omega)]
        simp [show j < 21 by omega]
      · intro j hj
        have : 1048575 < 2 ^ j := Nat.lt_of_lt_of_le (by decide : 1048575 < 2 ^ 20) (Nat.pow_le_pow_right (by decide) hj)
        simp [BitVec.getLsbD_ofNat, Nat.testBit_lt_two_pow this]
      · decide
      · rfl
    have ht := trail_escape (readBits b (P + wlen w) 21) (by have : wmask 20 = 0xfffff := by decide
                                                             rw [← this]; exact hx)
    simp only [ht, ge_iff_le, ite_true]
    have hpos : P + wlen w + 20 = P + wlen (wr w 0xfffff 20) := by simp at hl1; omega
    rw [hpos, readBits_field b P _ wF z.toUInt64 32 (by omega) hv1 hH (by simpa using hE)]
    rw [wlen_wr _ _ _ hv1 h32]
    have h32' : (z.toUInt64 &&& wmask 32).toUInt32 = z := by unfold wmask; bv_decide
    have : (z.toUInt64 &&& wmask (32 : Nat).toUInt64).toUInt32 = z := h32'
    rw [this]
    simp at hl1 ⊢; omega

/-! Exceptions -/

theorem findScale_go_lt (u : UInt32) : ∀ (fuel e e' : Nat) (k : Int32),
    e + fuel ≤ 10 → findScale.go u e fuel = some (e', k) → e' < 10 := by
  intro fuel
  induction fuel with
  | zero => intro e e' k _ h; simp [findScale.go] at h
  | succ n ih =>
    intro e e' k hb h
    unfold findScale.go at h
    dsimp only at h
    split at h
    · simp at h; omega
    · exact ih (e+1) e' k (by omega) h

theorem exception_cases (u : UInt32) : (exception u).1 ≤ 9 ∨ (exception u).1 = 15 := by
  unfold exception
  split
  · rename_i e k h
    left
    have : e < 10 := by
      unfold findScale at h; dsimp only at h
      split at h
      · simp at h; omega
      · exact findScale_go_lt u 10 0 e k (by omega) h
    simp only [UInt8.le_iff_toNat_le]; simp; omega
  · right; rfl

theorem bitlen_le (z : UInt32) : bitlen z ≤ 32 := by
  unfold bitlen
  split
  · decide
  · rename_i h
    have hz : z.toNat ≠ 0 := by
      intro h0; apply h; have : z = 0 := UInt32.toNat_inj.mp (by simpa using h0)
      simp [this]
    have : Nat.log2 z.toNat < 32 := (Nat.log2_lt hz).mpr z.toNat_lt
    have hlg : z.log2.toNat = Nat.log2 z.toNat := rfl
    have e : (z.log2 + 1).toNat = Nat.log2 z.toNat + 1 := by
      rw [UInt32.toNat_add, hlg]; simp; omega
    rw [UInt64.le_iff_toNat_le]; simp [e]; omega

theorem bitlen_mask (z : UInt32) : z.toUInt64 &&& wmask (bitlen z) = z.toUInt64 := by
  have hb := bitlen_le z
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [UInt64.toBitVec_and, BitVec.getLsbD_and, wmask_bit _ hb]
  by_cases hz : z = 0
  · subst hz; simp
  · have hzn : z.toNat ≠ 0 := by intro h0; apply hz; exact UInt32.toNat_inj.mp (by simpa using h0)
    have hl : (bitlen z).toNat = Nat.log2 z.toNat + 1 := by
      unfold bitlen; simp only [hz, beq_iff_eq, ite_false]
      have : Nat.log2 z.toNat < 32 := (Nat.log2_lt hzn).mpr z.toNat_lt
      have hlg : z.log2.toNat = Nat.log2 z.toNat := rfl
      have e : (z.log2 + 1).toNat = Nat.log2 z.toNat + 1 := by
        rw [UInt32.toNat_add, hlg]; simp; omega
      simp [e]; omega
    rw [hl]
    by_cases hil : i < Nat.log2 z.toNat + 1
    · simp [hil]
    · have : z.toNat < 2 ^ i := Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide) (by omega))
      simp [hil, BitVec.getLsbD, Nat.testBit_lt_two_pow this]

theorem e4_rt (e : UInt8) (h : e ≤ 15) : (e.toUInt64 &&& wmask (4 : Nat).toUInt64).toUInt8 = e := by
  show (e.toUInt64 &&& wmask 4).toUInt8 = e
  unfold wmask; revert h; bv_decide

theorem l6_rt (l : UInt64) (h : l ≤ 32) : l &&& wmask (6 : Nat).toUInt64 = l := by
  show l &&& wmask 6 = l
  unfold wmask; revert h; bv_decide

theorem raw32_rt (v : UInt32) : (v.toUInt64 &&& wmask (32 : Nat).toUInt64).toUInt32 = v := by
  show (v.toUInt64 &&& wmask 32).toUInt32 = v
  unfold wmask; bv_decide

/-- Exception round trip: `readExc` recovers (e, v), updates the state like the encoder, and moves to
    the end of the field. -/
theorem exc_rt (b : ByteArray) (P : Nat) (w wF : W) (st : ByteArray) (o : Nat) (u : UInt32) (out : ByteArray)
    (hv : WValid w) (hH : Holds b P wF) (hE : Extends (writeExc w st o u).1 wF) :
    readExc b (P + wlen w) st o out =
      (P + wlen (writeExc w st o u).1, (writeExc w st o u).2,
        push32 (out.push (exception u).1) (exception u).2) := by
  have hc := exception_cases u
  unfold writeExc at hE ⊢
  generalize exception u = ev at hc hE ⊢
  obtain ⟨e, v⟩ := ev
  simp only at hc hE ⊢
  have h4 : (4 : UInt64) ≤ 32 := by decide
  have h6 : (6 : UInt64) ≤ 32 := by decide
  have h32 : (32 : UInt64) ≤ 32 := by decide
  have hv1 := wr_valid w e.toUInt64 4 hv h4
  have hl1 := wlen_wr w e.toUInt64 4 hv h4
  unfold readExc
  by_cases he : e ≤ 9
  · simp only [he, ite_true] at hE ⊢
    have hb := bitlen_le (zigzag v)
    have hv2 := wr_valid _ (bitlen (zigzag v)) 6 hv1 h6
    have hl2 := wlen_wr _ (bitlen (zigzag v)) 6 hv1 h6
    have hl3 := wlen_wr _ (zigzag v).toUInt64 (bitlen (zigzag v)) hv2 hb
    have hE2 : Extends (wr (wr w e.toUInt64 4) (bitlen (zigzag v)) 6) wF :=
      Extends.trans (wr_extends' _ _ _ hv2 hb) hE
    have hE1 : Extends (wr w e.toUInt64 4) wF := Extends.trans (wr_extends' _ _ _ hv1 h6) hE2
    rw [readBits_field b P w wF e.toUInt64 4 (by omega) hv hH hE1, e4_rt e (by revert he; bv_decide)]
    simp only [he, ite_true]
    have p1 : P + wlen w + 4 = P + wlen (wr w e.toUInt64 4) := by simp at hl1; omega
    rw [p1, readBits_field b P _ wF _ 6 (by omega) hv1 hH hE2, l6_rt _ hb]
    have hl1' : wlen (wr w e.toUInt64 4) = wlen w + 4 := by rw [hl1]; rfl
    have hl2' : wlen (wr (wr w e.toUInt64 4) (bitlen (zigzag v)) 6) = wlen (wr w e.toUInt64 4) + 6 := by rw [hl2]; rfl
    have p3 : P + wlen w + 10 = P + wlen (wr (wr w e.toUInt64 4) (bitlen (zigzag v)) 6) := by omega
    rw [p3]
    have hbn : (bitlen (zigzag v)).toNat.toUInt64 = bitlen (zigzag v) := by simp
    rw [readBits_field b P _ wF (zigzag v).toUInt64 _ (by rw [UInt64.le_iff_toNat_le] at hb; simpa using hb)
      hv2 hH (by rw [hbn]; exact hE), hbn, bitlen_mask]
    have hz : (zigzag v).toUInt64.toUInt32 = zigzag v := by simp
    rw [hz, unzigzag_zigzag, hl3]
    simp only [Prod.mk.injEq, and_true]
    omega
  · have he15 : e = 15 := by
      rcases hc with h | h
      · exact absurd h he
      · exact h
    simp only [he, ite_false] at hE ⊢
    have hE1 : Extends (wr w e.toUInt64 4) wF := Extends.trans (wr_extends' _ _ _ hv1 h32) hE
    rw [readBits_field b P w wF e.toUInt64 4 (by omega) hv hH hE1, e4_rt e (by subst he15; decide)]
    simp only [he, ite_false]
    have p1 : P + wlen w + 4 = P + wlen (wr w e.toUInt64 4) := by simp at hl1; omega
    rw [p1, readBits_field b P _ wF v.toUInt64 32 (by omega) hv1 hH (by simpa using hE), raw32_rt]
    rw [wlen_wr _ _ _ hv1 h32]
    have hl1' : wlen (wr w e.toUInt64 4) = wlen w + 4 := by rw [hl1]; rfl
    simp only [Prod.mk.injEq, and_true]
    show P + wlen w + 36 = P + (wlen (wr w e.toUInt64 4) + 32)
    omega

/-! Column loops -/

theorem kparam_le (a : UInt32) : kparam a ≤ 32 := by
  unfold kparam
  dsimp only
  generalize a >>> 5 = x
  split
  · decide
  · rename_i h
    have hx : x.toNat ≠ 0 := by
      intro h0; apply h; have : x = 0 := UInt32.toNat_inj.mp (by simpa using h0)
      simp [this]
    have : Nat.log2 x.toNat < 32 := (Nat.log2_lt hx).mpr x.toNat_lt
    have hlg : x.log2.toNat = Nat.log2 x.toNat := rfl
    have e : (x.log2 + 1).toNat = Nat.log2 x.toNat + 1 := by
      rw [UInt32.toNat_add, hlg]; simp; omega
    rw [UInt64.le_iff_toNat_le]; simp [e]; omega

/-- What the decoder appends for columns `c..`, computed from the encoder's side. -/
def encOutCols (pt ks : ByteArray) (po base : Nat) (mask : UInt64) (c : Nat) (st out : ByteArray) :
    (fuel : Nat) → ByteArray
  | 0 => out
  | fuel+1 =>
    if c < nCols then
      let o := colOff base c
      if (mask >>> c.toUInt64) &&& 1 == 0 then
        let k := rd32 ks (4*c)
        let z := zigzag (k - rd32 st o)
        let a := rd32 st (o + 4)
        let st' := set32 (set32 st o k) (o + 4) (adapt a z)
        encOutCols pt ks po base mask (c+1) st' (push32 (out.push (st'.get! (o + 8))) k) fuel
      else
        let u := rd32 pt (po + 8 + 4*c)
        let st' := (writeExc ((.empty, 0, 0) : W) st o u).2
        encOutCols pt ks po base mask (c+1) st' (push32 (out.push (exception u).1) (exception u).2) fuel
    else out

theorem writeExc_st (w w' : W) (st : ByteArray) (o : Nat) (u : UInt32) :
    (writeExc w st o u).2 = (writeExc w' st o u).2 := rfl

theorem wr_ok (w : W) (v width : UInt64) (hv : WValid w) (hw : width ≤ 32) :
    WValid (wr w v width) ∧ Extends w (wr w v width) := ⟨wr_valid w v width hv hw, wr_extends' w v width hv hw⟩

theorem ok_trans {w w1 w2 : W} (h1 : WValid w1 ∧ Extends w w1) (h2 : WValid w2 ∧ Extends w1 w2) :
    WValid w2 ∧ Extends w w2 := ⟨h2.1, Extends.trans h1.2 h2.2⟩

theorem riceWrite_ok (w : W) (z : UInt32) (k : UInt64) (hv : WValid w) (hk : k ≤ 32) :
    WValid (riceWrite w z k) ∧ Extends w (riceWrite w z k) := by
  unfold riceWrite
  dsimp only
  split
  · rename_i hq
    have hq1 := kq_le z k hq
    have h1 := wr_ok w ((1 <<< (z.toUInt64 >>> k)) - 1) _ hv hq1
    exact ok_trans h1 (wr_ok _ _ _ h1.1 hk)
  · have h1 := wr_ok w 0xfffff 20 hv (by decide)
    exact ok_trans h1 (wr_ok _ _ _ h1.1 (by decide))

theorem writeExc_ok (w : W) (st : ByteArray) (o : Nat) (u : UInt32) (hv : WValid w) :
    WValid (writeExc w st o u).1 ∧ Extends w (writeExc w st o u).1 := by
  unfold writeExc
  generalize exception u = ev
  obtain ⟨e, v⟩ := ev
  dsimp only
  have h1 := wr_ok w e.toUInt64 4 hv (by decide)
  split
  · have h2 := wr_ok _ (bitlen (zigzag v)) 6 h1.1 (by decide)
    exact ok_trans (ok_trans h1 h2) (wr_ok _ _ _ h2.1 (bitlen_le _))
  · exact ok_trans h1 (wr_ok _ _ _ h1.1 (by decide))

theorem encCols_valid (pt ks : ByteArray) (po base : Nat) (mask : UInt64) : ∀ (fuel c : Nat) (st buf : ByteArray) (acc n : UInt64),
    WValid (buf, acc, n) → WValid (encCols pt ks po base mask c st buf acc n fuel).1 ∧
      Extends (buf, acc, n) (encCols pt ks po base mask c st buf acc n fuel).1 := by
  intro fuel
  induction fuel with
  | zero => intro c st buf acc n hv; exact ⟨hv, Extends.refl _⟩
  | succ f ih =>
    intro c st buf acc n hv
    unfold encCols
    split
    · dsimp only
      split
      · have hr := riceWrite_ok (buf, acc, n) (zigzag (rd32 ks (4 * c) - rd32 st (colOff base c)))
          (kparam (rd32 st (colOff base c + 4))) hv (kparam_le _)
        exact ok_trans hr (ih _ _ _ _ _ hr.1)
      · have hr := writeExc_ok (buf, acc, n) st (colOff base c) (rd32 pt (po + 8 + 4 * c)) hv
        exact ok_trans hr (ih _ _ _ _ _ hr.1)
    · exact ⟨hv, Extends.refl _⟩

theorem cols_rt (b : ByteArray) (P : Nat) (wF : W) (pt ks : ByteArray) (po base : Nat) (mask : UInt64)
    (hH : Holds b P wF) : ∀ (fuel c : Nat) (st buf : ByteArray) (acc n : UInt64) (out : ByteArray),
    WValid (buf, acc, n) → Extends (encCols pt ks po base mask c st buf acc n fuel).1 wF →
    decCols b base mask c (P + wlen (buf, acc, n)) st out fuel =
      (P + wlen (encCols pt ks po base mask c st buf acc n fuel).1,
        (encCols pt ks po base mask c st buf acc n fuel).2,
        encOutCols pt ks po base mask c st out fuel) := by
  intro fuel
  induction fuel with
  | zero => intro c st buf acc n out _ _; rfl
  | succ f ih =>
    intro c st buf acc n out hv hE
    unfold encCols at hE ⊢
    unfold decCols encOutCols
    by_cases hc : c < nCols
    · simp only [hc, ite_true] at hE ⊢
      by_cases hm : (mask >>> c.toUInt64 &&& 1 == 0) = true
      · simp only [hm, ite_true] at hE ⊢
        generalize hZ : zigzag (rd32 ks (4 * c) - rd32 st (colOff base c)) = z at hE ⊢
        generalize hR : riceWrite (buf, acc, n) z (kparam (rd32 st (colOff base c + 4))) = r at hE ⊢
        have hr := riceWrite_ok (buf, acc, n) z (kparam (rd32 st (colOff base c + 4))) hv (kparam_le _)
        rw [hR] at hr
        have hEr : Extends r wF := Extends.trans (encCols_valid _ _ _ _ _ _ _ _ _ _ _ hr.1).2 hE
        have hrt := rice_rt b P (buf, acc, n) wF z _ (kparam_le (rd32 st (colOff base c + 4))) hv hH (by rw [hR]; exact hEr)
        rw [hR] at hrt
        simp only [hrt]
        have hk : rd32 st (colOff base c) + unzigzag z = rd32 ks (4 * c) := by
          rw [← hZ, unzigzag_zigzag, add_sub_wrap]
        rw [hk]
        exact ih _ _ _ _ _ _ hr.1 hE
      · simp only [hm, ite_false] at hE ⊢
        generalize hX : writeExc (buf, acc, n) st (colOff base c) (rd32 pt (po + 8 + 4 * c)) = x at hE ⊢
        have hx := writeExc_ok (buf, acc, n) st (colOff base c) (rd32 pt (po + 8 + 4 * c)) hv
        rw [hX] at hx
        have hEx : Extends x.1 wF := Extends.trans (encCols_valid _ _ _ _ _ _ _ _ _ _ _ hx.1).2 hE
        have hrt := exc_rt b P (buf, acc, n) wF st (colOff base c) (rd32 pt (po + 8 + 4 * c)) out hv hH
          (by rw [hX]; exact hEx)
        rw [hX] at hrt
        simp only [hrt]
        have hst : x.2 = (writeExc ((.empty, 0, 0) : W) st (colOff base c) (rd32 pt (po + 8 + 4 * c))).2 := by
          rw [← hX]; rfl
        rw [← hst]
        exact ih _ _ _ _ _ _ hx.1 hE
    · simp only [hc, ite_false]

/-- What the decoder appends for a reset record's columns `c..`. -/
def encOutReset (pt : ByteArray) (po base : Nat) (c : Nat) (st out : ByteArray) : (fuel : Nat) → ByteArray
  | 0 => out
  | fuel+1 =>
    if c < nCols then
      let u := rd32 pt (po + 8 + 4*c)
      encOutReset pt po base (c+1) (writeExc ((.empty, 0, 0) : W) st (colOff base c) u).2
        (push32 (out.push (exception u).1) (exception u).2) fuel
    else out

theorem encResetCols_valid (pt : ByteArray) (po base : Nat) : ∀ (fuel c : Nat) (st buf : ByteArray) (acc n : UInt64),
    WValid (buf, acc, n) → WValid (encResetCols pt po base c st buf acc n fuel).1 ∧
      Extends (buf, acc, n) (encResetCols pt po base c st buf acc n fuel).1 := by
  intro fuel
  induction fuel with
  | zero => intro c st buf acc n hv; exact ⟨hv, Extends.refl _⟩
  | succ f ih =>
    intro c st buf acc n hv
    unfold encResetCols
    split
    · have hr := writeExc_ok (buf, acc, n) st (colOff base c) (rd32 pt (po + 8 + 4 * c)) hv
      exact ok_trans hr (ih _ _ _ _ _ hr.1)
    · exact ⟨hv, Extends.refl _⟩

theorem reset_rt (b : ByteArray) (P : Nat) (wF : W) (pt : ByteArray) (po base : Nat)
    (hH : Holds b P wF) : ∀ (fuel c : Nat) (st buf : ByteArray) (acc n : UInt64) (out : ByteArray),
    WValid (buf, acc, n) → Extends (encResetCols pt po base c st buf acc n fuel).1 wF →
    decResetCols b base c (P + wlen (buf, acc, n)) st out fuel =
      (P + wlen (encResetCols pt po base c st buf acc n fuel).1,
        (encResetCols pt po base c st buf acc n fuel).2,
        encOutReset pt po base c st out fuel) := by
  intro fuel
  induction fuel with
  | zero => intro c st buf acc n out _ _; rfl
  | succ f ih =>
    intro c st buf acc n out hv hE
    unfold encResetCols at hE ⊢
    unfold decResetCols encOutReset
    by_cases hc : c < nCols
    · simp only [hc, ite_true] at hE ⊢
      generalize hX : writeExc (buf, acc, n) st (colOff base c) (rd32 pt (po + 8 + 4 * c)) = x at hE ⊢
      have hx := writeExc_ok (buf, acc, n) st (colOff base c) (rd32 pt (po + 8 + 4 * c)) hv
      rw [hX] at hx
      have hEx : Extends x.1 wF := Extends.trans (encResetCols_valid _ _ _ _ _ _ _ _ _ hx.1).2 hE
      have hrt := exc_rt b P (buf, acc, n) wF st (colOff base c) (rd32 pt (po + 8 + 4 * c)) out hv hH
        (by rw [hX]; exact hEx)
      rw [hX] at hrt
      simp only [hrt]
      have hst : x.2 = (writeExc ((.empty, 0, 0) : W) st (colOff base c) (rd32 pt (po + 8 + 4 * c))).2 := by
        rw [← hX]; rfl
      rw [← hst]
      exact ih _ _ _ _ _ _ hx.1 hE
    · simp only [hc, ite_false]

/-! Record level -/

/-- A sub-field of a written field reads back. -/
theorem readBits_sub (b : ByteArray) (P : Nat) (w wF : W) (v width : UInt64) (sh m : Nat)
    (hsm : sh + m ≤ width.toNat) (hm : m ≤ 32) (hv : WValid w) (hw : width ≤ 32)
    (hH : Holds b P wF) (hE : Extends (wr w v width) wF) :
    readBits b (P + wlen w + sh) m = (v >>> sh.toUInt64) &&& wmask m.toUInt64 := by
  have hm64 : m.toUInt64 ≤ 32 := by rw [UInt64.le_iff_toNat_le]; simp; omega
  have hmn : m.toUInt64.toNat = m := by simp; omega
  have hw' : width.toNat ≤ 32 := by simpa [UInt64.le_iff_toNat_le] using hw
  have hsn : sh.toUInt64.toNat = sh := by simp; omega
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [readBits_bit _ _ _ hm]
  simp only [UInt64.toBitVec_and, BitVec.getLsbD_and, wmask_bit _ hm64, hmn,
    UInt64.toBitVec_shiftRight, BitVec.getLsbD_ushiftRight]
  by_cases him : i < m
  · have e : P + wlen w + sh + i = P + wlen w + (sh + i) := by omega
    rw [e, field_bit b P w wF v width hv hw hH hE (sh + i) (by omega)]
    simp [him, hsn, Nat.mod_eq_of_lt (show sh < 64 by omega), Nat.add_comm]
  · simp [him]

theorem wr64_ok (w : W) (v : UInt64) (hv : WValid w) :
    WValid (wr64 w v) ∧ Extends w (wr64 w v) ∧ wlen (wr64 w v) = wlen w + 64 := by
  unfold wr64
  have h32 : (32 : UInt64) ≤ 32 := by decide
  have h1 := wr_ok w (v &&& 0xffffffff) 32 hv h32
  have h2 := wr_ok _ (v >>> 32) 32 h1.1 h32
  refine ⟨h2.1, Extends.trans h1.2 h2.2, ?_⟩
  rw [wlen_wr _ _ _ h1.1 h32, wlen_wr _ _ _ hv h32]; rfl

theorem wr64_rt (b : ByteArray) (P : Nat) (w wF : W) (v : UInt64) (hv : WValid w) (hH : Holds b P wF)
    (hE : Extends (wr64 w v) wF) : rd64bits b (P + wlen w) = v := by
  unfold wr64 at hE
  unfold rd64bits
  have h32 : (32 : UInt64) ≤ 32 := by decide
  have hv1 := wr_valid w (v &&& 0xffffffff) 32 hv h32
  have hE1 := Extends.trans (wr_extends' _ (v >>> 32) 32 hv1 h32) hE
  rw [readBits_field b P w wF _ 32 (by omega) hv hH hE1]
  have p : P + wlen w + 32 = P + wlen (wr w (v &&& 0xffffffff) 32) := by
    rw [wlen_wr _ _ _ hv h32]; rfl
  rw [p, readBits_field b P _ wF _ 32 (by omega) hv1 hH hE]
  show (v &&& (0xffffffff : UInt64) &&& wmask 32) ||| ((v >>> 32 &&& wmask 32) <<< 32) = v
  unfold wmask; bv_decide

theorem size_pushLowBytes (acc : UInt64) : ∀ (f : Nat) (buf : ByteArray), (pushLowBytes buf acc f).size = buf.size + f := by
  intro f
  induction f generalizing acc with
  | zero => intro buf; rfl
  | succ f ih => intro buf; simp only [pushLowBytes]; rw [ih]; simp; omega

theorem size_wfinish (w : W) : (wfinish w).size = w.1.size + (w.2.2.toNat + 7) / 8 := by
  unfold wfinish; rw [size_pushLowBytes]

theorem holds_embed (b rec : ByteArray) (p : Nat) (wF : W) (hv : WValid wF) (hrec : rec = wfinish wF)
    (hemb : ∀ k, k < 8 * rec.size → bitOf b (8 * p + k) = bitOf rec k) : Holds b (8 * p) wF := by
  intro k hk
  have : k < 8 * rec.size := by
    rw [hrec, size_wfinish]; unfold wlen at hk; omega
  rw [hemb k this, hrec, bitOf_wfinish _ hv]

/-- The encoder's timestamp field. -/
def encTs (w : W) (ts prevTs : Int64) : W :=
  let dts := ts - prevTs
  if dts == 1 then wr w 0 1
  else if 2 ≤ dts && dts ≤ 16 then wr w ((1 : UInt64) ||| ((dts - 2).toUInt64 <<< 1)) 5
  else wr64 (wr w 0x1f 5) ts.toUInt64

/-- The decoder's timestamp field. -/
def decTs (b : ByteArray) (pos : Nat) (prevTs : Int64) : Int64 × Nat :=
  if readBits b pos 1 == 0 then (prevTs + 1, pos + 1)
  else
    let v := readBits b (pos + 1) 4
    if v < 15 then (prevTs + (v + 2).toInt64, pos + 5)
    else ((rd64bits b (pos + 5)).toInt64, pos + 69)

theorem encTs_ok (w : W) (ts prevTs : Int64) (hv : WValid w) : WValid (encTs w ts prevTs) ∧ Extends w (encTs w ts prevTs) := by
  unfold encTs; dsimp only
  split
  · exact wr_ok _ _ _ hv (by decide)
  · split
    · exact wr_ok _ _ _ hv (by decide)
    · have h1 := wr_ok w 0x1f 5 hv (by decide)
      have h2 := wr64_ok _ ts.toUInt64 h1.1
      exact ⟨h2.1, Extends.trans h1.2 h2.2.1⟩

theorem ts_rt (b : ByteArray) (P : Nat) (w wF : W) (ts prevTs : Int64) (hv : WValid w) (hH : Holds b P wF)
    (hE : Extends (encTs w ts prevTs) wF) : decTs b (P + wlen w) prevTs = (ts, P + wlen (encTs w ts prevTs)) := by
  unfold encTs at hE ⊢; unfold decTs; dsimp only at hE ⊢
  have h1 : (1 : UInt64) ≤ 32 := by decide
  have h5 : (5 : UInt64) ≤ 32 := by decide
  by_cases ha : (ts - prevTs == 1) = true
  · simp only [ha, ite_true] at hE ⊢
    rw [readBits_field b P w wF 0 1 (by omega) hv hH hE]
    have : ((0 : UInt64) &&& wmask (1 : Nat).toUInt64 == 0) = true := by decide
    simp only [this, ite_true, wlen_wr _ _ _ hv h1]
    have : prevTs + 1 = ts := by revert ha; bv_decide
    rw [this]; rfl
  · simp only [ha, ite_false, Bool.false_eq_true] at hE ⊢
    by_cases hb : (2 ≤ ts - prevTs && ts - prevTs ≤ 16) = true
    · simp only [hb, ite_true, Bool.false_eq_true, ite_false] at hE ⊢
      have hb' : 2 ≤ ts - prevTs ∧ ts - prevTs ≤ 16 := by simpa using hb
      have r0 := readBits_sub b P w wF _ 5 0 1 (by decide) (by omega) hv h5 hH hE
      rw [Nat.add_zero] at r0
      rw [r0]
      rw [readBits_sub b P w wF _ 5 1 4 (by decide) (by omega) hv h5 hH hE]
      have c1 : (((1 : UInt64) ||| ((ts - prevTs - 2).toUInt64 <<< 1)) >>> (0 : Nat).toUInt64 &&& wmask (1 : Nat).toUInt64 == 0) = false := by
        show ((((1 : UInt64) ||| ((ts - prevTs - 2).toUInt64 <<< 1)) >>> 0 &&& wmask 1) == 0) = false
        unfold wmask; bv_decide
      have c2 : (((1 : UInt64) ||| ((ts - prevTs - 2).toUInt64 <<< 1)) >>> (1 : Nat).toUInt64 &&& wmask (4 : Nat).toUInt64) < 15 ∧
          prevTs + ((((1 : UInt64) ||| ((ts - prevTs - 2).toUInt64 <<< 1)) >>> (1 : Nat).toUInt64 &&& wmask (4 : Nat).toUInt64) + 2).toInt64 = ts := by
        show ((((1 : UInt64) ||| ((ts - prevTs - 2).toUInt64 <<< 1)) >>> 1 &&& wmask 4) < 15) ∧
          prevTs + ((((1 : UInt64) ||| ((ts - prevTs - 2).toUInt64 <<< 1)) >>> 1 &&& wmask 4) + 2).toInt64 = ts
        have := hb'.1; have := hb'.2
        unfold wmask; revert hb'; bv_decide
      simp only [c1, c2.1, c2.2, ite_true, Bool.false_eq_true, ite_false, wlen_wr _ _ _ hv h5]
      rfl
    · simp only [hb, ite_false, Bool.false_eq_true] at hE ⊢
      have hv1 := wr_valid w 0x1f 5 hv h5
      have h64 := wr64_ok _ ts.toUInt64 hv1
      have hE1 : Extends (wr w 0x1f 5) wF := Extends.trans h64.2.1 hE
      have r0 := readBits_sub b P w wF _ 5 0 1 (by decide) (by omega) hv h5 hH hE1
      rw [Nat.add_zero] at r0
      rw [r0]
      rw [readBits_sub b P w wF _ 5 1 4 (by decide) (by omega) hv h5 hH hE1]
      have c1 : ((0x1f : UInt64) >>> (0 : Nat).toUInt64 &&& wmask (1 : Nat).toUInt64 == 0) = false := by decide
      have c2 : ¬ ((0x1f : UInt64) >>> (1 : Nat).toUInt64 &&& wmask (4 : Nat).toUInt64) < 15 := by decide
      simp only [c1, c2, Bool.false_eq_true, ite_false]
      have p : P + wlen w + 5 = P + wlen (wr w 0x1f 5) := by rw [wlen_wr _ _ _ hv h5]; rfl
      rw [p, wr64_rt b P _ wF _ hv1 hH hE, h64.2.2]
      rw [wlen_wr _ _ _ hv h5]
      have : ts.toUInt64.toInt64 = ts := by simp
      rw [this]
      show (ts, P + wlen w + 69) = (ts, P + (wlen w + 5 + 64))
      congr 1

def encMask (w : W) (mask : UInt64) : W := if mask == 0 then wr w 1 1 else wr64 (wr w 0 1) mask

def decMask (b : ByteArray) (pos : Nat) : UInt64 × Nat :=
  if readBits b pos 1 == 1 then ((0 : UInt64), pos + 1) else (rd64bits b (pos + 1), pos + 65)

theorem encMask_ok (w : W) (mask : UInt64) (hv : WValid w) : WValid (encMask w mask) ∧ Extends w (encMask w mask) := by
  unfold encMask
  split
  · exact wr_ok _ _ _ hv (by decide)
  · have h1 := wr_ok w 0 1 hv (by decide)
    have h2 := wr64_ok _ mask h1.1
    exact ⟨h2.1, Extends.trans h1.2 h2.2.1⟩

theorem mask_rt (b : ByteArray) (P : Nat) (w wF : W) (mask : UInt64) (hv : WValid w) (hH : Holds b P wF)
    (hE : Extends (encMask w mask) wF) : decMask b (P + wlen w) = (mask, P + wlen (encMask w mask)) := by
  unfold encMask at hE ⊢; unfold decMask
  have h1 : (1 : UInt64) ≤ 32 := by decide
  by_cases hm : (mask == 0) = true
  · simp only [hm, ite_true] at hE ⊢
    rw [readBits_field b P w wF 1 1 (by omega) hv hH hE]
    have : ((1 : UInt64) &&& wmask (1 : Nat).toUInt64 == 1) = true := by decide
    simp only [this, ite_true, wlen_wr _ _ _ hv h1]
    have : mask = 0 := by simpa using hm
    rw [this]; rfl
  · simp only [hm, ite_false, Bool.false_eq_true] at hE ⊢
    have hv1 := wr_valid w 0 1 hv h1
    have h64 := wr64_ok _ mask hv1
    rw [readBits_field b P w wF 0 1 (by omega) hv hH (Extends.trans h64.2.1 hE)]
    have : ((0 : UInt64) &&& wmask (1 : Nat).toUInt64 == 1) = false := by decide
    simp only [this, Bool.false_eq_true, ite_false]
    have p : P + wlen w + 1 = P + wlen (wr w 0 1) := by rw [wlen_wr _ _ _ hv h1]; rfl
    rw [p, wr64_rt b P _ wF _ hv1 hH hE, h64.2.2, wlen_wr _ _ _ hv h1]
    show (mask, P + wlen w + 65) = (mask, P + (wlen w + 1 + 64))
    congr 1

/-- What `decodeRecord` appends to `out` for a record, computed from the encoder's side. -/
def encOutRecord (st : ByteArray) (base : Nat) (pt : ByteArray) (po : Nat) (out : ByteArray) : ByteArray :=
  let ts := (rd64 pt po).toInt64
  if st.get! base == 0 then encOutReset pt po base 0 (resetState st base) (push64 out ts.toUInt64) nCols
  else
    let (ks, mask) := classifyCols st pt po base 0 (.emptyWithCapacity (4 * nCols)) 0 nCols
    encOutCols pt ks po base mask 0 st (push64 out ts.toUInt64) nCols

end Ledger.Proofs
