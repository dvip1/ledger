import Std.Tactic.BVDecide
import Proofs.RecordMain
/-! # C6, meaning: every decoded column is the exact float the device sent

`record_rt` says the decoder reproduces `encOutRecord`. Here: `encOutRecord` is the timestamp
followed by 64 pairs `(e, v)`, and `colBits e v` (the value `/readings` renders) equals the
float32 bits of that sensor in the plaintext. -/
set_option linter.unusedSimpArgs false

namespace Ledger.Proofs
open Ledger Ledger.Codec Ledger.Render

/-! Byte-level frame lemmas -/

theorem get!_eq (b : ByteArray) (i : Nat) : b.get! i = b[i]! := by
  rw [get!_eq_byteZ]; unfold byteZ
  split
  · rename_i h; rw [getElem!_pos b i h]
  · rename_i h; simp [h]; rfl

theorem get!_set!_ne (b : ByteArray) (i j : Nat) (v : UInt8) (h : i ≠ j) : (b.set! i v).get! j = b.get! j := by
  rw [get!_eq, get!_eq, ByteArray.getElem!_set!_ne _ _ _ _ h]

theorem get!_set32_ne (b : ByteArray) (i j : Nat) (v : UInt32) (h : j < i ∨ i + 4 ≤ j) :
    (set32 b i v).get! j = b.get! j := by
  unfold set32
  rw [get!_set!_ne _ _ _ _ (by omega), get!_set!_ne _ _ _ _ (by omega), get!_set!_ne _ _ _ _ (by omega),
    get!_set!_ne _ _ _ _ (by omega)]

theorem get!_push_lt (b : ByteArray) (x : UInt8) (i : Nat) (h : i < b.size) : (b.push x).get! i = b.get! i := by
  rw [get!_eq, get!_eq, ByteArray.getElem!_push]; simp [Nat.ne_of_lt h]

theorem get!_push_eq (b : ByteArray) (x : UInt8) : (b.push x).get! b.size = x := by
  rw [get!_eq, ByteArray.getElem!_push]; simp

theorem size_push32 (b : ByteArray) (v : UInt32) : (push32 b v).size = b.size + 4 := by
  simp [push32]

theorem rd32_push32_lt (b : ByteArray) (v : UInt32) (i : Nat) (h : i + 4 ≤ b.size) : rd32 (push32 b v) i = rd32 b i := by
  unfold rd32 push32
  rw [get!_push_lt _ _ _ (by first | omega | (simp <;> omega)), get!_push_lt _ _ _ (by first | omega | (simp <;> omega)), get!_push_lt _ _ _ (by first | omega | (simp <;> omega)),
    get!_push_lt _ _ _ (by first | omega | (simp <;> omega))]
  rw [get!_push_lt _ _ (i+1) (by first | omega | (simp <;> omega)), get!_push_lt _ _ (i+1) (by first | omega | (simp <;> omega)), get!_push_lt _ _ (i+1) (by first | omega | (simp <;> omega)),
    get!_push_lt _ _ (i+1) (by first | omega | (simp <;> omega))]
  rw [get!_push_lt _ _ (i+2) (by first | omega | (simp <;> omega)), get!_push_lt _ _ (i+2) (by first | omega | (simp <;> omega)), get!_push_lt _ _ (i+2) (by first | omega | (simp <;> omega)),
    get!_push_lt _ _ (i+2) (by first | omega | (simp <;> omega))]
  rw [get!_push_lt _ _ (i+3) (by first | omega | (simp <;> omega)), get!_push_lt _ _ (i+3) (by first | omega | (simp <;> omega)), get!_push_lt _ _ (i+3) (by first | omega | (simp <;> omega)),
    get!_push_lt _ _ (i+3) (by first | omega | (simp <;> omega))]

theorem rd32_push32_eq (b : ByteArray) (v : UInt32) : rd32 (push32 b v) b.size = v := by
  unfold rd32 push32
  have s1 : b.size < (b.push v.toUInt8).size := by simp
  have s2 : b.size + 1 < ((b.push v.toUInt8).push (v >>> 8).toUInt8).size := by simp
  have s3 : b.size + 2 < (((b.push v.toUInt8).push (v >>> 8).toUInt8).push (v >>> 16).toUInt8).size := by simp
  rw [get!_push_lt _ _ _ (by first | omega | (simp <;> omega)), get!_push_lt _ _ _ (by first | omega | (simp <;> omega)), get!_push_lt _ _ _ (by first | omega | (simp <;> omega)), get!_push_eq]
  rw [get!_push_lt _ _ (b.size+1) (by first | omega | (simp <;> omega)), get!_push_lt _ _ (b.size+1) (by first | omega | (simp <;> omega))]
  rw [show b.size + 1 = (b.push v.toUInt8).size by simp, get!_push_eq]
  rw [get!_push_lt _ _ (b.size+2) (by first | omega | (simp <;> omega))]
  rw [show b.size + 2 = ((b.push v.toUInt8).push (v >>> 8).toUInt8).size by simp, get!_push_eq]
  rw [show b.size + 3 = (((b.push v.toUInt8).push (v >>> 8).toUInt8).push (v >>> 16).toUInt8).size by simp, get!_push_eq]
  bv_decide

/-! Exceptions and regular values decode exactly -/

theorem colBits_exception (u : UInt32) : colBits (exception u).1 (exception u).2 = u := by
  unfold exception colBits
  split
  · rename_i e k h
    have he : e < 10 := by
      unfold findScale at h; dsimp only at h
      split at h
      · simp at h; omega
      · exact findScale_go_lt u 10 0 e k (by omega) h
    have hs := findScale_sound u 2 (by omega) e k h
    have h8 : e.toUInt8.toNat = e := by simp; omega
    have hle : e.toUInt8 ≤ 9 := by rw [UInt8.le_iff_toNat_le, h8]; simp; omega
    simp only [hle, ite_true, h8, Int32.toInt32_toUInt32]
    exact hs
  · simp [eRaw]

theorem colBits_regular (st : ByteArray) (o : Nat) (u : UInt32) (h : classify st o u >>> 32 = 1) :
    colBits (st.get! (o + 8)) (classify st o u).toUInt32 = u := by
  unfold classify at *
  by_cases he : st.get! (o + 8) ≤ 9
  · simp only [he, ite_true] at h ⊢
    unfold colBits
    simp only [he, ite_true]
    have : (st.get! (o + 8)).toNat < 10 := by
      have := (UInt8.le_iff_toNat_le).mp he; simp at this; omega
    exact scaleOkPacked_sound u _ this h
  · simp only [he, ite_false] at h; exact absurd h (by decide)

/-! The classification pass -/

theorem mask_test (m : UInt64) (i : Nat) (hi : i < 64) :
    (m >>> i.toUInt64 &&& 1 == 0) = !m.toBitVec.getLsbD i := by
  have hin : i.toUInt64.toNat = i := by simp; omega
  cases h : m.toBitVec.getLsbD i
  · simp only [Bool.not_false]
    rw [beq_iff_eq]; apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp [UInt64.toBitVec_shiftRight, hin, Nat.mod_eq_of_lt hi]
    intro hj0 hjz; subst hjz; rw [Nat.add_zero] at hj0; rw [hj0] at h; cases h
  · simp only [Bool.not_true]
    rw [beq_eq_false_iff_ne]; intro h0
    have := congrArg (fun x : UInt64 => x.toBitVec.getLsbD 0) h0
    simp [UInt64.toBitVec_shiftRight, hin, Nat.mod_eq_of_lt hi] at this
    rw [this] at h; simp at h

def kv (st pt : ByteArray) (po base c : Nat) : UInt64 := classify st (colOff base c) (rd32 pt (po + 8 + 4 * c))

theorem classifyCols_spec (st pt : ByteArray) (po base : Nat) : ∀ (fuel c : Nat) (ks : ByteArray) (mask : UInt64),
    ks.size = 4 * c → nCols ≤ c + fuel →
    (∀ i, i < c → rd32 (classifyCols st pt po base c ks mask fuel).1 (4 * i) = rd32 ks (4 * i)) ∧
    (∀ i, c ≤ i → i < nCols → rd32 (classifyCols st pt po base c ks mask fuel).1 (4 * i) =
        if kv st pt po base i >>> 32 == 1 then (kv st pt po base i).toUInt32 else 0) ∧
    (∀ i, i < nCols → (classifyCols st pt po base c ks mask fuel).2.toBitVec.getLsbD i =
        (mask.toBitVec.getLsbD i || (decide (c ≤ i) && !(kv st pt po base i >>> 32 == 1)))) := by
  intro fuel
  induction fuel with
  | zero =>
    intro c ks mask _ hf
    refine ⟨fun i _ => rfl, fun i h1 h2 => by omega, fun i hi => ?_⟩
    have : ¬ c ≤ i := by omega
    simp [classifyCols, this]
  | succ f ih =>
    intro c ks mask hs hf
    unfold classifyCols
    by_cases hc : c < nCols
    · simp only [hc, ite_true]
      have hcv : classify st (colOff base c) (rd32 pt (po + 8 + 4 * c)) = kv st pt po base c := rfl
      rw [hcv]
      split
      · rename_i hr
        have H := ih (c+1) (push32 ks (kv st pt po base c).toUInt32) mask (by rw [size_push32]; omega) (by omega)
        refine ⟨fun i hi => ?_, fun i h1 h2 => ?_, fun i hi => ?_⟩
        · rw [H.1 i (by omega), rd32_push32_lt _ _ _ (by omega)]
        · by_cases hic : i = c
          · subst hic
            rw [H.1 i (by omega), show 4 * i = ks.size by omega, rd32_push32_eq]
            simp [hr]
          · exact H.2.1 i (by omega) h2
        · rw [H.2.2 i hi]
          by_cases hic : i = c
          · subst hic; simp [hr]
          · have : (decide (c + 1 ≤ i)) = decide (c ≤ i) := by
              apply decide_eq_decide.mpr; omega
            rw [this]
      · rename_i hr
        have hc64 : c < 64 := hc
        have H := ih (c+1) (push32 ks 0) (mask ||| (1 <<< c.toUInt64)) (by rw [size_push32]; omega) (by omega)
        refine ⟨fun i hi => ?_, fun i h1 h2 => ?_, fun i hi => ?_⟩
        · rw [H.1 i (by omega), rd32_push32_lt _ _ _ (by omega)]
        · by_cases hic : i = c
          · subst hic
            rw [H.1 i (by omega), show 4 * i = ks.size by omega, rd32_push32_eq]
            simp [hr]
          · exact H.2.1 i (by omega) h2
        · rw [H.2.2 i hi]
          have hcn : c.toUInt64.toNat = c := by simp; omega
          have hi64 : i < 64 := hi
          by_cases hic : i = c
          · subst hic; simp [hr, UInt64.toBitVec_shiftLeft, hcn, Nat.mod_eq_of_lt hc64] <;> omega
          · have : (decide (c + 1 ≤ i)) = decide (c ≤ i) := by
              apply decide_eq_decide.mpr; omega
            rw [this]
            simp [UInt64.toBitVec_shiftLeft, hcn, Nat.mod_eq_of_lt hc64, hic, Ne.symm hic]
            by_cases hlt : i < c
            · simp [hlt]
            · have : i - c ≠ 0 := by omega
              simp [this]
    · simp only [hc, ite_false]
      refine ⟨fun i _ => by first | rfl | trivial, fun i h1 h2 => by omega, fun i hi => ?_⟩
      have : ¬ c ≤ i := by omega
      simp [this]

/-! The pairs the decoder emits -/

/-- Append `(e u8, v u32)` pairs, the decoder's per-column output format. -/
def pushPairs (out : ByteArray) : List (UInt8 × UInt32) → ByteArray
  | [] => out
  | (e, v) :: t => pushPairs (push32 (out.push e) v) t

/-- A list of pairs that decodes to the plaintext's sensors `c, c+1, …`. -/
def PairsOk (pt : ByteArray) (po c : Nat) (l : List (UInt8 × UInt32)) : Prop :=
  ∀ j (h : j < l.length), colBits l[j].1 l[j].2 = rd32 pt (po + 8 + 4 * (c + j))

theorem pairsOk_cons (pt : ByteArray) (po c : Nat) (p : UInt8 × UInt32) (l : List (UInt8 × UInt32))
    (hp : colBits p.1 p.2 = rd32 pt (po + 8 + 4 * c)) (hl : PairsOk pt po (c + 1) l) : PairsOk pt po c (p :: l) := by
  intro j hj
  cases j with
  | zero => simpa using hp
  | succ j =>
    have := hl j (by simp at hj; omega)
    simp only [List.getElem_cons_succ]
    rw [this]; congr 2; omega

theorem writeExc_st_get (st : ByteArray) (o : Nat) (u : UInt32) (j : Nat) (h : j < o ∨ o + 9 ≤ j) :
    (writeExc ((.empty, 0, 0) : W) st o u).2.get! j = st.get! j := by
  unfold writeExc
  generalize exception u = ev
  obtain ⟨e, v⟩ := ev
  dsimp only
  rw [get!_set32_ne _ _ _ _ (by omega), get!_set!_ne _ _ _ _ (by omega)]

theorem colOff_gap (base i c : Nat) (h : c < i) : colOff base c + 20 ≤ colOff base i + 8 := by
  unfold colOff; omega

theorem encOutCols_meaning (st0 pt : ByteArray) (po base : Nat) (ks : ByteArray) (mask : UInt64) :
    ∀ (fuel c : Nat) (st out : ByteArray), nCols ≤ c + fuel →
    (∀ i, c ≤ i → i < nCols → rd32 ks (4 * i) =
        if kv st0 pt po base i >>> 32 == 1 then (kv st0 pt po base i).toUInt32 else 0) →
    (∀ i, c ≤ i → i < nCols → mask.toBitVec.getLsbD i = !(kv st0 pt po base i >>> 32 == 1)) →
    (∀ i, c ≤ i → i < nCols → st.get! (colOff base i + 8) = st0.get! (colOff base i + 8)) →
    ∃ l, encOutCols pt ks po base mask c st out fuel = pushPairs out l ∧ l.length = nCols - c ∧ PairsOk pt po c l := by
  intro fuel
  induction fuel with
  | zero => intro c st out hf _ _ _; exact ⟨[], rfl, by simp; omega, fun j h => by simp at h⟩
  | succ f ih =>
    intro c st out hf Hks Hm Hst
    unfold encOutCols
    by_cases hc : c < nCols
    · simp only [hc, ite_true]
      have hc64 : c < 64 := hc
      rw [mask_test _ _ hc64, Hm c (Nat.le_refl _) hc]
      by_cases hr : (kv st0 pt po base c >>> 32 == 1) = true
      · simp only [hr, Bool.not_true, Bool.not_false, ite_true]
        have hk : rd32 ks (4 * c) = (kv st0 pt po base c).toUInt32 := by rw [Hks c (Nat.le_refl _) hc]; simp [hr]
        generalize hS : set32 (set32 st (colOff base c) (rd32 ks (4 * c))) (colOff base c + 4) _ = st'
        have he : st'.get! (colOff base c + 8) = st0.get! (colOff base c + 8) := by
          rw [← hS, get!_set32_ne _ _ _ _ (by omega), get!_set32_ne _ _ _ _ (by omega), Hst c (Nat.le_refl _) hc]
        have Hst' : ∀ i, c + 1 ≤ i → i < nCols → st'.get! (colOff base i + 8) = st0.get! (colOff base i + 8) := by
          intro i h1 h2
          have := colOff_gap base i c (by omega)
          rw [← hS, get!_set32_ne _ _ _ _ (by omega), get!_set32_ne _ _ _ _ (by omega), Hst i (by omega) h2]
        obtain ⟨l, hl, hlen, hok⟩ := ih (c+1) st' _ (by omega) (fun i h1 h2 => Hks i (by omega) h2)
          (fun i h1 h2 => Hm i (by omega) h2) Hst'
        refine ⟨(st'.get! (colOff base c + 8), rd32 ks (4 * c)) :: l, hl, by simp [hlen]; omega, ?_⟩
        apply pairsOk_cons _ _ _ _ _ _ hok
        simp only
        rw [he, hk]
        exact colBits_regular st0 (colOff base c) _ (by simp only [kv] at hr; simpa using hr)
      · simp only [hr, Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_false]
        generalize hS : (writeExc ((.empty, 0, 0) : W) st (colOff base c) (rd32 pt (po + 8 + 4 * c))).2 = st'
        have Hst' : ∀ i, c + 1 ≤ i → i < nCols → st'.get! (colOff base i + 8) = st0.get! (colOff base i + 8) := by
          intro i h1 h2
          have := colOff_gap base i c (by omega)
          rw [← hS, writeExc_st_get _ _ _ _ (by omega), Hst i (by omega) h2]
        obtain ⟨l, hl, hlen, hok⟩ := ih (c+1) st' _ (by omega) (fun i h1 h2 => Hks i (by omega) h2)
          (fun i h1 h2 => Hm i (by omega) h2) Hst'
        refine ⟨exception (rd32 pt (po + 8 + 4 * c)) :: l, hl, by simp [hlen]; omega, ?_⟩
        exact pairsOk_cons _ _ _ _ _ (colBits_exception _) hok
    · simp only [hc, ite_false]
      exact ⟨[], rfl, by simp; omega, fun j h => by simp at h⟩

theorem encOutReset_meaning (pt : ByteArray) (po base : Nat) :
    ∀ (fuel c : Nat) (st out : ByteArray), nCols ≤ c + fuel →
    ∃ l, encOutReset pt po base c st out fuel = pushPairs out l ∧ l.length = nCols - c ∧ PairsOk pt po c l := by
  intro fuel
  induction fuel with
  | zero => intro c st out hf; exact ⟨[], rfl, by simp; omega, fun j h => by simp at h⟩
  | succ f ih =>
    intro c st out hf
    unfold encOutReset
    by_cases hc : c < nCols
    · simp only [hc, ite_true]
      obtain ⟨l, hl, hlen, hok⟩ := ih (c+1) (writeExc ((.empty, 0, 0) : W) st (colOff base c) (rd32 pt (po + 8 + 4 * c))).2
        (push32 (out.push (exception (rd32 pt (po + 8 + 4 * c))).1) (exception (rd32 pt (po + 8 + 4 * c))).2) (by omega)
      refine ⟨exception (rd32 pt (po + 8 + 4 * c)) :: l, hl, by simp [hlen]; omega, ?_⟩
      exact pairsOk_cons _ _ _ _ _ (colBits_exception _) hok
    · simp only [hc, ite_false]
      exact ⟨[], rfl, by simp; omega, fun j h => by simp at h⟩

/-- **C6, meaning.** What the decoder emits for a record is the reading's timestamp followed by
    64 pairs, and pair `c` renders (`colBits`) to exactly sensor `c`'s float32 bits. -/
theorem encOutRecord_meaning (st : ByteArray) (base : Nat) (pt : ByteArray) (po : Nat) (out : ByteArray) :
    ∃ l, encOutRecord st base pt po out = pushPairs (push64 out (rd64 pt po).toInt64.toUInt64) l ∧
      l.length = 64 ∧ PairsOk pt po 0 l := by
  unfold encOutRecord
  dsimp only
  split
  · exact encOutReset_meaning pt po base nCols 0 _ _ (by omega)
  · have H := classifyCols_spec st pt po base nCols 0 (.emptyWithCapacity (4 * nCols)) 0
      (by rfl) (by omega)
    generalize classifyCols st pt po base 0 (.emptyWithCapacity (4 * nCols)) 0 nCols = km at H
    obtain ⟨ks, mask⟩ := km
    exact encOutCols_meaning st pt po base ks mask nCols 0 st _ (by omega)
      (fun i _ h2 => H.2.1 i (by omega) h2)
      (fun i _ h2 => by rw [H.2.2 i h2]; simp)
      (fun i _ _ => rfl)

end Ledger.Proofs

namespace Ledger.Proofs
open Ledger Ledger.Codec

/-- **C6.** Encode a reading against codec state `st`; put the record at byte `p` of any byte
    array. Decoding there against the same state returns the reading's timestamp and 64 columns,
    each rendering to exactly the float32 bits the device sent, plus the encoder's next state and
    the position right after the record. -/
theorem record_roundtrip (st : ByteArray) (base : Nat) (pt : ByteArray) (po : Nat) (prevTs : Int64)
    (b : ByteArray) (p : Nat) (out : ByteArray)
    (hemb : ∀ k, k < 8 * (encodeRecord st base pt po prevTs).1.size →
      bitOf b (8 * p + k) = bitOf (encodeRecord st base pt po prevTs).1 k)
    (hsz : p + (encodeRecord st base pt po prevTs).1.size ≤ b.size) :
    ∃ l, l.length = 64 ∧ PairsOk pt po 0 l ∧
      decodeRecord b (8 * p) st base prevTs out =
        some (8 * (p + (encodeRecord st base pt po prevTs).1.size), (encodeRecord st base pt po prevTs).2,
          pushPairs (push64 out (rd64 pt po).toInt64.toUInt64) l, (rd64 pt po).toInt64) := by
  obtain ⟨l, hl, hlen, hok⟩ := encOutRecord_meaning st base pt po out
  exact ⟨l, hlen, hok, by rw [record_rt st base pt po prevTs b p out hemb hsz, hl]⟩

end Ledger.Proofs
