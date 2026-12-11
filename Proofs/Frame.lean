import Proofs.Storage
/-! # Frame lemma: `encodeRecord` only touches its device's state region

The codec state of all devices lives in one array; device `d` owns `enc[stride*d, stride*(d+1))`.
`Agree st base s`: the region of `st` at `base` equals the standalone region `s`.
`Frame st st' base`: `st'` equals `st` outside that region.

`encodeRecord_frame`: encoding against the shared array at `base` writes the same record bytes as
encoding against the region alone, leaves a region that agrees with the standalone result, and
changes nothing outside the region. -/
set_option linter.unusedSimpArgs false

namespace Ledger.Proofs
open Ledger Ledger.Codec

attribute [local irreducible] nCols

theorem nCols_eq : nCols = 64 := by unfold nCols; rfl
theorem stride_eq : stride = 776 := by unfold stride; rw [nCols_eq]

def Agree (st : ByteArray) (base : Nat) (s : ByteArray) : Prop :=
  s.size = stride ∧ base + stride ≤ st.size ∧ ∀ i, i < stride → st.get! (base + i) = s.get! i

/-- Offsets of a region that the codec reads or writes: byte 0 (valid flag) and bytes 0..8 of each
    12-byte column slot. -/
def Used (i : Nat) : Prop := i = 0 ∨ (8 ≤ i ∧ (i - 8) % 12 < 9 ∧ i < stride)

/-- `st'` equals `st` outside the region at `base` and at the region's unused offsets. -/
def Frame (st st' : ByteArray) (base : Nat) : Prop :=
  st'.size = st.size ∧ ∀ i, ((i < base ∨ base + stride ≤ i) ∨ (base ≤ i ∧ ¬ Used (i - base))) →
    st'.get! i = st.get! i

theorem Frame.refl (st : ByteArray) (base : Nat) : Frame st st base := ⟨rfl, fun _ _ => rfl⟩

theorem Frame.trans {a b c : ByteArray} {base : Nat} (h1 : Frame a b base) (h2 : Frame b c base) : Frame a c base :=
  ⟨by rw [h2.1, h1.1], fun i hi => by rw [h2.2 i hi, h1.2 i hi]⟩

theorem size_setB (b : ByteArray) (i : Nat) (v : UInt8) : (b.set! i v).size = b.size := by
  simp

theorem agree_get {st s : ByteArray} {base : Nat} (h : Agree st base s) (x : Nat) (hx : x < stride) :
    st.get! (base + x) = s.get! x := h.2.2 x hx

theorem agree_rd32 {st s : ByteArray} {base : Nat} (h : Agree st base s) (x : Nat) (hx : x + 4 ≤ stride) :
    rd32 st (base + x) = rd32 s x := by
  unfold rd32
  rw [agree_get h x (by omega), show base + x + 1 = base + (x + 1) by omega, agree_get h (x+1) (by omega),
    show base + x + 2 = base + (x + 2) by omega, agree_get h (x+2) (by omega),
    show base + x + 3 = base + (x + 3) by omega, agree_get h (x+3) (by omega)]

theorem agree_set {st s : ByteArray} {base : Nat} (h : Agree st base s) (x : Nat) (hx : x < stride) (v : UInt8)
    (hu : Used x) :
    Agree (st.set! (base + x) v) base (s.set! x v) ∧ Frame st (st.set! (base + x) v) base := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨⟨by rw [size_setB]; exact h1, by rw [size_setB]; exact h2, fun i hi => ?_⟩,
    ⟨size_setB _ _ _, fun i hi => get!_set!_ne _ _ _ _ (fun heq => ?_)⟩⟩
  rotate_left
  · rcases hi with hi | ⟨_, hn⟩
    · omega
    · apply hn; rw [← heq, Nat.add_sub_cancel_left]; exact hu
  by_cases hix : i = x
  · subst hix
    rw [get!_set!_self _ _ _ (by omega), get!_set!_self _ _ _ (by omega)]
  · rw [get!_set!_ne _ _ _ _ (by omega), get!_set!_ne _ _ _ _ (by omega)]
    exact h3 i hi

theorem agree_set32 {st s : ByteArray} {base : Nat} (h : Agree st base s) (x : Nat) (hx : x + 4 ≤ stride) (v : UInt32)
    (hu : ∀ k, k < 4 → Used (x + k)) :
    Agree (set32 st (base + x) v) base (set32 s x v) ∧ Frame st (set32 st (base + x) v) base := by
  unfold set32
  obtain ⟨a1, f1⟩ := agree_set h x (by omega) v.toUInt8 (hu 0 (by omega))
  obtain ⟨a2, f2⟩ := agree_set a1 (x+1) (by omega) (v >>> 8).toUInt8 (hu 1 (by omega))
  obtain ⟨a3, f3⟩ := agree_set a2 (x+2) (by omega) (v >>> 16).toUInt8 (hu 2 (by omega))
  obtain ⟨a4, f4⟩ := agree_set a3 (x+3) (by omega) (v >>> 24).toUInt8 (hu 3 (by omega))
  simp only [show base + x + 1 = base + (x + 1) by omega, show base + x + 2 = base + (x + 2) by omega,
    show base + x + 3 = base + (x + 3) by omega]
  exact ⟨a4, f1.trans (f2.trans (f3.trans f4))⟩

theorem colOff_eq (base c : Nat) : colOff base c = base + colOff 0 c := by unfold colOff; omega

theorem colOff_lt (c : Nat) (hc : c < nCols) : colOff 0 c + 12 ≤ stride := by
  unfold colOff; rw [stride_eq]; rw [nCols_eq] at hc; omega

theorem used_col (c : Nat) (hc : c < nCols) (k : Nat) (hk : k < 9) : Used (colOff 0 c + k) := by
  unfold Used colOff; right; rw [stride_eq]; rw [nCols_eq] at hc; omega

theorem used_col4 (c : Nat) (hc : c < nCols) (j : Nat) (hj : j ≤ 4) : ∀ k, k < 4 → Used (colOff 0 c + j + k) :=
  fun k hk => by rw [Nat.add_assoc]; exact used_col c hc _ (by omega)

theorem used_col8 (c : Nat) (hc : c < nCols) : Used (colOff 0 c + 8) := used_col c hc 8 (by omega)

/-! The column passes -/

theorem classifyCols_agree (pt : ByteArray) (po : Nat) {st s : ByteArray} {base : Nat} (h : Agree st base s) :
    ∀ fuel c ks mask, classifyCols st pt po base c ks mask fuel = classifyCols s pt po 0 c ks mask fuel := by
  intro fuel
  induction fuel with
  | zero => intro c ks mask; rfl
  | succ f ih =>
    intro c ks mask
    unfold classifyCols
    split
    · next hc =>
      have hcl : classify st (colOff base c) (rd32 pt (po + 8 + 4 * c)) = classify s (colOff 0 c) (rd32 pt (po + 8 + 4 * c)) := by
        unfold classify
        rw [colOff_eq base c, Nat.add_assoc, agree_get h _ (by have := colOff_lt c hc; omega)]
      rw [hcl]
      dsimp only
      split <;> exact ih _ _ _
    · rfl

theorem writeExc_agree {st s : ByteArray} {base : Nat} (h : Agree st base s) (w : W) (c : Nat) (hc : c < nCols)
    (u : UInt32) :
    (writeExc w st (colOff base c) u).1 = (writeExc w s (colOff 0 c) u).1 ∧
    Agree (writeExc w st (colOff base c) u).2 base (writeExc w s (colOff 0 c) u).2 ∧
    Frame st (writeExc w st (colOff base c) u).2 base := by
  have hl := colOff_lt c hc
  unfold writeExc
  dsimp only
  refine ⟨rfl, ?_⟩
  rw [colOff_eq base c, Nat.add_assoc]
  obtain ⟨a1, f1⟩ := agree_set h (colOff 0 c + 8) (by omega) (exception u).1 (used_col8 c hc)
  obtain ⟨a2, f2⟩ := agree_set32 a1 (colOff 0 c) (by omega) (exception u).2 (by simpa using used_col4 c hc 0 (by omega))
  exact ⟨a2, f1.trans f2⟩

theorem encCols_agree (pt ks : ByteArray) (po : Nat) (mask : UInt64) (base : Nat) :
    ∀ fuel c (st s : ByteArray) buf acc n, Agree st base s →
    (encCols pt ks po base mask c st buf acc n fuel).1 = (encCols pt ks po 0 mask c s buf acc n fuel).1 ∧
    Agree (encCols pt ks po base mask c st buf acc n fuel).2 base (encCols pt ks po 0 mask c s buf acc n fuel).2 ∧
    Frame st (encCols pt ks po base mask c st buf acc n fuel).2 base := by
  intro fuel
  induction fuel with
  | zero => intro c st s buf acc n h; exact ⟨rfl, h, Frame.refl _ _⟩
  | succ f ih =>
    intro c st s buf acc n h
    unfold encCols
    split
    · next hc =>
      have hl := colOff_lt c hc
      dsimp only
      split
      · rw [colOff_eq base c, agree_rd32 h _ (by omega), show base + colOff 0 c + 4 = base + (colOff 0 c + 4) by omega,
          agree_rd32 h _ (by omega)]
        obtain ⟨a1, f1⟩ := agree_set32 h (colOff 0 c) (by omega) (rd32 ks (4 * c)) (by simpa using used_col4 c hc 0 (by omega))
        obtain ⟨a2, f2⟩ := agree_set32 a1 (colOff 0 c + 4) (by omega)
          (adapt (rd32 s (colOff 0 c + 4)) (zigzag (rd32 ks (4 * c) - rd32 s (colOff 0 c)))) (used_col4 c hc 4 (by omega))
        rw [← Nat.add_assoc] at a2 f2
        obtain ⟨r1, r2, r3⟩ := ih (c+1) _ _ _ _ _ a2
        exact ⟨r1, r2, f1.trans (f2.trans r3)⟩
      · obtain ⟨e1, e2, e3⟩ := writeExc_agree h (buf, acc, n) c hc (rd32 pt (po + 8 + 4 * c))
        generalize writeExc (buf, acc, n) st (colOff base c) (rd32 pt (po + 8 + 4 * c)) = X at e1 e2 e3
        generalize writeExc (buf, acc, n) s (colOff 0 c) (rd32 pt (po + 8 + 4 * c)) = Y at e1 e2 e3
        obtain ⟨⟨b1, a1, n1⟩, s1⟩ := X
        obtain ⟨⟨b2, a2, n2⟩, s2⟩ := Y
        simp only [Prod.mk.injEq] at e1
        obtain ⟨rfl, rfl, rfl⟩ := e1
        dsimp only at e2 e3 ⊢
        obtain ⟨r1, r2, r3⟩ := ih (c+1) _ _ _ _ _ e2
        exact ⟨r1, r2, e3.trans r3⟩
    · exact ⟨rfl, h, Frame.refl _ _⟩

theorem encResetCols_agree (pt : ByteArray) (po : Nat) (base : Nat) :
    ∀ fuel c (st s : ByteArray) buf acc n, Agree st base s →
    (encResetCols pt po base c st buf acc n fuel).1 = (encResetCols pt po 0 c s buf acc n fuel).1 ∧
    Agree (encResetCols pt po base c st buf acc n fuel).2 base (encResetCols pt po 0 c s buf acc n fuel).2 ∧
    Frame st (encResetCols pt po base c st buf acc n fuel).2 base := by
  intro fuel
  induction fuel with
  | zero => intro c st s buf acc n h; exact ⟨rfl, h, Frame.refl _ _⟩
  | succ f ih =>
    intro c st s buf acc n h
    unfold encResetCols
    split
    · next hc =>
      obtain ⟨e1, e2, e3⟩ := writeExc_agree h (buf, acc, n) c hc (rd32 pt (po + 8 + 4 * c))
      generalize writeExc (buf, acc, n) st (colOff base c) (rd32 pt (po + 8 + 4 * c)) = X at e1 e2 e3
      generalize writeExc (buf, acc, n) s (colOff 0 c) (rd32 pt (po + 8 + 4 * c)) = Y at e1 e2 e3
      obtain ⟨⟨b1, a1, n1⟩, s1⟩ := X
      obtain ⟨⟨b2, a2, n2⟩, s2⟩ := Y
      simp only [Prod.mk.injEq] at e1
      obtain ⟨rfl, rfl, rfl⟩ := e1
      dsimp only at e2 e3 ⊢
      obtain ⟨r1, r2, r3⟩ := ih (c+1) _ _ _ _ _ e2
      exact ⟨r1, r2, e3.trans r3⟩
    · exact ⟨rfl, h, Frame.refl _ _⟩

theorem resetCols_agree (base : Nat) : ∀ fuel c (st s : ByteArray), Agree st base s →
    Agree (resetCols st base c fuel) base (resetCols s 0 c fuel) ∧ Frame st (resetCols st base c fuel) base := by
  intro fuel
  induction fuel with
  | zero => intro c st s h; exact ⟨h, Frame.refl _ _⟩
  | succ f ih =>
    intro c st s h
    unfold resetCols
    split
    · next hc =>
      have hl := colOff_lt c hc
      dsimp only
      rw [colOff_eq base c]
      obtain ⟨a1, f1⟩ := agree_set32 h (colOff 0 c) (by omega) 0 (by simpa using used_col4 c hc 0 (by omega))
      obtain ⟨a2, f2⟩ := agree_set32 a1 (colOff 0 c + 4) (by omega) initA (used_col4 c hc 4 (by omega))
      obtain ⟨a3, f3⟩ := agree_set a2 (colOff 0 c + 8) (by omega) eNone (used_col8 c hc)
      simp only [← Nat.add_assoc] at a2 f2 a3 f3
      obtain ⟨r1, r2⟩ := ih (c+1) _ _ a3
      exact ⟨r1, f1.trans (f2.trans (f3.trans r2))⟩
    · exact ⟨h, Frame.refl _ _⟩

theorem resetState_agree {st s : ByteArray} {base : Nat} (h : Agree st base s) :
    Agree (resetState st base) base (resetState s 0) ∧ Frame st (resetState st base) base := by
  unfold resetState
  obtain ⟨a1, f1⟩ := agree_set h 0 (by rw [stride_eq]; omega) 1 (Or.inl rfl)
  rw [Nat.add_zero] at a1 f1
  obtain ⟨r1, r2⟩ := resetCols_agree base nCols 0 _ _ a1
  exact ⟨r1, f1.trans r2⟩

/-- **Frame lemma.** `encodeRecord` against the shared array at `base` = `encodeRecord` against the
    device's region alone: same record bytes, agreeing region afterwards, nothing else changed. -/
theorem encodeRecord_frame {st s : ByteArray} {base : Nat} (h : Agree st base s) (pt : ByteArray) (po : Nat)
    (prevTs : Int64) :
    (encodeRecord st base pt po prevTs).1 = (encodeRecord s 0 pt po prevTs).1 ∧
    Agree (encodeRecord st base pt po prevTs).2 base (encodeRecord s 0 pt po prevTs).2 ∧
    Frame st (encodeRecord st base pt po prevTs).2 base := by
  have h0 : st.get! base = s.get! 0 := by
    have := agree_get h 0 (by rw [stride_eq]; omega); rwa [Nat.add_zero] at this
  unfold encodeRecord
  dsimp only
  rw [h0]
  split
  · obtain ⟨a1, f1⟩ := resetState_agree h
    obtain ⟨r1, r2, r3⟩ := encResetCols_agree pt po base nCols 0 _ _ _ _ _ a1
    exact ⟨by rw [r1], r2, f1.trans r3⟩
  · rw [classifyCols_agree pt po h]
    obtain ⟨r1, r2, r3⟩ := encCols_agree pt _ po _ base nCols 0 _ _ _ _ _ h
    exact ⟨by rw [r1], r2, r3⟩

end Ledger.Proofs
