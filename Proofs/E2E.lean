import Proofs.Frame
/-! # End to end (crash-free): every accepted reading is decoded back exactly

Keyframes: when a device's page is sealed as a keyframe, `sealPage` sets byte 0 of the device's
codec region to 0, so its next record is a reset record. The query decoder does not know where
keyframes were; it threads its own state. This works because a reset record is recognised by its
first bit and decoding it starts from `resetState`, which overwrites byte 0 anyway.

`encodeStreamK` is a device's record stream with optional keyframe resets before any record;
`streamK_roundtrip` says it decodes back to its readings exactly, from the encoder's starting
state. -/
set_option linter.unusedSimpArgs false

namespace Ledger.Proofs
open Ledger Ledger.Codec

attribute [local irreducible] nCols

theorem set!_set!_same (b : ByteArray) (i : Nat) (u v : UInt8) : (b.set! i u).set! i v = b.set! i v := by
  apply ByteArray.ext
  simp [ByteArray.set!, Array.setIfInBounds]
  split <;> simp_all

theorem resetState_set0 (s : ByteArray) (base : Nat) (v : UInt8) : resetState (s.set! base v) base = resetState s base := by
  unfold resetState; rw [set!_set!_same]

/-- A reset record is recognised by its first bit, whatever state the decoder holds. -/
theorem decodeRecord_flag (b : ByteArray) (pos : Nat) (s : ByteArray) (base : Nat) (v : UInt8) (prev : Int64)
    (out : ByteArray) (h : readBits b pos 1 = 1) :
    decodeRecord b pos (s.set! base v) base prev out = decodeRecord b pos s base prev out := by
  rw [decodeRecord_eq, decodeRecord_eq, h]
  simp only [show ((1 : UInt64) == 1) = true from rfl, ite_true, resetState_set0]

/-- A record encoded against an invalid state (byte `base` = 0) starts with bit 1. -/
theorem flag_reset (st : ByteArray) (base : Nat) (pt : ByteArray) (po : Nat) (prevTs : Int64) (b : ByteArray) (p : Nat)
    (h0 : (st.get! base == 0) = true)
    (hemb : ∀ k, k < 8 * (encodeRecord st base pt po prevTs).1.size →
      bitOf b (8 * p + k) = bitOf (encodeRecord st base pt po prevTs).1 k) :
    readBits b (8 * p) 1 = 1 := by
  rw [encodeRecord_reset _ _ _ _ _ h0] at hemb
  dsimp only at hemb
  have ok1 := wr_ok _ 1 1 w0_valid (by decide)
  have ok2 := wr64_ok _ (rd64 pt po).toInt64.toUInt64 ok1.1
  have okr := encResetCols_valid pt po base nCols 0 (resetState st base) _ _ _ ok2.1
  have hH := holds_embed b _ p _ okr.1 rfl hemb
  have E1 := Extends.trans ok2.2.1 okr.2
  have := readBits_field b (8 * p) _ _ 1 1 (by omega) w0_valid hH E1
  rw [w0_len, Nat.add_zero] at this; rw [this]; decide

/-- A device's stream with keyframes: `true` = byte 0 of the state was reset before this record. -/
def encodeStreamK (st : ByteArray) (prev : Int64) : List (ByteArray × Bool) → ByteArray × ByteArray
  | [] => (.empty, st)
  | (pt, k) :: t =>
    let r := encodeRecord (if k then st.set! 0 0 else st) 0 pt 0 prev
    let rest := encodeStreamK r.2 (rd64 pt 0).toInt64 t
    (r.1 ++ rest.1, rest.2)

def MatchesK : List (ByteArray × Bool) → List (Int64 × ByteArray) → Prop
  | [], [] => True
  | (p, _) :: ps, d :: ds => DecodesTo p d ∧ MatchesK ps ds
  | _, _ => False

/-- **C7 with keyframes.** The stream decodes back, in order and exactly, from the encoder's
    starting state, whatever keyframe resets happened in between. -/
theorem streamK_roundtrip : ∀ (pts : List (ByteArray × Bool)) (st : ByteArray) (prev : Int64) (pre post : ByteArray),
    MatchesK pts (decodeStream (pre ++ (encodeStreamK st prev pts).1 ++ post) (8 * pre.size) st prev pts.length) := by
  intro pts
  induction pts with
  | nil => intro st prev pre post; simp [decodeStream, MatchesK]
  | cons x t ih =>
    intro st prev pre post
    obtain ⟨pt, k⟩ := x
    simp only [encodeStreamK, List.length_cons, decodeStream]
    generalize hs : (if k then st.set! 0 0 else st) = st1
    generalize hr : encodeRecord st1 0 pt 0 prev = r
    have hb : pre ++ (r.1 ++ (encodeStreamK r.2 (rd64 pt 0).toInt64 t).1) ++ post =
        pre ++ r.1 ++ ((encodeStreamK r.2 (rd64 pt 0).toInt64 t).1 ++ post) := by
      simp [ByteArray.append_assoc]
    rw [hb]
    have hemb : ∀ k', k' < 8 * (encodeRecord st1 0 pt 0 prev).1.size →
        bitOf (pre ++ r.1 ++ ((encodeStreamK r.2 (rd64 pt 0).toInt64 t).1 ++ post)) (8 * pre.size + k') =
          bitOf (encodeRecord st1 0 pt 0 prev).1 k' := by
      rw [hr]; exact fun k' hk => embed_mid _ _ _ k' hk
    have hdec : decodeRecord (pre ++ r.1 ++ ((encodeStreamK r.2 (rd64 pt 0).toInt64 t).1 ++ post)) (8 * pre.size) st 0
        prev .empty = decodeRecord (pre ++ r.1 ++ ((encodeStreamK r.2 (rd64 pt 0).toInt64 t).1 ++ post)) (8 * pre.size) st1 0
        prev .empty := by
      cases k
      · simp only [Bool.false_eq_true, ite_false] at hs; rw [hs]
      · simp only [ite_true] at hs
        rw [← hs, decodeRecord_flag]
        apply flag_reset (st.set! 0 0) 0 pt 0 prev _ _ _ (by rw [hs]; exact hemb)
        have : (st.set! 0 0).get! 0 = 0 := by
          by_cases hz : 0 < st.size
          · exact get!_set!_self _ _ _ hz
          · rw [get!_eq_byteZ]; unfold Codec.byteZ
            have : ¬ 0 < (st.set! 0 0).size := by simpa using hz
            simp only [this, dite_false]
        rw [this]; rfl
    obtain ⟨l, hlen, hok, hd⟩ := record_roundtrip st1 0 pt 0 prev
      (pre ++ r.1 ++ ((encodeStreamK r.2 (rd64 pt 0).toInt64 t).1 ++ post)) pre.size .empty hemb
      (by rw [hr]; simp [ByteArray.size_append])
    rw [hdec, hd, hr]
    dsimp only
    refine ⟨⟨rfl, l, hlen, hok, rfl⟩, ?_⟩
    have := ih r.2 (rd64 pt 0).toInt64 (pre ++ r.1) post
    rw [ByteArray.size_append, Nat.mul_add] at this
    rw [show pre ++ r.1 ++ (encodeStreamK r.2 (rd64 pt 0).toInt64 t).1 ++ post =
        pre ++ r.1 ++ ((encodeStreamK r.2 (rd64 pt 0).toInt64 t).1 ++ post) by simp [ByteArray.append_assoc]] at this
    rw [Nat.mul_add]
    exact this

/-! The live server's records for one device form such a stream -/

theorem sealPage_enc (w : World) (o : Out) (d : Nat) :
    (sealPage w o d).1.enc = w.enc ∨ (sealPage w o d).1.enc = w.enc.set! (Codec.stride * d) 0 := by
  unfold sealPage
  dsimp only
  split
  · exact Or.inl rfl
  · by_cases hk : (rd32 w.omet (omStride * d + 12) &&& 2147483647) + 1 ≥ keyEvery
    · simp [hk]
    · simp [hk]

theorem appendReading_enc (v : World) (o : Out) (d : Nat) (pt : ByteArray) (now ms : UInt64) :
    (appendReading v o d pt now ms).1.enc = (encodeRecord v.enc (Codec.stride * d) pt 0 (v.lastTs d)).2 ∨
    (appendReading v o d pt now ms).1.enc = (encodeRecord v.enc (Codec.stride * d) pt 0 (v.lastTs d)).2.set! (Codec.stride * d) 0 := by
  unfold appendReading
  dsimp only
  split
  · exact sealPage_enc _ _ _
  · exact Or.inl rfl

theorem agree_other {st st' s : ByteArray} {bd be : Nat} (h : Agree st bd s) (hf : Frame st st' be)
    (hdis : bd + stride ≤ be ∨ be + stride ≤ bd) : Agree st' bd s :=
  ⟨h.1, by rw [hf.1]; exact h.2.1, fun i hi => by rw [hf.2 _ (by omega)]; exact h.2.2 i hi⟩

theorem agree_extract (st : ByteArray) (base : Nat) (h : base + stride ≤ st.size) :
    Agree st base (st.extract base (base + stride)) := by
  refine ⟨by simp; omega, h, fun i hi => ?_⟩
  rw [get!_eq, get!_eq]
  have h1 : base + i < st.size := by omega
  have h2 : i < (st.extract base (base + stride)).size := by simp; omega
  rw [getElem!_pos st (base + i) h1, getElem!_pos _ i h2]
  simp [ByteArray.getElem_extract]

theorem disj (d e : Nat) (h : e ≠ d) : Codec.stride * d + stride ≤ Codec.stride * e ∨ Codec.stride * e + stride ≤ Codec.stride * d := by
  rcases Nat.lt_or_gt_of_ne h with h | h
  · right; have := Nat.mul_le_mul_left Codec.stride (show e + 1 ≤ d by omega); rw [Nat.mul_add, Nat.mul_one] at this; exact this
  · left; have := Nat.mul_le_mul_left Codec.stride (show d + 1 ≤ e by omega); rw [Nat.mul_add, Nat.mul_one] at this; exact this

/-- One device's readings among a batch's. -/
def devPts (d : Nat) : List (Nat × ByteArray) → List ByteArray
  | [] => []
  | (e, pt) :: t => if e = d then pt :: devPts d t else devPts d t

theorem lastTs_append (v : World) (o : Out) (e : Nat) (pt : ByteArray) (now ms : UInt64) (d : Nat)
    (hsz : dmetaStride * e + dmetaStride ≤ v.dmeta.size) :
    (appendReading v o e pt now ms).1.lastTs d = if e = d then (rd64 pt 0).toInt64 else v.lastTs d := by
  unfold World.lastTs
  rw [appendReading_dmeta]
  split
  · next h => subst h; rw [rd64_set64_self _ _ _ (by rw [size_set32]; unfold dmetaStride at *; omega)]
  · next h =>
    have hsep : dmetaStride * d + 8 + 8 ≤ dmetaStride * e + 8 ∨ dmetaStride * e + 8 + 8 ≤ dmetaStride * d + 8 := by
      unfold dmetaStride; rcases Nat.lt_or_gt_of_ne h with h | h <;> omega
    rw [rd64_set64_ne _ _ _ _ hsep]
    unfold rd64
    rw [rd32_set32_ne _ _ _ _ (by unfold dmetaStride at *; rcases Nat.lt_or_gt_of_ne h with h | h <;> omega),
      rd32_set32_ne _ _ _ _ (by unfold dmetaStride at *; rcases Nat.lt_or_gt_of_ne h with h | h <;> omega)]

theorem appendReading_dmeta_size (v : World) (o : Out) (e : Nat) (pt : ByteArray) (now ms : UInt64) :
    (appendReading v o e pt now ms).1.dmeta.size = v.dmeta.size := by
  rw [appendReading_dmeta, size_set64, size_set32]

theorem appendReading_enc_size (v : World) (o : Out) (e : Nat) (pt : ByteArray) (now ms : UInt64)
    (h : Codec.stride * e + stride ≤ v.enc.size) :
    (appendReading v o e pt now ms).1.enc.size = v.enc.size := by
  have hf := (encodeRecord_frame (agree_extract v.enc _ h) pt 0 (v.lastTs e)).2.2
  rcases appendReading_enc v o e pt now ms with h1 | h1 <;> rw [h1]
  · exact hf.1
  · rw [size_setB]; exact hf.1

/-- **The live server's records for device `d` in a batch are a keyframed stream** over the
    device's own codec region `s` (with `p` = a keyframe reset is pending). -/
theorem run_device (now ms : UInt64) (d : Nat) : ∀ (rs : List (Nat × ByteArray)) (v : World) (o : Out)
    (s : ByteArray) (p : Bool),
    (∀ x ∈ rs, Codec.stride * x.1 + stride ≤ v.enc.size ∧ dmetaStride * x.1 + dmetaStride ≤ v.dmeta.size) →
    Agree v.enc (Codec.stride * d) (if p then s.set! 0 0 else s) →
    ∃ fl : List (ByteArray × Bool), fl.map Prod.fst = devPts d rs ∧ (∀ x, fl.head? = some x → x.2 = p) ∧
      devCat d (runRecs now ms v o rs) = (encodeStreamK s (v.lastTs d) fl).1 := by
  intro rs
  induction rs with
  | nil => intro v o s p _ _; exact ⟨[], rfl, by simp, by simp [runRecs, devCat, encodeStreamK]⟩
  | cons x t ih =>
    intro v o s p hsz hag
    obtain ⟨e, pt⟩ := x
    obtain ⟨hse, hsd⟩ := hsz (e, pt) (by simp)
    dsimp only at hse hsd
    have hsz' : ∀ y ∈ t, Codec.stride * y.1 + stride ≤ (appendReading v o e pt now ms).1.enc.size ∧
        dmetaStride * y.1 + dmetaStride ≤ (appendReading v o e pt now ms).1.dmeta.size := by
      intro y hy
      rw [appendReading_enc_size _ _ _ _ _ _ hse, appendReading_dmeta_size]
      exact hsz y (by simp [hy])
    simp only [runRecs, devCat, devPts]
    by_cases hed : e = d
    · subst hed
      simp only [ite_true]
      -- the record, via the frame lemma, is encoded against the region
      obtain ⟨r1, r2, r3⟩ := encodeRecord_frame hag pt 0 (v.lastTs e)
      generalize hs1 : (if p then s.set! 0 0 else s) = s1 at r1 r2 r3
      -- the region after the step, with the next pending flag
      have hnext : ∃ p' : Bool, Agree (appendReading v o e pt now ms).1.enc (Codec.stride * e)
          (if p' then (encodeRecord s1 0 pt 0 (v.lastTs e)).2.set! 0 0 else (encodeRecord s1 0 pt 0 (v.lastTs e)).2) := by
        rcases appendReading_enc v o e pt now ms with h1 | h1
        · exact ⟨false, by rw [h1]; exact r2⟩
        · refine ⟨true, ?_⟩
          rw [h1]
          have := (agree_set r2 0 (by rw [stride_eq]; omega) 0).1
          rw [Nat.add_zero] at this
          exact this
      obtain ⟨p', hag'⟩ := hnext
      obtain ⟨fl, h1, h2, h3⟩ := ih (appendReading v o e pt now ms).1 (appendReading v o e pt now ms).2
        (encodeRecord s1 0 pt 0 (v.lastTs e)).2 p' hsz' hag'
      refine ⟨(pt, p) :: fl, by simp [h1], by simp, ?_⟩
      rw [h3, lastTs_append _ _ _ _ _ _ _ hsd]
      simp only [ite_true, encodeStreamK, r1, hs1]
    · simp only [hed, ite_false, ByteArray.empty_append]
      have hf := (encodeRecord_frame (agree_extract v.enc _ hse) pt 0 (v.lastTs e)).2.2
      have hag' : Agree (appendReading v o e pt now ms).1.enc (Codec.stride * d) (if p then s.set! 0 0 else s) := by
        rcases appendReading_enc v o e pt now ms with h1 | h1 <;> rw [h1]
        · exact agree_other hag hf (disj d e hed)
        · have hf2 : Frame v.enc ((encodeRecord v.enc (Codec.stride * e) pt 0 (v.lastTs e)).2.set! (Codec.stride * e) 0)
              (Codec.stride * e) := by
            refine hf.trans ⟨size_setB _ _ _, fun i hi => get!_set!_ne _ _ _ _ (by
              have hs := stride_eq; revert hi; generalize Codec.stride * e = B; intro hi; omega)⟩
          exact agree_other hag hf2 (disj d e hed)
      obtain ⟨fl, h1, h2, h3⟩ := ih _ _ s p hsz' hag'
      refine ⟨fl, h1, h2, ?_⟩
      rw [h3, lastTs_append _ _ _ _ _ _ _ hsd]
      simp [hed]

/-- **W4, crash-free, end to end at the byte-stream level.** Take a batch of accepted readings
    and a device `d` whose open page is empty at the start (its last page was sealed, or it is
    new), whose codec region is `s` (with a keyframe reset pending if `p`). Then the device's
    bytes after the batch, i.e. the pages sealed for it followed by its open page, decode from
    `s` to exactly its readings of the batch, in order, each bit-exact (`DecodesTo`). -/
theorem batch_readback (now ms : UInt64) (rs : List (Nat × ByteArray)) (v : World) (o : Out) (d : Nat)
    (s : ByteArray) (p : Bool)
    (hsz : ∀ x ∈ rs, Codec.stride * x.1 + stride ≤ v.enc.size ∧ dmetaStride * x.1 + dmetaStride ≤ v.dmeta.size)
    (hops : ∀ x ∈ rs, x.1 < v.opens.size)
    (hag : Agree v.enc (Codec.stride * d) (if p then s.set! 0 0 else s)) (hopen : v.opens[d]! = .empty) :
    ∃ fl : List (ByteArray × Bool), fl.map Prod.fst = devPts d rs ∧
      MatchesK fl (decodeStream (devCat d (runSeals now ms v o rs) ++ (liveRun v o now ms rs).1.opens[d]!) 0 s
        (v.lastTs d) fl.length) := by
  obtain ⟨_, _, hst⟩ := storage_run now ms rs v o hops
  obtain ⟨fl, h1, _, h3⟩ := run_device now ms d rs v o s p hsz hag
  refine ⟨fl, h1, ?_⟩
  rw [hst d, hopen, ByteArray.empty_append, h3]
  have := streamK_roundtrip fl s (v.lastTs d) .empty .empty
  simp only [ByteArray.empty_append, ByteArray.append_empty, ByteArray.size_empty, Nat.mul_zero] at this
  exact this

/-! Starting the decoder from `emptyState`: unused state bytes -/

/-- Bytes of a region that the codec reads or writes: byte 0 (valid flag) and bytes 0..8 of each
    12-byte column slot. -/
def Used (i : Nat) : Prop := i = 0 ∨ (8 ≤ i ∧ (i - 8) % 12 < 9 ∧ i < stride)

/-- Unused bytes of a region are zero. -/
def UnusedZero (s : ByteArray) : Prop := s.size = stride ∧ ∀ i, i < stride → ¬ Used i → s.get! i = 0

theorem ba_ext (a b : ByteArray) (hs : a.size = b.size) (h : ∀ i, i < a.size → a.get! i = b.get! i) : a = b := by
  apply ByteArray.ext
  apply Array.ext
  · exact hs
  · intro i h1 h2
    have h1' : i < a.size := h1
    have h2' : i < b.size := by omega
    have := h i h1'
    rw [get!_eq, get!_eq, getElem!_pos a i h1', getElem!_pos b i h2'] at this
    exact this

theorem set32_same_in (s t : ByteArray) (o i : Nat) (v : UInt32) (hs : o + 4 ≤ s.size) (ht : o + 4 ≤ t.size)
    (hi : o ≤ i ∧ i < o + 4) : (set32 s o v).get! i = (set32 t o v).get! i := by
  unfold set32
  have hs1 : ∀ (x : ByteArray) (j : Nat) (u : UInt8), (x.set! j u).size = x.size := fun x j u => size_setB x j u
  rcases (show i = o ∨ i = o + 1 ∨ i = o + 2 ∨ i = o + 3 by omega) with rfl | rfl | rfl | rfl
  · rw [get!_set!_ne _ _ _ _ (by omega), get!_set!_ne _ _ _ _ (by omega), get!_set!_ne _ _ _ _ (by omega),
      get!_set!_self _ _ _ (by omega), get!_set!_ne _ _ _ _ (by omega), get!_set!_ne _ _ _ _ (by omega),
      get!_set!_ne _ _ _ _ (by omega), get!_set!_self _ _ _ (by omega)]
  · rw [get!_set!_ne _ _ _ _ (by omega), get!_set!_ne _ _ _ _ (by omega), get!_set!_self _ _ _ (by simp [hs1]; omega),
      get!_set!_ne _ _ _ _ (by omega), get!_set!_ne _ _ _ _ (by omega), get!_set!_self _ _ _ (by simp [hs1]; omega)]
  · rw [get!_set!_ne _ _ _ _ (by omega), get!_set!_self _ _ _ (by simp [hs1]; omega),
      get!_set!_ne _ _ _ _ (by omega), get!_set!_self _ _ _ (by simp [hs1]; omega)]
  · rw [get!_set!_self _ _ _ (by simp [hs1]; omega), get!_set!_self _ _ _ (by simp [hs1]; omega)]

theorem get!_set32_out (s : ByteArray) (o i : Nat) (v : UInt32) (hi : i < o ∨ o + 4 ≤ i) :
    (set32 s o v).get! i = s.get! i := get!_set32_ne s o i v hi

/-- One column reset: bytes `[o, o+9)` no longer depend on the input. -/
def colReset (s : ByteArray) (o : Nat) : ByteArray := (set32 (set32 s o 0) (o + 4) initA).set! (o + 8) eNone

theorem colReset_in (s t : ByteArray) (o i : Nat) (hs : o + 12 ≤ s.size) (ht : o + 12 ≤ t.size)
    (h1 : o ≤ i) (h2 : i < o + 9) : (colReset s o).get! i = (colReset t o).get! i := by
  unfold colReset
  have hs1 : (set32 (set32 s o 0) (o + 4) initA).size = s.size := by rw [size_set32, size_set32]
  have ht1 : (set32 (set32 t o 0) (o + 4) initA).size = t.size := by rw [size_set32, size_set32]
  by_cases h8 : i = o + 8
  · subst h8
    rw [get!_set!_self _ _ _ (by omega), get!_set!_self _ _ _ (by omega)]
  · rw [get!_set!_ne _ _ _ _ (by omega), get!_set!_ne _ _ _ _ (by omega)]
    by_cases h4 : i < o + 4
    · rw [get!_set32_out (set32 s o 0) (o + 4) i initA (Or.inl h4),
        get!_set32_out (set32 t o 0) (o + 4) i initA (Or.inl h4)]
      exact set32_same_in s t o i 0 (by omega) (by omega) ⟨h1, h4⟩
    · have hs2 : (set32 s o 0).size = s.size := size_set32 _ _ _
      have ht2 : (set32 t o 0).size = t.size := size_set32 _ _ _
      exact set32_same_in (set32 s o 0) (set32 t o 0) (o + 4) i initA (by omega) (by omega) ⟨by omega, by omega⟩

theorem colReset_out (s : ByteArray) (o i : Nat) (h : i < o ∨ o + 9 ≤ i) : (colReset s o).get! i = s.get! i := by
  unfold colReset
  rw [get!_set!_ne _ _ _ _ (by omega), get!_set32_out _ _ _ _ (by omega), get!_set32_out _ _ _ _ (by omega)]

theorem colReset_size (s : ByteArray) (o : Nat) : (colReset s o).size = s.size := by
  unfold colReset; rw [size_setB, size_set32, size_set32]

theorem resetCols_eq : ∀ fuel c (s t : ByteArray), nCols ≤ c + fuel → s.size = stride → t.size = stride →
    (∀ i, s.get! i ≠ t.get! i → 8 + 12 * c ≤ i ∧ (i - 8) % 12 < 9 ∧ i < stride) →
    resetCols s 0 c fuel = resetCols t 0 c fuel := by
  have hst : stride = 776 := stride_eq
  have hnc : nCols = 64 := nCols_eq
  intro fuel
  induction fuel with
  | zero =>
    intro c s t hf hs ht hd
    unfold resetCols
    apply ba_ext _ _ (by rw [hs, ht])
    intro i hi
    refine Classical.byContradiction fun hne => ?_
    have := hd i hne
    omega
  | succ f ih =>
    intro c s t hf hs ht hd
    unfold resetCols
    split
    · next hc =>
      have hco : colOff 0 c = 8 + 12 * c := by unfold colOff; omega
      show resetCols (colReset s (colOff 0 c)) 0 (c+1) f = resetCols (colReset t (colOff 0 c)) 0 (c+1) f
      rw [hco]
      apply ih (c + 1) _ _ (by omega) (by rw [colReset_size]; exact hs) (by rw [colReset_size]; exact ht)
      intro i hne
      by_cases hin : 8 + 12 * c ≤ i ∧ i < 8 + 12 * c + 9
      · exact absurd (colReset_in s t _ i (by omega) (by omega) hin.1 hin.2) hne
      · rw [colReset_out _ _ _ (by omega), colReset_out _ _ _ (by omega)] at hne
        have := hd i hne
        omega
    · next hc =>
      apply ba_ext _ _ (by rw [hs, ht])
      intro i hi
      refine Classical.byContradiction fun hne => ?_
      have := hd i hne
      omega

/-- `resetState` forgets everything but the unused bytes. -/
theorem resetState_unused (s t : ByteArray) (hs : UnusedZero s) (ht : UnusedZero t) : resetState s 0 = resetState t 0 := by
  unfold resetState
  apply resetCols_eq nCols 0 _ _ (by omega) (by rw [size_setB]; exact hs.1) (by rw [size_setB]; exact ht.1)
  intro i hne
  have hst : stride = 776 := stride_eq
  by_cases h0 : i = 0
  · subst h0; exfalso; apply hne
    rw [get!_set!_self _ _ _ (by rw [hs.1]; omega), get!_set!_self _ _ _ (by rw [ht.1]; omega)]
  · rw [get!_set!_ne _ _ _ _ (Ne.symm h0), get!_set!_ne _ _ _ _ (Ne.symm h0)] at hne
    by_cases hi : i < stride
    · by_cases hu : Used i
      · rcases hu with h | h
        · exact absurd h h0
        · exact ⟨by omega, h.2.1, h.2.2⟩
      · exact absurd (by rw [hs.2 i hi hu, ht.2 i hi hu]) hne
    · exfalso; apply hne
      rw [get!_eq_byteZ, get!_eq_byteZ]; unfold Codec.byteZ
      rw [dite_eq_right_of_eq_false (eq_false (by rw [hs.1]; exact hi)), dite_eq_right_of_eq_false (eq_false (by rw [ht.1]; exact hi))]

theorem emptyState_unused : UnusedZero emptyState := by
  refine ⟨by unfold emptyState; show (Array.replicate stride (0 : UInt8)).size = stride; simp, fun i hi _ => ?_⟩
  rw [get!_eq_byteZ]; unfold Codec.byteZ emptyState
  have h' : i < (ByteArray.mk (Array.replicate stride (0 : UInt8))).size := by
    show i < (Array.replicate stride (0 : UInt8)).size; simp; exact hi
  rw [dite_eq_left_of_eq_true (eq_true h')]
  show (Array.replicate stride (0 : UInt8))[i]'(by simpa using hi) = 0
  simp

/-- A reset record decodes the same from `emptyState` as from any state whose unused bytes are zero. -/
theorem decodeRecord_from_empty (b : ByteArray) (pos : Nat) (s : ByteArray) (prev : Int64) (out : ByteArray)
    (hs : UnusedZero s) (h : readBits b pos 1 = 1) :
    decodeRecord b pos emptyState 0 prev out = decodeRecord b pos s 0 prev out := by
  rw [decodeRecord_eq, decodeRecord_eq, h]
  simp only [show ((1 : UInt64) == 1) = true from rfl, ite_true, resetState_unused emptyState s emptyState_unused hs]

/-- The query decoder (`decodePage`, as used by `/readings`) over a keyframed device stream emits
    exactly the readings in `[lo, hi]`, rendered (`renderAll`) from the bit-exact decodes. -/
theorem decodePage_streamK : ∀ (pts : List (ByteArray × Bool)) (pre : ByteArray) (st : ByteArray) (prev : Int64)
    (lo hi : Int) (lim : Nat) (q : QState) (fuel : Nat),
    (∀ x ∈ pts, lo ≤ (rd64 x.1 0).toInt64.toInt ∧ (rd64 x.1 0).toInt64.toInt ≤ hi) →
    q.cnt + pts.length < lim → q.done = false → q.st = st → q.prev = prev → pts.length ≤ fuel →
    (decodePage (pre ++ (encodeStreamK st prev pts).1) lo hi lim q (8 * pre.size) fuel).body =
      renderAll q.body q.cnt (decodeStream (pre ++ (encodeStreamK st prev pts).1) (8 * pre.size) st prev pts.length) := by
  intro pts
  induction pts with
  | nil =>
    intro pre st prev lo hi lim q fuel _ _ hd _ _ _
    simp only [encodeStreamK, decodeStream, renderAll]
    cases fuel with
    | zero => rfl
    | succ f =>
      unfold decodePage
      have : 8 * pre.size + 8 > 8 * (pre ++ ByteArray.empty).size := by simp
      simp [this, hd, decodeStream, renderAll]
  | cons x t ih =>
    intro pre st prev lo hi lim q fuel hr hlim hd hst hpv hf
    obtain ⟨pt, k⟩ := x
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    simp only [encodeStreamK, List.length_cons, decodeStream]
    generalize hs1 : (if k then st.set! 0 0 else st) = st1
    generalize hr0 : encodeRecord st1 0 pt 0 prev = r
    have hpos := encodeRecord_size_pos st1 0 pt 0 prev
    rw [hr0] at hpos
    generalize hR : (encodeStreamK r.2 (rd64 pt 0).toInt64 t).1 = R
    have hb : pre ++ (r.1 ++ R) = pre ++ r.1 ++ R := by simp [ByteArray.append_assoc]
    rw [hb]
    have hemb : ∀ k', k' < 8 * (encodeRecord st1 0 pt 0 prev).1.size →
        bitOf (pre ++ r.1 ++ R) (8 * pre.size + k') = bitOf (encodeRecord st1 0 pt 0 prev).1 k' := by
      rw [hr0]; exact fun k' hk => embed_mid _ _ _ k' hk
    have hdec1 := record_rt st1 0 pt 0 prev (pre ++ r.1 ++ R) pre.size .empty hemb
      (by rw [hr0]; simp [ByteArray.size_append])
    have hsw : ∀ out, decodeRecord (pre ++ r.1 ++ R) (8 * pre.size) st 0 prev out =
        decodeRecord (pre ++ r.1 ++ R) (8 * pre.size) st1 0 prev out := by
      intro out
      cases k
      · simp only [Bool.false_eq_true, ite_false] at hs1; rw [hs1]
      · simp only [ite_true] at hs1
        rw [← hs1, decodeRecord_flag]
        apply flag_reset (st.set! 0 0) 0 pt 0 prev _ _ _ (by rw [hs1]; exact hemb)
        have : (st.set! 0 0).get! 0 = 0 := by
          by_cases hz : 0 < st.size
          · exact get!_set!_self _ _ _ hz
          · rw [get!_eq_byteZ]; unfold Codec.byteZ
            have : ¬ 0 < (st.set! 0 0).size := by simpa using hz
            simp only [this, dite_false]
        rw [this]; rfl
    have hdec : decodeRecord (pre ++ r.1 ++ R) (8 * pre.size) st 0 prev .empty = _ := (hsw _).trans hdec1
    rw [hr0] at hdec
    rw [hdec]
    dsimp only
    unfold decodePage
    have c1 : ¬ (8 * pre.size + 8 > 8 * (pre ++ r.1 ++ R).size) := by
      simp [ByteArray.size_append]; omega
    simp only [hd, Bool.false_or, c1, Bool.false_eq_true, ite_false]
    rw [extract_zero_zero, hst, hpv, hdec]
    dsimp only
    have hin := hr (pt, k) (by simp)
    have c2 : ¬ ((rd64 pt 0).toInt64.toInt > hi) := by dsimp only at hin; omega
    have c3 : (rd64 pt 0).toInt64.toInt ≥ lo := hin.1
    simp only [c2, c3, ite_false, ite_true, renderAll]
    have := ih (pre ++ r.1) r.2 (rd64 pt 0).toInt64 lo hi lim
      { q with body := pushDecoded (if q.cnt > 0 then q.body.push 44 else q.body)
                        (encOutRecord st1 0 pt 0 ByteArray.empty) 0,
               cnt := q.cnt + 1, st := r.2, prev := (rd64 pt 0).toInt64,
               scratch := encOutRecord st1 0 pt 0 ByteArray.empty,
               done := decide (q.cnt + 1 ≥ lim) } f
      (fun p hp => hr p (by simp [hp])) (by simp at hlim ⊢; omega) (by simp at hlim ⊢; omega) rfl rfl (by simp at hf; omega)
    rw [ByteArray.size_append, Nat.mul_add, hR] at this
    rw [Nat.mul_add]
    exact this

/-- **R2 (live part).** After a batch, each device's `lastTs` is the timestamp of its last reading
    in the batch, or unchanged if it had none. -/
theorem run_lastTs (now ms : UInt64) (d : Nat) : ∀ (rs : List (Nat × ByteArray)) (v : World) (o : Out),
    (∀ x ∈ rs, dmetaStride * x.1 + dmetaStride ≤ v.dmeta.size) →
    (liveRun v o now ms rs).1.lastTs d =
      ((devPts d rs).getLast?.map (fun pt => (rd64 pt 0).toInt64)).getD (v.lastTs d) := by
  intro rs
  induction rs with
  | nil => intro v o _; rfl
  | cons x t ih =>
    intro v o hsz
    obtain ⟨e, pt⟩ := x
    have hsd := hsz (e, pt) (by simp)
    dsimp only at hsd
    simp only [liveRun]
    rw [ih _ _ (fun y hy => by rw [appendReading_dmeta_size]; exact hsz y (by simp [hy])),
      lastTs_append _ _ _ _ _ _ _ hsd]
    simp only [devPts]
    by_cases hed : e = d
    · subst hed
      simp only [ite_true]
      cases h : (devPts e t).getLast? with
      | none =>
        rw [List.getLast?_eq_none_iff] at h
        simp [h]
      | some l =>
        have hne : devPts e t ≠ [] := by intro h0; rw [h0] at h; simp at h
        simp [List.getLast?_cons, h]
    · simp [hed]

end Ledger.Proofs
