import Proofs.Recovery
/-! # W4 (crash-free, storage side): no accepted record is lost, duplicated or reordered

`appendReading` appends a reading's record to its device's open page; `sealPage` moves a whole
open page, unchanged, to the batch's `pages.dat` bytes and empties it. So for every device, the
pages sealed for it (in order) followed by its open page are exactly its records (in order).
`storage_run` states this for a batch of accepted readings; with `stream_roundtrip` (C7) and
`decodePage_stream` (Q1, page level) it says what queries decode from those bytes. -/
set_option linter.unusedSimpArgs false

namespace Ledger.Proofs
open Ledger

theorem getElem!_modify_self (A : Array ByteArray) (d : Nat) (f : ByteArray → ByteArray) (h : d < A.size) :
    (A.modify d f)[d]! = f A[d]! := by
  rw [getElem!_pos (A.modify d f) d (by simpa using h), getElem!_pos A d h, Array.getElem_modify_self]

theorem getElem!_modify_ne (A : Array ByteArray) (d e : Nat) (f : ByteArray → ByteArray) (h : d ≠ e) :
    (A.modify d f)[e]! = A[e]! := by
  by_cases he : e < A.size
  · rw [getElem!_pos (A.modify d f) e (by simpa using he), getElem!_pos A e he, Array.getElem_modify_of_ne h]
  · rw [getElem!_neg (A.modify d f) e (by simpa using he), getElem!_neg A e he]

theorem sealPage_store (w : World) (o : Out) (d : Nat) :
    ((sealPage w o d).2.pages = o.pages ∧ (sealPage w o d).1.opens = w.opens) ∨
      ((sealPage w o d).2.pages = o.pages ++ w.opens[d]! ∧
        (sealPage w o d).1.opens = w.opens.set! d (.emptyWithCapacity 4400)) := by
  unfold sealPage
  dsimp only
  split
  · exact Or.inl ⟨rfl, rfl⟩
  · refine Or.inr ⟨?_, rfl⟩
    simp only [pushSlice_all]

theorem appendReading_store (v : World) (o : Out) (d : Nat) (pt : ByteArray) (now ms : UInt64) :
    let O := v.opens.modify d (fun p => p ++ (Codec.encodeRecord v.enc (Codec.stride * d) pt 0 (v.lastTs d)).1)
    ((appendReading v o d pt now ms).2.pages = o.pages ∧ (appendReading v o d pt now ms).1.opens = O) ∨
      ((appendReading v o d pt now ms).2.pages = o.pages ++ O[d]! ∧
        (appendReading v o d pt now ms).1.opens = O.set! d (.emptyWithCapacity 4400)) := by
  intro O
  have hO : O = v.opens.modify d (fun p => pushSlice p (Codec.encodeRecord v.enc (Codec.stride * d) pt 0 (v.lastTs d)).1 0
      (Codec.encodeRecord v.enc (Codec.stride * d) pt 0 (v.lastTs d)).1.size) := by
    simp only [O, pushSlice_all]
  rw [hO]
  unfold appendReading
  dsimp only
  split
  · exact sealPage_store _ _ _
  · exact Or.inl ⟨rfl, rfl⟩

/-- The bytes `appendReading` added to the batch's page output (empty if it sealed nothing). -/
def sealedBy (v : World) (o : Out) (d : Nat) (pt : ByteArray) (now ms : UInt64) : ByteArray :=
  (appendReading v o d pt now ms).2.pages.extract o.pages.size (appendReading v o d pt now ms).2.pages.size

theorem appendReading_step (v : World) (o : Out) (d : Nat) (pt : ByteArray) (now ms : UInt64) (hd : d < v.opens.size) :
    (appendReading v o d pt now ms).2.pages = o.pages ++ sealedBy v o d pt now ms ∧
    (appendReading v o d pt now ms).1.opens.size = v.opens.size ∧
    sealedBy v o d pt now ms ++ (appendReading v o d pt now ms).1.opens[d]! =
      v.opens[d]! ++ (Codec.encodeRecord v.enc (Codec.stride * d) pt 0 (v.lastTs d)).1 ∧
    (∀ e, e ≠ d → (appendReading v o d pt now ms).1.opens[e]! = v.opens[e]!) := by
  have hs := appendReading_store v o d pt now ms
  dsimp only at hs
  unfold sealedBy
  generalize (Codec.encodeRecord v.enc (Codec.stride * d) pt 0 (v.lastTs d)).1 = rec at hs ⊢
  rcases hs with ⟨hp, ho⟩ | ⟨hp, ho⟩
  · rw [hp, ho, ByteArray.extract_same]
    refine ⟨by simp, by simp, ?_, fun e he => getElem!_modify_ne _ _ _ _ (Ne.symm he)⟩
    rw [getElem!_modify_self _ _ _ hd]; simp
  · rw [hp, ho]
    have hx : (o.pages ++ (v.opens.modify d fun p => p ++ rec)[d]!).extract o.pages.size
        (o.pages ++ (v.opens.modify d fun p => p ++ rec)[d]!).size = (v.opens.modify d fun p => p ++ rec)[d]! := by
      rw [ByteArray.extract_append_eq_right rfl (by simp [ByteArray.size_append])]
    rw [hx]
    refine ⟨rfl, by simp, ?_, fun e he => ?_⟩
    · rw [Array.getElem!_set!_self _ _ _ (by simpa using hd), getElem!_modify_self _ _ _ hd]
      show v.opens[d]! ++ rec ++ ByteArray.empty = _
      simp
    · rw [Array.getElem!_set!_ne _ _ _ _ (Ne.symm he), getElem!_modify_ne _ _ _ _ (Ne.symm he)]

/-- Per step: the device and its record, and the device and what was sealed. -/
def runRecs (now ms : UInt64) : World → Out → List (Nat × ByteArray) → List (Nat × ByteArray)
  | _, _, [] => []
  | v, o, (d, pt) :: t => (d, (Codec.encodeRecord v.enc (Codec.stride * d) pt 0 (v.lastTs d)).1) ::
      runRecs now ms (appendReading v o d pt now ms).1 (appendReading v o d pt now ms).2 t

def runSeals (now ms : UInt64) : World → Out → List (Nat × ByteArray) → List (Nat × ByteArray)
  | _, _, [] => []
  | v, o, (d, pt) :: t => (d, sealedBy v o d pt now ms) ::
      runSeals now ms (appendReading v o d pt now ms).1 (appendReading v o d pt now ms).2 t

/-- Concatenation of the bytes tagged with device `e`, in order. -/
def devCat (e : Nat) : List (Nat × ByteArray) → ByteArray
  | [] => .empty
  | (d, b) :: t => (if d = e then b else .empty) ++ devCat e t

/-- Concatenation of all bytes, in order. -/
def allCat : List (Nat × ByteArray) → ByteArray
  | [] => .empty
  | (_, b) :: t => b ++ allCat t

/-- **W4 (crash-free, storage).** For a batch of readings for registered devices (`d` within the
    open-page table), the batch's `pages.dat` output is the sealed pages in order, and for every
    device, the pages sealed for it followed by its open page are its open page before the batch
    followed by the batch's records for it, in order: nothing is lost, duplicated or reordered. -/
theorem storage_run (now ms : UInt64) : ∀ (rs : List (Nat × ByteArray)) (v : World) (o : Out),
    (∀ x ∈ rs, x.1 < v.opens.size) →
    (liveRun v o now ms rs).2.pages = o.pages ++ allCat (runSeals now ms v o rs) ∧
    (liveRun v o now ms rs).1.opens.size = v.opens.size ∧
    ∀ e, devCat e (runSeals now ms v o rs) ++ (liveRun v o now ms rs).1.opens[e]! =
      v.opens[e]! ++ devCat e (runRecs now ms v o rs) := by
  intro rs
  induction rs with
  | nil => intro v o _; simp [liveRun, runSeals, runRecs, allCat, devCat]
  | cons x t ih =>
    intro v o hall
    obtain ⟨d, pt⟩ := x
    have hd : d < v.opens.size := hall (d, pt) (by simp)
    obtain ⟨hp, hsz, hdd, hne⟩ := appendReading_step v o d pt now ms hd
    obtain ⟨ip, isz, idev⟩ := ih (appendReading v o d pt now ms).1 (appendReading v o d pt now ms).2
      (fun y hy => by rw [hsz]; exact hall y (by simp [hy]))
    simp only [liveRun, runSeals, runRecs, allCat, devCat]
    refine ⟨by rw [ip, hp, ByteArray.append_assoc], by rw [isz, hsz], fun e => ?_⟩
    rw [ByteArray.append_assoc, idev e, ← ByteArray.append_assoc, ← ByteArray.append_assoc]
    congr 1
    by_cases he : d = e
    · subst he; simp only [ite_true]; exact hdd
    · simp only [he, ite_false, ByteArray.empty_append, ByteArray.append_empty]
      exact hne e (Ne.symm he)

end Ledger.Proofs
