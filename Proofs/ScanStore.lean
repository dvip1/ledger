import Proofs.Query
/-! # `scan`'s seals folded into the storage theorem

`storage_full` generalises `storage_run` to a run that interleaves readings with `scan` ticks
(age and quiet seals, segment bumps). Seals are existential: whatever `scan` seals goes to
`pages.dat` in order and leaves the device's open page empty, so per device the sealed bytes
followed by the open page are still the open page before the run followed by the run's records. -/
set_option linter.unusedSimpArgs false

namespace Ledger.Proofs
open Ledger

theorem allCat_append (A B : List (Nat × ByteArray)) : allCat (A ++ B) = allCat A ++ allCat B := by
  induction A with
  | nil => simp [allCat]
  | cons x t ih => obtain ⟨d, b⟩ := x; simp [allCat, ih, ByteArray.append_assoc]

theorem devCat_append (e : Nat) (A B : List (Nat × ByteArray)) : devCat e (A ++ B) = devCat e A ++ devCat e B := by
  induction A with
  | nil => simp [devCat]
  | cons x t ih => obtain ⟨d, b⟩ := x; simp [devCat, ih, ByteArray.append_assoc]

/-- What a step did to the store: sealed `S` (in order), kept the number of open pages, and per
    device sealed bytes ++ open page after = open page before. -/
def SealsOnly (w w' : World) (o o' : Out) : Prop :=
  ∃ S : List (Nat × ByteArray), o'.pages = o.pages ++ allCat S ∧ w'.opens.size = w.opens.size ∧
    ∀ e, devCat e S ++ w'.opens[e]! = w.opens[e]!

theorem SealsOnly.refl (w : World) (o : Out) : SealsOnly w w o o :=
  ⟨[], by simp [allCat], rfl, fun e => by simp [devCat]⟩

theorem SealsOnly.trans {w1 w2 w3 : World} {o1 o2 o3 : Out} (h1 : SealsOnly w1 w2 o1 o2) (h2 : SealsOnly w2 w3 o2 o3) :
    SealsOnly w1 w3 o1 o3 := by
  obtain ⟨S1, p1, s1, d1⟩ := h1
  obtain ⟨S2, p2, s2, d2⟩ := h2
  refine ⟨S1 ++ S2, by rw [p2, p1, allCat_append, ByteArray.append_assoc], by rw [s2, s1], fun e => ?_⟩
  rw [devCat_append, ByteArray.append_assoc, d2 e, d1 e]

theorem sealPage_sealsOnly (w : World) (o : Out) (d : Nat) : SealsOnly w (sealPage w o d).1 o (sealPage w o d).2 := by
  rcases sealPage_store w o d with ⟨hp, ho⟩ | ⟨hp, ho⟩
  · exact ⟨[], by rw [hp]; simp [allCat], by rw [ho], fun e => by rw [ho]; simp [devCat]⟩
  · refine ⟨[(d, w.opens[d]!)], by rw [hp]; simp [allCat], by rw [ho]; simp, fun e => ?_⟩
    rw [ho]
    simp only [devCat, ByteArray.append_empty]
    by_cases he : d = e
    · subst he
      simp only [ite_true]
      by_cases hd : d < w.opens.size
      · rw [Array.getElem!_set!_self _ _ _ hd]; show w.opens[d]! ++ ByteArray.empty = _; simp
      · have hs : w.opens.set! d (.emptyWithCapacity 4400) = w.opens := by
          simp [Array.set!, Array.setIfInBounds, hd]
        rw [hs, getElem!_neg w.opens d hd]; rfl
    · simp only [he, ite_false, ByteArray.empty_append]
      exact Array.getElem!_set!_ne _ _ _ _ he

theorem sealWhere_sealsOnly (now : UInt64) (all : Bool) : ∀ (fuel : Nat) (w : World) (o : Out) (d : Nat),
    SealsOnly w (sealWhere w o now all d fuel).1 o (sealWhere w o now all d fuel).2 := by
  intro fuel
  induction fuel with
  | zero => intro w o d; exact SealsOnly.refl w o
  | succ f ih =>
    intro w o d
    unfold sealWhere
    split
    · dsimp only
      split
      · exact (sealPage_sealsOnly w o d).trans (ih _ _ _)
      · exact ih w o (d + 1)
    · exact SealsOnly.refl w o

theorem bumpSeg_opens (w : World) (q : Bool) : (bumpSeg w q).opens = w.opens := by
  unfold bumpSeg; split <;> rfl

theorem raiseLow_opens (w : World) : (raiseLow w).opens = w.opens := by
  unfold raiseLow; dsimp only; split <;> rfl

set_option maxRecDepth 10000 in
theorem scan_sealsOnly (w : World) (o : Out) (now ms : UInt64) : SealsOnly w (scan w o now ms).1 o (scan w o now ms).2 := by
  unfold scan
  split
  · exact SealsOnly.refl w o
  · dsimp only
    have := sealWhere_sealsOnly now (decide (ms - w.lastDataMs ≥ quietMs)) (({ w with nextScanMs := ms + 1000 } : World).nDevs)
      { w with nextScanMs := ms + 1000 } o 0
    generalize sealWhere _ _ _ _ _ _ = r at this
    obtain ⟨S, p, s, d⟩ := this
    exact ⟨S, p, by rw [raiseLow_opens, bumpSeg_opens]; exact s, fun e => by rw [raiseLow_opens, bumpSeg_opens]; exact d e⟩

/-- A step of the server loop: an accepted reading, or a `scan` tick. -/
inductive Step where
  | rd (d : Nat) (pt : ByteArray) (now ms : UInt64)
  | tick (now ms : UInt64)

def stepW (v : World) (o : Out) : Step → World × Out
  | .rd d pt now ms => appendReading v o d pt now ms
  | .tick now ms => scan v o now ms

def fullRun (v : World) (o : Out) : List Step → World × Out
  | [] => (v, o)
  | s :: t => fullRun (stepW v o s).1 (stepW v o s).2 t

/-- The records a run appended, tagged by device. -/
def fullRecs (v : World) (o : Out) : List Step → List (Nat × ByteArray)
  | [] => []
  | .rd d pt now ms :: t => (d, (Codec.encodeRecord v.enc (Codec.stride * d) pt 0 (v.lastTs d)).1) ::
      fullRecs (appendReading v o d pt now ms).1 (appendReading v o d pt now ms).2 t
  | .tick now ms :: t => fullRecs (scan v o now ms).1 (scan v o now ms).2 t

def Step.devLt (n : Nat) : Step → Prop
  | .rd d _ _ _ => d < n
  | .tick _ _ => True

/-- **W4 storage side, with `scan`.** Over any interleaving of accepted readings and scan ticks,
    `pages.dat` output = the sealed pages in order, and per device the sealed bytes followed by its
    open page = its open page before the run followed by the run's records for it, in order. -/
theorem storage_full : ∀ (steps : List Step) (v : World) (o : Out), (∀ s ∈ steps, s.devLt v.opens.size) →
    ∃ S : List (Nat × ByteArray), (fullRun v o steps).2.pages = o.pages ++ allCat S ∧
      (fullRun v o steps).1.opens.size = v.opens.size ∧
      ∀ e, devCat e S ++ (fullRun v o steps).1.opens[e]! = v.opens[e]! ++ devCat e (fullRecs v o steps) := by
  intro steps
  induction steps with
  | nil => intro v o _; exact ⟨[], by simp [fullRun, allCat], rfl, fun e => by simp [fullRun, fullRecs, devCat]⟩
  | cons s t ih =>
    intro v o hall
    cases s with
    | tick now ms =>
      obtain ⟨S1, p1, s1, d1⟩ := scan_sealsOnly v o now ms
      obtain ⟨S2, p2, s2, d2⟩ := ih (scan v o now ms).1 (scan v o now ms).2
        (fun y hy => by rw [s1]; exact hall y (by simp [hy]))
      refine ⟨S1 ++ S2, ?_, ?_, fun e => ?_⟩
      · simp only [fullRun, stepW]; rw [p2, p1, allCat_append, ByteArray.append_assoc]
      · simp only [fullRun, stepW]; rw [s2, s1]
      · simp only [fullRun, stepW, fullRecs]
        rw [devCat_append, ByteArray.append_assoc, d2 e, ← ByteArray.append_assoc, d1 e]
    | rd d pt now ms =>
      have hd : d < v.opens.size := hall (.rd d pt now ms) (by simp)
      obtain ⟨hp, hsz, hdd, hne⟩ := appendReading_step v o d pt now ms hd
      obtain ⟨S2, p2, s2, d2⟩ := ih (appendReading v o d pt now ms).1 (appendReading v o d pt now ms).2
        (fun y hy => by rw [hsz]; exact hall y (by simp [hy]))
      refine ⟨(d, sealedBy v o d pt now ms) :: S2, ?_, ?_, fun e => ?_⟩
      · simp only [fullRun, stepW, allCat]; rw [p2, hp, ByteArray.append_assoc]
      · simp only [fullRun, stepW]; rw [s2, hsz]
      · simp only [fullRun, stepW, fullRecs, devCat]
        rw [ByteArray.append_assoc, d2 e, ← ByteArray.append_assoc, ← ByteArray.append_assoc]
        congr 1
        by_cases he : d = e
        · subst he; simp only [ite_true]; exact hdd
        · simp only [he, ite_false, ByteArray.empty_append, ByteArray.append_empty]
          exact hne e (Ne.symm he)

end Ledger.Proofs
