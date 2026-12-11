import Proofs.E2E
/-! # Unused codec-state bytes stay zero

`EncInv w`: the shared codec array holds one region per device, and every byte at an unused
offset of a region (`¬ Used`) is zero. It holds for a fresh world and is kept by
`encodeRecord` (through `appendReading`), by `sealPage` (keyframe reset), by `scan`, and by
catalog events (registration appends `emptyState`). It gives `UnusedZero` for every device's
region, which is what lets `/readings` start its decoder from `emptyState`. -/
set_option linter.unusedSimpArgs false

namespace Ledger.Proofs
open Ledger Ledger.Codec

attribute [local irreducible] nCols

def EncZ (enc : ByteArray) : Prop := ∀ j, ¬ Used (j % stride) → enc.get! j = 0

def EncInv (w : World) : Prop := w.enc.size = stride * w.nDevs ∧ EncZ w.enc

theorem get!_set!_zero (b : ByteArray) (p j : Nat) : (b.set! p 0).get! j = 0 ∨ (b.set! p 0).get! j = b.get! j := by
  by_cases hj : j = p
  · subst hj; left
    by_cases hz : j < b.size
    · exact get!_set!_self _ _ _ hz
    · rw [get!_eq_byteZ]; unfold Codec.byteZ
      have : ¬ j < (b.set! j 0).size := by rw [size_setB]; exact hz
      simp only [this, dite_false]
  · right; exact get!_set!_ne _ _ _ _ (Ne.symm hj)

theorem encZ_set0 (b : ByteArray) (p : Nat) (h : EncZ b) : EncZ (b.set! p 0) := by
  intro j hj
  rcases get!_set!_zero b p j with h1 | h1
  · exact h1
  · rw [h1]; exact h j hj

theorem encZ_encodeRecord (b : ByteArray) (d : Nat) (pt : ByteArray) (po : Nat) (prev : Int64) (h : EncZ b)
    (hs : Codec.stride * d + stride ≤ b.size) :
    EncZ (encodeRecord b (Codec.stride * d) pt po prev).2 ∧ (encodeRecord b (Codec.stride * d) pt po prev).2.size = b.size := by
  have hf := (encodeRecord_frame (agree_extract b _ hs) pt po prev).2.2
  refine ⟨fun j hj => ?_, hf.1⟩
  rw [hf.2 j ?_]
  · exact h j hj
  · have hst := stride_eq
    by_cases hin : Codec.stride * d ≤ j ∧ j < Codec.stride * d + stride
    · right
      refine ⟨hin.1, ?_⟩
      have : j % stride = j - Codec.stride * d := by
        rw [hst] at hin ⊢; omega
      rw [← this]; exact hj
    · left; omega

theorem sealPage_encInv (w : World) (o : Out) (d : Nat) (h : EncInv w) : EncInv (sealPage w o d).1 := by
  unfold EncInv World.nDevs at *
  rw [sealPage_devs]
  rcases sealPage_enc w o d with h1 | h1 <;> rw [h1]
  · exact h
  · exact ⟨by rw [size_setB]; exact h.1, encZ_set0 _ _ h.2⟩

theorem region_fits (w : World) (d : Nat) (h : EncInv w) (hd : d < w.nDevs) : Codec.stride * d + stride ≤ w.enc.size := by
  rw [h.1]; have := stride_eq; rw [this]; omega

theorem appendReading_encInv (v : World) (o : Out) (d : Nat) (pt : ByteArray) (now ms : UInt64) (h : EncInv v)
    (hd : d < v.nDevs) : EncInv (appendReading v o d pt now ms).1 := by
  obtain ⟨z, zs⟩ := encZ_encodeRecord v.enc d pt 0 (v.lastTs d) h.2 (region_fits v d h hd)
  unfold EncInv World.nDevs at *
  rw [appendReading_devs]
  rcases appendReading_enc v o d pt now ms with h1 | h1 <;> rw [h1]
  · exact ⟨by rw [zs]; exact h.1, z⟩
  · exact ⟨by rw [size_setB, zs]; exact h.1, encZ_set0 _ _ z⟩

theorem sealWhere_encInv (now : UInt64) (all : Bool) : ∀ (fuel : Nat) (w : World) (o : Out) (d : Nat),
    EncInv w → EncInv (sealWhere w o now all d fuel).1 := by
  intro fuel
  induction fuel with
  | zero => intro w o d h; exact h
  | succ f ih =>
    intro w o d h
    unfold sealWhere
    split
    · dsimp only
      split
      · exact ih _ _ _ (sealPage_encInv w o d h)
      · exact ih w o (d + 1) h
    · exact h

theorem bumpSeg_enc (w : World) (q : Bool) : (bumpSeg w q).enc = w.enc ∧ (bumpSeg w q).devs = w.devs := by
  unfold bumpSeg; split <;> exact ⟨rfl, rfl⟩

theorem raiseLow_enc (w : World) : (raiseLow w).enc = w.enc ∧ (raiseLow w).devs = w.devs := by
  unfold raiseLow; dsimp only; split <;> exact ⟨rfl, rfl⟩

set_option maxRecDepth 10000 in
theorem scan_encInv (w : World) (o : Out) (now ms : UInt64) (h : EncInv w) : EncInv (scan w o now ms).1 := by
  unfold scan
  split
  · exact h
  · dsimp only
    have := sealWhere_encInv now (decide (ms - w.lastDataMs ≥ quietMs)) (({ w with nextScanMs := ms + 1000 } : World).nDevs)
      { w with nextScanMs := ms + 1000 } o 0 ⟨h.1, h.2⟩
    generalize sealWhere _ _ _ _ _ _ = r at this
    unfold EncInv World.nDevs at *
    rw [(raiseLow_enc _).1, (raiseLow_enc _).2, (bumpSeg_enc _ _).1, (bumpSeg_enc _ _).2]
    exact this

theorem encZ_empty : EncZ .empty := fun j _ => by
  rw [get!_eq_byteZ]; unfold Codec.byteZ; simp

theorem emptyState_zero (j : Nat) : emptyState.get! j = 0 := by
  rw [get!_eq_byteZ]; unfold Codec.byteZ emptyState
  split
  · next h' =>
    have h'' : j < stride := by
      have : (ByteArray.mk (Array.replicate stride (0 : UInt8))).size = stride := by
        show (Array.replicate stride (0 : UInt8)).size = stride; simp
      omega
    show (Array.replicate stride (0 : UInt8))[j]'(by simpa using h'') = 0
    simp
  · rfl

theorem emptyState_size : emptyState.size = stride := by
  unfold emptyState; show (Array.replicate stride (0 : UInt8)).size = stride; simp

theorem applyEvent_encInv (w : World) (ev : Event) (h : EncInv w) : EncInv (w.applyEvent ev) := by
  cases ev with
  | signup email salt hash =>
    simp only [World.applyEvent]
    by_cases hc : w.emails.contains email = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]; exact h
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]; exact h
  | tokNew owner secret name => exact h
  | tokRevoke t => exact h
  | devReg srno tok key lat lon name =>
    simp only [World.applyEvent]
    split
    · unfold EncInv World.nDevs at *
      exact ⟨by simpa using h.1, h.2⟩
    · unfold EncInv World.nDevs at *
      dsimp only
      refine ⟨by rw [ByteArray.size_append, emptyState_size, Array.size_push, h.1, Nat.mul_add, Nat.mul_one], ?_⟩
      intro j hj
      by_cases hl : j < w.enc.size
      · rw [get!_append_left _ _ _ hl]; exact h.2 j hj
      · rw [get!_append_right _ _ _ (by omega)]; exact emptyState_zero _

/-- A fresh world (no devices, empty codec array) satisfies the invariant. -/
theorem encInv_init (w : World) (hd : w.nDevs = 0) (he : w.enc.size = 0) : EncInv w := by
  refine ⟨by rw [hd, he, Nat.mul_zero], fun j _ => ?_⟩
  rw [get!_eq_byteZ]; unfold Codec.byteZ
  rw [dite_eq_right_of_eq_false (eq_false (by omega))]

/-- A batch of readings for registered devices keeps the invariant. -/
theorem liveRun_encInv (now ms : UInt64) : ∀ (rs : List (Nat × ByteArray)) (v : World) (o : Out),
    EncInv v → (∀ x ∈ rs, x.1 < v.nDevs) → EncInv (liveRun v o now ms rs).1 := by
  intro rs
  induction rs with
  | nil => intro v o h _; exact h
  | cons x t ih =>
    intro v o h hr
    obtain ⟨e, pt⟩ := x
    simp only [liveRun]
    apply ih _ _ (appendReading_encInv v o e pt now ms h (hr (e, pt) (by simp)))
    intro y hy
    unfold World.nDevs; rw [appendReading_devs]; exact hr y (by simp [hy])

/-- **Every device's region has zero unused bytes.** -/
theorem region_unusedZero (w : World) (d : Nat) (h : EncInv w) (hd : d < w.nDevs) :
    UnusedZero (w.enc.extract (Codec.stride * d) (Codec.stride * d + stride)) := by
  have hf := region_fits w d h hd
  have ag := agree_extract w.enc _ hf
  refine ⟨ag.1, fun i hi hu => ?_⟩
  rw [← ag.2.2 i hi]
  apply h.2
  have : (Codec.stride * d + i) % stride = i := by
    have := stride_eq; rw [this] at hi ⊢; omega
  rw [this]; exact hu

end Ledger.Proofs
