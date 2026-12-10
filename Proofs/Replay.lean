import Proofs.Meaning
import Proofs.Ingest
/-! # R1: per-device timestamps strictly increase, and the server's notion of "newest" follows

`checkPacket` only accepts a timestamp newer than `lastTs d`; `appendReading` then makes that
timestamp the new `lastTs d` and leaves every other device's `lastTs` alone. So the accepted
timestamps of a device form a strictly increasing sequence, and a replay (same or older
timestamp) is never accepted. (Recovery restoring `lastTs` after a crash is not covered here.) -/
set_option linter.unusedSimpArgs false

namespace Ledger.Proofs
open Ledger Ledger.Codec

theorem size_set32 (b : ByteArray) (i : Nat) (v : UInt32) : (set32 b i v).size = b.size := by
  simp [set32]

theorem size_set64 (b : ByteArray) (i : Nat) (v : UInt64) : (set64 b i v).size = b.size := by
  simp [set64, size_set32]

theorem get!_set!_self (b : ByteArray) (i : Nat) (v : UInt8) (h : i < b.size) : (b.set! i v).get! i = v := by
  rw [get!_eq, ByteArray.getElem!_set!_self _ _ _ h]

theorem rd32_set32_self (b : ByteArray) (i : Nat) (v : UInt32) (h : i + 4 ≤ b.size) : rd32 (set32 b i v) i = v := by
  unfold rd32 set32
  rw [get!_set!_ne _ _ _ _ (by omega), get!_set!_ne _ _ _ _ (by omega), get!_set!_ne _ _ _ _ (by omega),
    get!_set!_self _ _ _ (by omega)]
  rw [get!_set!_ne _ _ (i+1) _ (by omega), get!_set!_ne _ _ (i+1) _ (by omega), get!_set!_self _ _ _ (by simp; omega)]
  rw [get!_set!_ne _ _ (i+2) _ (by omega), get!_set!_self _ _ _ (by simp; omega)]
  rw [get!_set!_self _ _ _ (by simp; omega)]
  bv_decide

theorem rd32_set32_ne (b : ByteArray) (i j : Nat) (v : UInt32) (h : j + 4 ≤ i ∨ i + 4 ≤ j) :
    rd32 (set32 b i v) j = rd32 b j := by
  unfold rd32
  rw [get!_set32_ne _ _ _ _ (by omega), get!_set32_ne _ _ _ _ (by omega), get!_set32_ne _ _ _ _ (by omega),
    get!_set32_ne _ _ _ _ (by omega)]

theorem rd64_set64_self (b : ByteArray) (i : Nat) (v : UInt64) (h : i + 8 ≤ b.size) : rd64 (set64 b i v) i = v := by
  unfold rd64 set64
  rw [rd32_set32_ne _ _ _ _ (by omega), rd32_set32_self _ _ _ (by omega),
    rd32_set32_self _ _ _ (by rw [size_set32]; omega)]
  bv_decide

theorem rd64_set64_ne (b : ByteArray) (i j : Nat) (v : UInt64) (h : j + 8 ≤ i ∨ i + 8 ≤ j) :
    rd64 (set64 b i v) j = rd64 b j := by
  unfold rd64 set64
  rw [rd32_set32_ne _ _ _ _ (by omega), rd32_set32_ne _ _ _ _ (by omega),
    rd32_set32_ne _ _ _ _ (by omega), rd32_set32_ne _ _ _ _ (by omega)]

theorem sealPage_dmeta (w : World) (o : Out) (d : Nat) : (sealPage w o d).1.dmeta = w.dmeta := by
  unfold sealPage
  dsimp only
  split
  · rfl
  · rfl

theorem appendReading_dmeta (w : World) (o : Out) (d : Nat) (pt : ByteArray) (now ms : UInt64) :
    (appendReading w o d pt now ms).1.dmeta =
      set64 (set32 w.dmeta (dmetaStride * d + 4) (rd32 w.dmeta (dmetaStride * d + 4) + 1))
        (dmetaStride * d + 8) (rd64 pt 0) := by
  unfold appendReading
  dsimp only
  split
  · rw [sealPage_dmeta]; simp
  · simp

/-- **R1 (one step).** After an accepted packet, the device's newest timestamp is the packet's,
    and it is strictly newer than before; every other device's newest timestamp is unchanged. -/
theorem accept_advances {w : World} {b : ByteArray} {off len : Nat} {now : UInt64} {d : Nat} {pt : ByteArray}
    (o : Out) (ms : UInt64) (h : checkPacket w b off len now = .accepted d pt)
    (hsz : dmetaStride * d + dmetaStride ≤ w.dmeta.size) :
    (appendReading w o d pt now ms).1.lastTs d = (rd64 pt 0).toInt64 ∧
    w.lastTs d < (appendReading w o d pt now ms).1.lastTs d ∧
    ∀ d', d' ≠ d → (appendReading w o d pt now ms).1.lastTs d' = w.lastTs d' := by
  have hacc := (checkPacket_accepted h).2.2.2.2.2
  have e : (appendReading w o d pt now ms).1.lastTs d = (rd64 pt 0).toInt64 := by
    unfold World.lastTs
    rw [appendReading_dmeta, rd64_set64_self _ _ _ (by rw [size_set32]; unfold dmetaStride at *; omega)]
  refine ⟨e, by rw [e]; exact hacc, fun d' hd => ?_⟩
  unfold World.lastTs
  rw [appendReading_dmeta]
  have hsep : dmetaStride * d' + 8 + 8 ≤ dmetaStride * d + 8 ∨ dmetaStride * d + 8 + 8 ≤ dmetaStride * d' + 8 := by
    unfold dmetaStride; rcases Nat.lt_or_gt_of_ne hd with h | h <;> omega
  rw [rd64_set64_ne _ _ _ _ hsep]
  unfold rd64
  rw [rd32_set32_ne _ _ _ _ (by unfold dmetaStride at *; rcases Nat.lt_or_gt_of_ne hd with h | h <;> omega),
    rd32_set32_ne _ _ _ _ (by unfold dmetaStride at *; rcases Nat.lt_or_gt_of_ne hd with h | h <;> omega)]

/-- **R1.** A replay (timestamp not newer than the device's newest) is never accepted. -/
theorem replay_rejected {w : World} {b : ByteArray} {off len : Nat} {now : UInt64} {d : Nat} {pt : ByteArray}
    (h : checkPacket w b off len now = .accepted d pt) : ¬ (rd64 pt 0).toInt64 ≤ w.lastTs d := by
  have := (checkPacket_accepted h).2.2.2.2.2
  intro hle; exact absurd hle (Int64.not_le.mpr this)

end Ledger.Proofs
