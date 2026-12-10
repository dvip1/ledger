import Std.Tactic.BVDecide
import Ledger.Server
/-! # Ingest theorems: packet acceptance (P1, P2), replay (R1), revocation (O3), ownership (O1)

About the definitions the binary runs: `checkPacket`, `appendReading`, `ownedDev`. -/
namespace Ledger.Proofs
open Ledger

/-- The GCM leaf returns a non-empty plaintext only when the Lean GCM spec opens the packet. -/
theorem gcmOpenPkt_some {keys b : ByteArray} {koff off : USize}
    (h : (gcmOpenPkt keys koff b off).size ≠ 0) :
    Gcm.openRef (keys.extract koff.toNat (koff.toNat + 16)) (b.extract (off.toNat + 9) (off.toNat + 21))
      (b.extract off.toNat (off.toNat + 9)) (b.extract (off.toNat + 21) (off.toNat + 301))
      = some (gcmOpenPkt keys koff b off) := by
  unfold gcmOpenPkt gcmOpenPktRef at *
  dsimp only at *
  generalize Gcm.openRef _ _ _ _ = r at *
  cases r with
  | none => simp at h
  | some p => rfl

/-- P1 + P2 + R1 (one step). An accepted packet is 301 bytes with version 1, names a registered
    device whose token is not revoked, opens under the Lean GCM specification with that device's
    current key (AAD = bytes 0..9, nonce = 9..21, ciphertext‖tag = 21..301), and carries a
    timestamp strictly newer than the device's last accepted one. -/
theorem checkPacket_accepted {w : World} {b : ByteArray} {off len : Nat} {now : UInt64} {d : Nat}
    {pt : ByteArray} (h : checkPacket w b off len now = .accepted d pt) :
    len = 301 ∧ b.get! off = 1 ∧ w.devIdx[rd64 b (off+1)]? = some d ∧
    w.tokRevoked (w.devTok d) = false ∧
    Gcm.openRef (w.keys.extract (16 * d).toUSize.toNat ((16 * d).toUSize.toNat + 16))
      (b.extract (off.toUSize.toNat + 9) (off.toUSize.toNat + 21))
      (b.extract off.toUSize.toNat (off.toUSize.toNat + 9))
      (b.extract (off.toUSize.toNat + 21) (off.toUSize.toNat + 301)) = some pt ∧
    w.lastTs d < (rd64 pt 0).toInt64 := by
  unfold checkPacket at h
  split at h
  · simp at h
  · rename_i hlen
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Decidable.not_not] at hlen
    split at h
    · simp at h
    · rename_i d' hd
      split at h
      · simp at h
      · rename_i hrev
        dsimp only at h
        split at h
        · simp at h
        · rename_i hsz
          split at h
          · simp at h
          · rename_i hts
            split at h
            · simp at h
            · simp only [Ingest.accepted.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              refine ⟨hlen.1, hlen.2, hd, by simpa using hrev, ?_, ?_⟩
              · apply gcmOpenPkt_some
                intro h0; rw [h0] at hsz; simp at hsz
              · exact Int64.not_le.mp hts

/-- O3 (data half). A device whose token is revoked never gets a packet accepted. -/
theorem revoked_never_accepted {w : World} {b : ByteArray} {off len : Nat} {now : UInt64} {d : Nat}
    {pt : ByteArray} (hr : w.tokRevoked (w.devTok d) = true) :
    checkPacket w b off len now ≠ .accepted d pt := by
  intro h
  have := (checkPacket_accepted h).2.2.2.1
  rw [hr] at this; contradiction

/-- O1. A device-scoped user request resolves to a device only if the caller owns it. -/
theorem ownedDev_owner {w : World} {u : Nat} {c : Ctx} {d : Nat} (h : ownedDev w u c = some d) :
    w.devOwner d = some u := by
  unfold ownedDev at h
  simp only [Option.bind_eq_bind] at h
  cases hs : parseSrno c.b (c.r.pathStart + "/api/v1/devices/".utf8ByteSize) with
  | none => simp [hs] at h
  | some s =>
    simp only [hs, Option.bind_some] at h
    cases hd : w.devIdx[s]? with
    | none => simp [hd] at h
    | some d' =>
      simp only [hd, Option.bind_some] at h
      split at h
      · rename_i ho; simp at h; subst h; simpa using ho
      · simp at h

end Ledger.Proofs
