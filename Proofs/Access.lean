import Proofs.Replay
import Proofs.Ingest
/-! # O2 (device transfer) and A1 (access-token soundness) -/
set_option linter.unusedSimpArgs false

namespace Ledger.Proofs
open Ledger

/-- **A1.** An access token is accepted for user `u` only if it carries a 20-byte payload whose
    HMAC-SHA256 under the server secret matched the token's MAC (constant-time compare), whose
    expiry is later than now, and whose user field is `u`. -/
theorem verifyAccess_sound {secret : ByteArray} {now : UInt64} {b : ByteArray} {off len u : Nat}
    (h : verifyAccess secret now b off len = some u) :
    ∃ payload mac, payload.size = 20 ∧ Sha256.ctEq (Sha256.hmac secret payload) mac = true ∧
      now < rd64 payload 4 ∧ u = (rd32 payload 0).toNat := by
  unfold verifyAccess at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · next payload mac _ _ =>
      split at h
      · cases h
      · next hc =>
        split at h
        · cases h
        · next ht =>
          simp only [Option.some.injEq] at h
          simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_eq_eq_not, Bool.not_true, not_or,
            Decidable.not_not] at hc
          refine ⟨payload, mac, hc.1, by simpa using hc.2, ?_, h.symm⟩
          exact UInt64.not_le.mp ht
    · cases h

/-- **O2.** Re-registering a known serial number with another token moves the device to that
    token's owner, keeps its history (sealed pages, open page, sequence number, newest timestamp),
    and locks every other user out of its device-scoped endpoints. -/
theorem devReg_transfer (w : World) (srno : UInt64) (tok : Nat) (key : ByteArray) (lat lon : Float)
    (name : String) (d : Nat) (hd : w.devIdx[srno]? = some d) (htok : tok < 2 ^ 32)
    (hsz : dmetaStride * d + dmetaStride ≤ w.dmeta.size) :
    let w' := w.applyEvent (.devReg srno tok key lat lon name)
    w'.devTok d = tok ∧ w'.devOwner d = w.tokOwner tok ∧
      w'.pages = w.pages ∧ w'.opens = w.opens ∧ w'.seq d = w.seq d ∧ w'.lastTs d = w.lastTs d ∧
      ∀ u c, w.tokOwner tok ≠ some u → ownedDev w' u c ≠ some d := by
  intro w'
  have hw' : w' = { w with keys := key.copySlice 0 w.keys (16 * d) 16, dmeta := set32 w.dmeta (dmetaStride * d) tok.toUInt32, devs := w.devs.modify d (fun v => { v with name := name, lat := lat, lon := lon }) } := by
    simp only [w', World.applyEvent, hd]
  have htk : w'.devTok d = tok := by
    rw [hw']; unfold World.devTok
    show (rd32 (set32 w.dmeta (dmetaStride * d) tok.toUInt32) (dmetaStride * d)).toNat = tok
    rw [rd32_set32_self _ _ _ (by unfold dmetaStride at *; omega)]; simp; omega
  have hown : w'.devOwner d = w.tokOwner tok := by
    unfold World.devOwner; rw [htk, hw']; rfl
  refine ⟨htk, hown, by rw [hw'], by rw [hw'], ?_, ?_, ?_⟩
  · rw [hw']; unfold World.seq
    show rd32 (set32 w.dmeta (dmetaStride * d) tok.toUInt32) (dmetaStride * d + 4) = _
    rw [rd32_set32_ne _ _ _ _ (by omega)]
  · rw [hw']; unfold World.lastTs
    show (rd64 (set32 w.dmeta (dmetaStride * d) tok.toUInt32) (dmetaStride * d + 8)).toInt64 = _
    unfold rd64
    rw [rd32_set32_ne _ _ _ _ (by omega), rd32_set32_ne _ _ _ _ (by omega)]
  · intro u c hne hod
    have := ownedDev_owner hod
    rw [hown] at this
    exact hne this

end Ledger.Proofs
