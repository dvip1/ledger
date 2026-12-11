import Proofs.EncInv
/-! # W4 crash-free, at the query: `/readings`' page decoder starting from `emptyState`

`decodePage_swap`: the body `decodePage` produces depends on its starting state and previous
timestamp only through how the first record decodes. A reset record decodes the same from
`emptyState` as from the encoder's region (`decodeRecord_from_empty`, which needs `UnusedZero`,
supplied by `EncInv`), and whatever the previous timestamp.

`query_readback`: for a device whose codec state is invalidated at the start of a batch (new
device, or a keyframe reset is pending) and whose open page is empty, the query decoder run from
`emptyState` over the device's bytes after the batch (its sealed pages, then its open page)
renders exactly its readings of the batch, in order, each bit-exact. -/
set_option linter.unusedSimpArgs false

namespace Ledger.Proofs
open Ledger Ledger.Codec

attribute [local irreducible] nCols

theorem decodePage_swap (b : ByteArray) (lo hi : Int) (lim : Nat) (q : QState) (pos fuel : Nat) (st : ByteArray)
    (prev : Int64) (hq : ∀ out, decodeRecord b pos q.st 0 q.prev out = decodeRecord b pos st 0 prev out) :
    (decodePage b lo hi lim q pos fuel).body = (decodePage b lo hi lim { q with st := st, prev := prev } pos fuel).body := by
  cases fuel with
  | zero => rfl
  | succ f =>
    unfold decodePage
    dsimp only
    rw [hq]
    by_cases hc : (q.done || decide (pos + 8 > 8 * b.size)) = true
    · simp only [hc, ite_true]
    · simp only [hc, Bool.false_eq_true, ite_false]
      cases decodeRecord b pos st 0 prev (q.scratch.extract 0 0) with
      | none => rfl
      | some r =>
        obtain ⟨pos', st', out, ts⟩ := r
        dsimp only
        split
        · rfl
        · by_cases hl : ts.toInt ≥ lo
          · simp only [hl, ite_true]
          · simp only [hl, ite_false]

theorem decodeRecord_prev_reset (b : ByteArray) (pos : Nat) (st : ByteArray) (base : Nat) (p1 p2 : Int64) (out : ByteArray)
    (h : readBits b pos 1 = 1) : decodeRecord b pos st base p1 out = decodeRecord b pos st base p2 out := by
  rw [decodeRecord_eq, decodeRecord_eq, h]
  simp only [show ((1 : UInt64) == 1) = true from rfl, ite_true]

/-- **W4 (crash-free) at the query.** -/
theorem query_readback (now ms : UInt64) (rs : List (Nat × ByteArray)) (v : World) (o : Out) (d : Nat)
    (hinv : EncInv v) (hd : d < v.nDevs)
    (hsz : ∀ x ∈ rs, Codec.stride * x.1 + stride ≤ v.enc.size ∧ dmetaStride * x.1 + dmetaStride ≤ v.dmeta.size)
    (hops : ∀ x ∈ rs, x.1 < v.opens.size)
    (hopen : v.opens[d]! = .empty) (h0 : v.enc.get! (Codec.stride * d) = 0)
    (lo hi : Int) (lim : Nat) (q0 : QState) (fuel : Nat)
    (hr : ∀ pt ∈ devPts d rs, lo ≤ (rd64 pt 0).toInt64.toInt ∧ (rd64 pt 0).toInt64.toInt ≤ hi)
    (hlim : q0.cnt + (devPts d rs).length < lim) (hdone : q0.done = false) (hst : q0.st = emptyState)
    (hf : (devPts d rs).length ≤ fuel) :
    let s := v.enc.extract (Codec.stride * d) (Codec.stride * d + stride)
    let B := devCat d (runSeals now ms v o rs) ++ (liveRun v o now ms rs).1.opens[d]!
    ∃ fl : List (ByteArray × Bool), fl.map Prod.fst = devPts d rs ∧
      MatchesK fl (decodeStream B 0 s (v.lastTs d) fl.length) ∧
      (decodePage B lo hi lim q0 0 fuel).body = renderAll q0.body q0.cnt (decodeStream B 0 s (v.lastTs d) fl.length) := by
  intro s B
  have hfit := region_fits v d hinv hd
  have hag := agree_extract v.enc _ hfit
  have huz : UnusedZero s := region_unusedZero v d hinv hd
  obtain ⟨_, _, hstore⟩ := storage_run now ms rs v o hops
  obtain ⟨fl, h1, h2, h3⟩ := run_device now ms d rs v o s false hsz (by simpa using hag)
  have hB : B = (encodeStreamK s (v.lastTs d) fl).1 := by
    show devCat d (runSeals now ms v o rs) ++ (liveRun v o now ms rs).1.opens[d]! = _
    rw [hstore d, hopen, ByteArray.empty_append, h3]
  have hlen : fl.length = (devPts d rs).length := by rw [← h1, List.length_map]
  refine ⟨fl, h1, ?_, ?_⟩
  · have := streamK_roundtrip fl s (v.lastTs d) .empty .empty
    simp only [ByteArray.empty_append, ByteArray.append_empty, ByteArray.size_empty, Nat.mul_zero] at this
    rw [hB]; exact this
  · -- the first record decodes the same from `emptyState`
    have hs0 : s.get! 0 = 0 := by
      have := hag.2.2 0 (by rw [stride_eq]; omega); rw [Nat.add_zero] at this; rw [← this]; exact h0
    have hq : ∀ out, decodeRecord B 0 q0.st 0 q0.prev out = decodeRecord B 0 s 0 (v.lastTs d) out := by
      intro out
      rw [hst]
      cases fl with
      | nil =>
        have hB0 : B = .empty := by rw [hB]; rfl
        rw [hB0, decodeRecord_eq, decodeRecord_eq]
        simp
      | cons x t =>
        obtain ⟨pt, k⟩ := x
        have hk : k = false := h2 (pt, k) rfl
        subst hk
        have hflag : readBits B 0 1 = 1 := by
          have hemb : ∀ k', k' < 8 * (encodeRecord s 0 pt 0 (v.lastTs d)).1.size →
              bitOf B (8 * 0 + k') = bitOf (encodeRecord s 0 pt 0 (v.lastTs d)).1 k' := by
            intro k' hk'
            rw [hB]
            simp only [encodeStreamK, Bool.false_eq_true, ite_false]
            have := embed_mid .empty (encodeRecord s 0 pt 0 (v.lastTs d)).1
              (encodeStreamK (encodeRecord s 0 pt 0 (v.lastTs d)).2 (rd64 pt 0).toInt64 t).1 k' hk'
            simpa using this
          exact flag_reset s 0 pt 0 (v.lastTs d) B 0 (by rw [hs0]; rfl) hemb
        rw [decodeRecord_from_empty B 0 s q0.prev out huz hflag, decodeRecord_prev_reset _ _ _ _ _ _ _ hflag]
    rw [decodePage_swap B lo hi lim q0 0 fuel s (v.lastTs d) hq]
    have := decodePage_streamK fl .empty s (v.lastTs d) lo hi lim { q0 with st := s, prev := v.lastTs d } fuel
      (fun x hx => hr x.1 (by rw [← h1]; exact List.mem_map_of_mem hx)) (by dsimp only; omega) hdone rfl rfl (by omega)
    simp only [ByteArray.empty_append, ByteArray.size_empty, Nat.mul_zero] at this
    rw [hB]; exact this

end Ledger.Proofs
