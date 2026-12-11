import Proofs.Crash
/-! # `query_readback` over runs with `scan` ticks

A `scan` tick may seal a device's page as a keyframe, which only clears byte 0 of its codec
region (a reset is pending for its next record). `scan_agree` tracks that as the pending flag of
`encodeStreamK`; `run_device_full` shows a device's records over any interleaving of readings and
ticks form a keyframed stream; `query_readback_full` is `query_readback` for such runs. -/
set_option linter.unusedSimpArgs false

namespace Ledger.Proofs
open Ledger Ledger.Codec

attribute [local irreducible] nCols

theorem frame_set0 (enc : ByteArray) (base : Nat) : Frame enc (enc.set! base 0) base :=
  ⟨size_setB _ _ _, fun i hi => get!_set!_ne _ _ _ _ (fun heq => by
    rcases hi with hi | ⟨_, hn⟩
    · rcases hi with hi | hi
      · omega
      · have := stride_eq; omega
    · exact hn (Or.inl (by omega)))⟩

theorem pend_set0 (s : ByteArray) (p : Bool) : (if p then s.set! 0 0 else s).set! 0 0 = s.set! 0 0 := by
  cases p
  · rfl
  · simp only [ite_true]; exact set!_set!_same _ _ _ _

theorem sealPage_agree (w : World) (o : Out) (e d : Nat) (s : ByteArray) (p : Bool)
    (h : Agree w.enc (Codec.stride * d) (if p then s.set! 0 0 else s)) :
    ∃ p' : Bool, Agree (sealPage w o e).1.enc (Codec.stride * d) (if p' then s.set! 0 0 else s) ∧
      (sealPage w o e).1.enc.size = w.enc.size := by
  rcases sealPage_enc w o e with h1 | h1 <;> rw [h1]
  · exact ⟨p, h, rfl⟩
  · refine ⟨if e = d then true else p, ?_, size_setB _ _ _⟩
    by_cases hed : e = d
    · subst hed
      have := (agree_set h 0 (by rw [stride_eq]; omega) 0 (Or.inl rfl)).1
      rw [Nat.add_zero, pend_set0] at this
      simpa using this
    · simp only [hed, ite_false]
      exact agree_other h (frame_set0 _ _) (disj d e hed)

theorem sealWhere_agree (now : UInt64) (all : Bool) (d : Nat) (s : ByteArray) :
    ∀ (fuel : Nat) (w : World) (o : Out) (c : Nat) (p : Bool),
    Agree w.enc (Codec.stride * d) (if p then s.set! 0 0 else s) →
    ∃ p' : Bool, Agree (sealWhere w o now all c fuel).1.enc (Codec.stride * d) (if p' then s.set! 0 0 else s) ∧
      (sealWhere w o now all c fuel).1.enc.size = w.enc.size := by
  intro fuel
  induction fuel with
  | zero => intro w o c p h; exact ⟨p, h, rfl⟩
  | succ f ih =>
    intro w o c p h
    unfold sealWhere
    split
    · dsimp only
      split
      · obtain ⟨p1, a1, z1⟩ := sealPage_agree w o c d s p h
        obtain ⟨p2, a2, z2⟩ := ih _ _ (c + 1) p1 a1
        exact ⟨p2, a2, by rw [z2, z1]⟩
      · exact ih w o (c + 1) p h
    · exact ⟨p, h, rfl⟩

set_option maxRecDepth 10000 in
theorem scan_agree (w : World) (o : Out) (now ms : UInt64) (d : Nat) (s : ByteArray) (p : Bool)
    (h : Agree w.enc (Codec.stride * d) (if p then s.set! 0 0 else s)) :
    ∃ p' : Bool, Agree (scan w o now ms).1.enc (Codec.stride * d) (if p' then s.set! 0 0 else s) ∧
      (scan w o now ms).1.enc.size = w.enc.size := by
  unfold scan
  split
  · exact ⟨p, h, rfl⟩
  · dsimp only
    have := sealWhere_agree now (decide (ms - w.lastDataMs ≥ quietMs)) d s
      (({ w with nextScanMs := ms + 1000 } : World).nDevs) { w with nextScanMs := ms + 1000 } o 0 p h
    generalize sealWhere _ _ _ _ _ _ = r at this
    rw [(raiseLow_enc _).1, (bumpSeg_enc _ _).1]
    exact this

theorem scan_lastTs (w : World) (o : Out) (now ms : UInt64) (d : Nat) : (scan w o now ms).1.lastTs d = w.lastTs d := by
  unfold World.lastTs; rw [scan_dmeta]

/-- Steps fit: each reading's device has a codec region and a `dmeta` slot. -/
def StepsFit (enc dm : Nat) : Step → Prop
  | .rd e _ _ _ => Codec.stride * e + stride ≤ enc ∧ dmetaStride * e + dmetaStride ≤ dm
  | .tick _ _ => True

/-- **A device's records over a run with scan ticks form a keyframed stream.** -/
theorem run_device_full (d : Nat) : ∀ (steps : List Step) (v : World) (o : Out) (s : ByteArray) (p : Bool),
    (∀ x ∈ steps, StepsFit v.enc.size v.dmeta.size x) →
    Agree v.enc (Codec.stride * d) (if p then s.set! 0 0 else s) →
    ∃ fl : List (ByteArray × Bool), fl.map Prod.fst = stepPts d steps ∧
      devCat d (fullRecs v o steps) = (encodeStreamK s (v.lastTs d) fl).1 := by
  intro steps
  induction steps with
  | nil => intro v o s p _ _; exact ⟨[], rfl, by simp [fullRecs, devCat, encodeStreamK]⟩
  | cons x t ih =>
    intro v o s p hsz hag
    cases x with
    | tick now ms =>
      obtain ⟨p', a', z'⟩ := scan_agree v o now ms d s p hag
      obtain ⟨fl, h1, h3⟩ := ih (scan v o now ms).1 (scan v o now ms).2 s p'
        (fun y hy => by rw [z', scan_dmeta]; exact hsz y (by simp [hy])) a'
      refine ⟨fl, by simpa [stepPts] using h1, ?_⟩
      simp only [fullRecs]; rw [h3, scan_lastTs]
    | rd e pt now ms =>
      obtain ⟨hse, hsd⟩ := hsz (.rd e pt now ms) (by simp)
      have hsz' : ∀ y ∈ t, StepsFit (appendReading v o e pt now ms).1.enc.size
          (appendReading v o e pt now ms).1.dmeta.size y := by
        intro y hy
        rw [appendReading_enc_size _ _ _ _ _ _ hse, appendReading_dmeta_size]
        exact hsz y (by simp [hy])
      simp only [fullRecs, stepPts, devCat]
      by_cases hed : e = d
      · subst hed
        simp only [ite_true]
        obtain ⟨r1, r2, r3⟩ := encodeRecord_frame hag pt 0 (v.lastTs e)
        generalize hs1 : (if p then s.set! 0 0 else s) = s1 at r1 r2 r3
        have hnext : ∃ p' : Bool, Agree (appendReading v o e pt now ms).1.enc (Codec.stride * e)
            (if p' then (encodeRecord s1 0 pt 0 (v.lastTs e)).2.set! 0 0 else (encodeRecord s1 0 pt 0 (v.lastTs e)).2) := by
          rcases appendReading_enc v o e pt now ms with h1 | h1
          · exact ⟨false, by rw [h1]; exact r2⟩
          · refine ⟨true, ?_⟩
            rw [h1]
            have := (agree_set r2 0 (by rw [stride_eq]; omega) 0 (Or.inl rfl)).1
            rw [Nat.add_zero] at this
            exact this
        obtain ⟨p', hag'⟩ := hnext
        obtain ⟨fl, h1, h3⟩ := ih (appendReading v o e pt now ms).1 (appendReading v o e pt now ms).2
          (encodeRecord s1 0 pt 0 (v.lastTs e)).2 p' hsz' hag'
        refine ⟨(pt, p) :: fl, by simp [h1], ?_⟩
        rw [h3, lastTs_append _ _ _ _ _ _ _ hsd]
        simp only [ite_true, encodeStreamK, r1, hs1]
      · simp only [hed, ite_false, ByteArray.empty_append]
        have hf := (encodeRecord_frame (agree_extract v.enc _ hse) pt 0 (v.lastTs e)).2.2
        have hag' : Agree (appendReading v o e pt now ms).1.enc (Codec.stride * d) (if p then s.set! 0 0 else s) := by
          rcases appendReading_enc v o e pt now ms with h1 | h1 <;> rw [h1]
          · exact agree_other hag hf (disj d e hed)
          · exact agree_other hag (hf.trans (frame_set0 _ _)) (disj d e hed)
        obtain ⟨fl, h1, h3⟩ := ih _ _ s p hsz' hag'
        refine ⟨fl, h1, ?_⟩
        rw [h3, lastTs_append _ _ _ _ _ _ _ hsd]
        simp [hed]

/-- **W4 (crash-free) at the query, over runs with scan ticks.** For a device whose codec state is
    invalidated and whose open page is empty at the start, after any interleaving of accepted
    readings and scans: the pages sealed during the run (`S`, written to `pages.dat` in order)
    followed by the device's open page, decoded by `decodePage` from `emptyState`, render exactly
    the device's readings of the run, in order, bit-exact. -/
theorem query_readback_full (steps : List Step) (v : World) (o : Out) (d : Nat)
    (hinv : EncInv v) (hd : d < v.nDevs)
    (hsz : ∀ x ∈ steps, StepsFit v.enc.size v.dmeta.size x)
    (hops : ∀ x ∈ steps, x.devLt v.opens.size)
    (hopen : v.opens[d]! = .empty) (h0 : v.enc.get! (Codec.stride * d) = 0)
    (lo hi : Int) (lim : Nat) (q0 : QState) (fuel : Nat)
    (hr : ∀ pt ∈ stepPts d steps, lo ≤ (rd64 pt 0).toInt64.toInt ∧ (rd64 pt 0).toInt64.toInt ≤ hi)
    (hlim : q0.cnt + (stepPts d steps).length < lim) (hdone : q0.done = false) (hst : q0.st = emptyState)
    (hf : (stepPts d steps).length ≤ fuel) :
    let s := v.enc.extract (Codec.stride * d) (Codec.stride * d + stride)
    ∃ (S : List (Nat × ByteArray)) (fl : List (ByteArray × Bool)),
      (fullRun v o steps).2.pages = o.pages ++ allCat S ∧
      fl.map Prod.fst = stepPts d steps ∧
      MatchesK fl (decodeStream (devCat d S ++ (fullRun v o steps).1.opens[d]!) 0 s (v.lastTs d) fl.length) ∧
      (decodePage (devCat d S ++ (fullRun v o steps).1.opens[d]!) lo hi lim q0 0 fuel).body =
        renderAll q0.body q0.cnt (decodeStream (devCat d S ++ (fullRun v o steps).1.opens[d]!) 0 s (v.lastTs d) fl.length) := by
  intro s
  have hfit := region_fits v d hinv hd
  have hag := agree_extract v.enc _ hfit
  have huz : UnusedZero s := region_unusedZero v d hinv hd
  obtain ⟨S, hpages, _, hstore⟩ := storage_full steps v o hops
  obtain ⟨fl, h1, h3⟩ := run_device_full d steps v o s false hsz (by simpa using hag)
  generalize hBd : devCat d S ++ (fullRun v o steps).1.opens[d]! = B
  have hB : B = (encodeStreamK s (v.lastTs d) fl).1 := by
    rw [← hBd, hstore d, hopen, ByteArray.empty_append, h3]
  have hlen : fl.length = (stepPts d steps).length := by rw [← h1, List.length_map]
  refine ⟨S, fl, hpages, h1, ?_, ?_⟩ <;> rw [hBd]
  · have := streamK_roundtrip fl s (v.lastTs d) .empty .empty
    simp only [ByteArray.empty_append, ByteArray.append_empty, ByteArray.size_empty, Nat.mul_zero] at this
    rw [hB]; exact this
  · have hs0 : s.get! 0 = 0 := by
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
        generalize hs1 : (if k then s.set! 0 0 else s) = s1
        have h01 : (s1.get! 0 == 0) = true := by
          rw [← hs1]
          cases k
          · simp only [Bool.false_eq_true, ite_false, hs0]; rfl
          · simp only [ite_true]
            have : (s.set! 0 0).get! 0 = 0 := by
              by_cases hz : 0 < s.size
              · exact get!_set!_self _ _ _ hz
              · rw [get!_eq_byteZ]; unfold Codec.byteZ
                have : ¬ 0 < (s.set! 0 0).size := by simpa using hz
                simp only [this, dite_false]
            rw [this]; rfl
        have hflag : readBits B 0 1 = 1 := by
          have hemb : ∀ k', k' < 8 * (encodeRecord s1 0 pt 0 (v.lastTs d)).1.size →
              bitOf B (8 * 0 + k') = bitOf (encodeRecord s1 0 pt 0 (v.lastTs d)).1 k' := by
            intro k' hk'
            rw [hB]
            simp only [encodeStreamK, hs1]
            have := embed_mid .empty (encodeRecord s1 0 pt 0 (v.lastTs d)).1
              (encodeStreamK (encodeRecord s1 0 pt 0 (v.lastTs d)).2 (rd64 pt 0).toInt64 t).1 k' hk'
            simpa using this
          exact flag_reset s1 0 pt 0 (v.lastTs d) B 0 h01 hemb
        rw [decodeRecord_from_empty B 0 s q0.prev out huz hflag, decodeRecord_prev_reset _ _ _ _ _ _ _ hflag]
    rw [decodePage_swap B lo hi lim q0 0 fuel s (v.lastTs d) hq]
    have := decodePage_streamK fl .empty s (v.lastTs d) lo hi lim { q0 with st := s, prev := v.lastTs d } fuel
      (fun x hx => hr x.1 (by rw [← h1]; exact List.mem_map_of_mem hx)) (by dsimp only; omega) hdone rfl rfl (by omega)
    simp only [ByteArray.empty_append, ByteArray.size_empty, Nat.mul_zero] at this
    rw [hB]; exact this

end Ledger.Proofs
