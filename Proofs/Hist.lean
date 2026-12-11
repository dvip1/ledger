import Proofs.OpenPage
/-! # (a″ ii) The live sealed point, in terms of the readings since a base world

`HistInv b v L`: `L` is the list of readings (device, plaintext) accepted since the base world `b`
(e.g. the live world at the start of a journal segment). For every device, with `m` its number of
readings in `L` and `c` its open count:
* `seq` = `b.seq + m` and `lastTs` = the timestamp of its `m`-th reading (`b.lastTs` if `m = 0`);
* either its open page started after `b` (`c ≤ m`) and its sealed-point `lastTs` (`sealTs`) is the
  timestamp of its `(m - c)`-th reading, or it has not sealed since `b` (`c = b`'s count + `m`)
  and its `sealTs` is still `b`'s.

It holds for `L = []` and is kept over any run (`fullRun_hist`). With `Rel W v` this gives
exactly the hypotheses of `crash_recovery` (`crash_hyps`) for devices in the first case. -/
set_option linter.unusedSimpArgs false

namespace Ledger.Proofs
open Ledger

/-- Timestamp of the device's `k`-th reading of `L` (`b.lastTs` for `k = 0`). -/
def ptTs (b : World) (d : Nat) (L : List (Nat × ByteArray)) (k : Nat) : Int64 :=
  if k = 0 then b.lastTs d else (((devPts d L)[k - 1]?).map (fun pt => (rd64 pt 0).toInt64)).getD 0

def HistInv (b v : World) (L : List (Nat × ByteArray)) : Prop :=
  ∀ d, d < v.nDevs → v.seq d = b.seq d + (devPts d L).length.toUInt32 ∧ v.lastTs d = ptTs b d L (devPts d L).length ∧
    (((v.omCount d).toNat ≤ (devPts d L).length ∧ sealTs v d = ptTs b d L ((devPts d L).length - (v.omCount d).toNat)) ∨
     ((v.omCount d).toNat = (b.omCount d).toNat + (devPts d L).length ∧ sealTs v d = sealTs b d))

theorem HistInv_base (b : World) : HistInv b b [] := by
  intro d _
  refine ⟨by simp [devPts], by simp [devPts, ptTs], Or.inr ⟨by simp [devPts], rfl⟩⟩

theorem devPts_append (d : Nat) (A B : List (Nat × ByteArray)) : devPts d (A ++ B) = devPts d A ++ devPts d B := by
  induction A with
  | nil => rfl
  | cons x t ih => obtain ⟨e, r⟩ := x; simp only [List.cons_append, devPts]; split <;> simp [ih]

theorem tsAt_ext (b : World) (d : Nat) (L M : List (Nat × ByteArray)) (k : Nat) (hk : k ≤ (devPts d L).length) :
    ptTs b d (L ++ M) k = ptTs b d L k := by
  unfold ptTs; split
  · rfl
  · rw [devPts_append, List.getElem?_append_left (by omega)]

theorem tsAt_last (b : World) (d : Nat) (L : List (Nat × ByteArray)) (pt : ByteArray) :
    ptTs b d (L ++ [(d, pt)]) ((devPts d L).length + 1) = (rd64 pt 0).toInt64 := by
  unfold ptTs
  simp [devPts_append, devPts]

theorem sealPage_hist (w : World) (o : Out) (d : Nat) (b : World) (L : List (Nat × ByteArray)) (hd : d < w.nDevs)
    (h : OmInv w) (hs : SzInv w) (H : HistInv b w L) : HistInv b (sealPage w o d).1 L := by
  by_cases h0 : w.omCount d = 0
  · rw [sealPage_noop w o d h0]; exact H
  have hn : (sealPage w o d).1.nDevs = w.nDevs := by unfold World.nDevs; rw [sealPage_devs]
  obtain ⟨_, hz, hseq, hlts⟩ := sealPage_sealed w o d h hs hd h0
  intro e he
  rw [hn] at he
  by_cases hed : e = d
  · subst hed
    obtain ⟨a1, a2, _⟩ := H e he
    have hst : sealTs (sealPage w o e).1 e = w.lastTs e := by unfold sealTs; rw [if_pos hz, hlts]
    refine ⟨by rw [hseq, a1], by rw [hlts, a2], Or.inl ⟨by rw [hz]; simp, by rw [hst, hz, a2]; simp⟩⟩
  · have hse : (sealPage w o d).1.seq e = w.seq e := by simp [World.seq, sealPage_dmeta]
    have hle : (sealPage w o d).1.lastTs e = w.lastTs e := by simp [World.lastTs, sealPage_dmeta]
    rw [hse, hle, sealPage_omCount_ne w o d e hed, sealPage_sealTs_ne w o d e hed]
    exact H e he

theorem lastTs_shape (v W' : World) (d : Nat) (X : UInt64) (hd : d < v.nDevs) (hs : SzInv v)
    (hdm : W'.dmeta = set64 (set32 v.dmeta (dmetaStride * d + 4) (rd32 v.dmeta (dmetaStride * d + 4) + 1))
        (dmetaStride * d + 8) X) : W'.lastTs d = X.toInt64 := by
  have hdz : dmetaStride * d + 16 ≤ v.dmeta.size := by
    have := Nat.mul_le_mul_left dmetaStride (show d + 1 ≤ v.nDevs by omega); unfold dmetaStride at *; unfold SzInv at hs
    unfold dmetaStride at hs; omega
  simp only [World.lastTs]; rw [hdm, rd64_set64_self _ _ _ (by rw [size_set32]; omega)]

theorem hist_pre (v W1 b : World) (d : Nat) (pt : ByteArray) (L : List (Nat × ByteArray)) (hd : d < v.nDevs)
    (hc : CntInv v) (hl : LtInv v) (H : HistInv b v L)
    (f1 : W1.seq d = v.seq d + 1) (f2 : W1.omCount d = v.omCount d + 1) (f4 : W1.nDevs = v.nDevs)
    (f5 : ∀ e, e ≠ d → W1.seq e = v.seq e ∧ W1.lastTs e = v.lastTs e ∧ W1.omCount e = v.omCount e)
    (hpp : W1.pages = v.pages) (hlts : W1.lastTs d = (rd64 pt 0).toInt64) :
    HistInv b W1 (L ++ [(d, pt)]) := by
  intro e he
  rw [f4] at he
  rw [devPts_append]
  by_cases hed : e = d
  · subst hed
    obtain ⟨a1, a2, a3⟩ := H e he
    have hlt : (v.omCount e).toNat < 4096 := by have := hc.2 e hd; unfold sealBytes at this; omega
    have hcn : (W1.omCount e).toNat = (v.omCount e).toNat + 1 := by
      rw [f2, UInt32.toNat_add, UInt32.toNat_one, Nat.mod_eq_of_lt (by omega)]
    have hsW : sealTs W1 e = sealTs v e := by
      unfold sealTs
      rw [if_neg (by rw [f2]; exact u32_succ_ne_zero _ hlt), hpp]
      split
      · next h0 => exact (hl.2 e he h0).symm
      · rfl
    simp only [devPts, ite_true, List.length_append, List.length_cons, List.length_nil, Nat.zero_add]
    have ht := tsAt_last b e L pt
    refine ⟨by rw [f1, a1]; simp [UInt32.add_assoc], by rw [hlts, ht], ?_⟩
    rw [hcn, hsW]
    rcases a3 with ⟨c1, c2⟩ | ⟨c1, c2⟩
    · refine Or.inl ⟨by omega, ?_⟩
      rw [show (devPts e L).length + 1 - ((v.omCount e).toNat + 1) = (devPts e L).length - (v.omCount e).toNat by omega,
        tsAt_ext _ _ _ _ _ (by omega), c2]
    · exact Or.inr ⟨by omega, c2⟩
  · obtain ⟨g1, g2, g3⟩ := f5 e hed
    have hsW : sealTs W1 e = sealTs v e := by unfold sealTs; rw [g3, g2, hpp]
    have hdp : devPts e [(d, pt)] = [] := by simp [devPts, Ne.symm hed]
    rw [hdp, List.append_nil, g1, g2, g3, hsW, ← List.append_nil (devPts e L), ← hdp, ← devPts_append]
    obtain ⟨a1, a2, a3⟩ := H e he
    rw [devPts_append, hdp, List.append_nil]
    refine ⟨a1, by rw [a2, tsAt_ext _ _ _ _ _ (Nat.le_refl _)], ?_⟩
    rcases a3 with ⟨c1, c2⟩ | ⟨c1, c2⟩
    · exact Or.inl ⟨c1, by rw [c2, tsAt_ext _ _ _ _ _ (by omega)]⟩
    · exact Or.inr ⟨c1, c2⟩

theorem hist_full (v W1 b : World) (O1 : Out) (d : Nat) (pt : ByteArray) (L : List (Nat × ByteArray)) (hd : d < v.nDevs)
    (hc : CntInv v) (hl : LtInv v) (H : HistInv b v L) (i1 : OmInv W1) (i2 : SzInv W1)
    (f1 : W1.seq d = v.seq d + 1) (f2 : W1.omCount d = v.omCount d + 1) (f4 : W1.nDevs = v.nDevs)
    (f5 : ∀ e, e ≠ d → W1.seq e = v.seq e ∧ W1.lastTs e = v.lastTs e ∧ W1.omCount e = v.omCount e)
    (hpp : W1.pages = v.pages) (hlts : W1.lastTs d = (rd64 pt 0).toInt64) :
    HistInv b (sealPage W1 O1 d).1 (L ++ [(d, pt)]) :=
  sealPage_hist W1 O1 d b _ (by rw [f4]; exact hd) i1 i2 (hist_pre v W1 b d pt L hd hc hl H f1 f2 f4 f5 hpp hlts)

theorem appendReading_hist (v : World) (o : Out) (d : Nat) (pt : ByteArray) (now ms : UInt64) (b : World)
    (L : List (Nat × ByteArray)) (hd : d < v.nDevs) (h : OmInv v) (hs : SzInv v) (hc : CL v) (H : HistInv b v L) :
    HistInv b (appendReading v o d pt now ms).1 (L ++ [(d, pt)]) := by
  have A := fun W' => om_shape v W' d v.jseg
    ((rd32 v.omet (omStride * d + 12) &&& 2147483647) |||
      (if ((Codec.encodeRecord v.enc (Codec.stride * d) pt 0 (rd64 v.dmeta (dmetaStride * d + 8)).toInt64).1.get! 0 &&& 1 == 1) = true
        then 2147483648 else 0))
    now (rd64 pt 0).toInt64.toUInt64 (rd64 pt 0).toInt64.toUInt64 hd h hs
  have B := fun W' => pre_facts v W' d (rd32 v.dmeta (dmetaStride * d + 4)) v.jseg
    ((rd32 v.omet (omStride * d + 12) &&& 2147483647) |||
      (if ((Codec.encodeRecord v.enc (Codec.stride * d) pt 0 (rd64 v.dmeta (dmetaStride * d + 8)).toInt64).1.get! 0 &&& 1 == 1) = true
        then 2147483648 else 0))
    now (rd64 pt 0).toInt64.toUInt64 (rd64 pt 0).toInt64.toUInt64 hd hs
  have C := fun W' => lastTs_shape v W' d (rd64 pt 0).toInt64.toUInt64 hd hs
  have hx : (rd64 pt 0).toInt64.toUInt64.toInt64 = (rd64 pt 0).toInt64 := by simp
  unfold appendReading
  dsimp only
  generalize (Codec.encodeRecord v.enc (Codec.stride * d) pt 0 (rd64 v.dmeta (dmetaStride * d + 8)).toInt64) = RR at A B ⊢
  split
  · apply hist_full v _ b _ d pt L hd hc.1 hc.2 H
    · refine (A _ ?_ ?_ ?_).1 <;> rfl
    · refine (A _ ?_ ?_ ?_).2 <;> rfl
    · refine (B _ ?_ ?_ ?_).1 <;> rfl
    · refine (B _ ?_ ?_ ?_).2.1 <;> rfl
    · refine (B _ ?_ ?_ ?_).2.2.2.1 <;> rfl
    · refine (B _ ?_ ?_ ?_).2.2.2.2 <;> rfl
    · rfl
    · refine (C _ ?_).trans hx; rfl
  · apply hist_pre v _ b d pt L hd hc.1 hc.2 H
    · refine (B _ ?_ ?_ ?_).1 <;> rfl
    · refine (B _ ?_ ?_ ?_).2.1 <;> rfl
    · refine (B _ ?_ ?_ ?_).2.2.2.1 <;> rfl
    · refine (B _ ?_ ?_ ?_).2.2.2.2 <;> rfl
    · rfl
    · refine (C _ ?_).trans hx; rfl

theorem sealWhere_hist (now : UInt64) (all : Bool) (b : World) (L : List (Nat × ByteArray)) :
    ∀ (fuel : Nat) (w : World) (o : Out) (d : Nat), OmInv w → SzInv w → HistInv b w L →
    HistInv b (sealWhere w o now all d fuel).1 L := by
  intro fuel
  induction fuel with
  | zero => intro w o d _ _ H; exact H
  | succ f ih =>
    intro w o d h hs H
    unfold sealWhere
    split
    · next hd =>
      dsimp only
      split
      · exact ih _ _ (d + 1) (sealPage_omInv w o d h hs) (sealPage_szInv w o d hs) (sealPage_hist w o d b L hd h hs H)
      · exact ih w o (d + 1) h hs H
    · exact H

set_option maxRecDepth 10000 in
theorem scan_hist (w : World) (o : Out) (now ms : UInt64) (b : World) (L : List (Nat × ByteArray)) (h : OmInv w)
    (hs : SzInv w) (H : HistInv b w L) : HistInv b (scan w o now ms).1 L := by
  unfold scan
  split
  · exact H
  · dsimp only
    have := sealWhere_hist now (decide (ms - w.lastDataMs ≥ quietMs)) b L
      (({ w with nextScanMs := ms + 1000 } : World).nDevs) { w with nextScanMs := ms + 1000 } o 0 h hs H
    generalize sealWhere _ _ _ _ _ _ = r at this
    unfold HistInv sealTs World.nDevs World.omCount World.seq World.lastTs at *
    rw [(raiseLow_om _).1, (raiseLow_om _).2.1, (raiseLow_om _).2.2, (bumpSeg_om _ _).1, (bumpSeg_om _ _).2.1,
      (bumpSeg_om _ _).2.2, raiseLow_pages, bumpSeg_pages]
    exact this

/-- The readings of a run, tagged by device. -/
def stepRs : List Step → List (Nat × ByteArray)
  | [] => []
  | .rd d pt _ _ :: t => (d, pt) :: stepRs t
  | .tick _ _ :: t => stepRs t

/-- **(a″ ii) The sealed point over a run.** Over any interleaving of accepted readings and scan
    ticks, `HistInv b` is kept with the run's readings appended. -/
theorem fullRun_hist (b : World) : ∀ (steps : List Step) (v : World) (o : Out) (L : List (Nat × ByteArray)),
    OmInv v → SzInv v → CL v → HistInv b v L → (∀ x ∈ steps, x.devLt v.nDevs) →
    HistInv b (fullRun v o steps).1 (L ++ stepRs steps) := by
  intro steps
  induction steps with
  | nil => intro v o L _ _ _ H _; simpa [fullRun, stepRs] using H
  | cons x t ih =>
    intro v o L h hs hc H hall
    cases x with
    | tick now ms =>
      obtain ⟨a, b'⟩ := scan_omInv v o now ms h hs
      have c := (scan_chains 0 v o now ms h hs hc).2
      have hn : (scan v o now ms).1.nDevs = v.nDevs := by
        unfold scan; split
        · rfl
        · dsimp only; unfold World.nDevs
          rw [(raiseLow_om _).2.2, (bumpSeg_om _ _).2.2, (sealWhere_J2_devs _ _ _ _ _ _)]
      have := ih _ (scan v o now ms).2 L a b' c (scan_hist v o now ms b L h hs H)
        (fun y hy => by rw [hn]; exact hall y (by simp [hy]))
      simpa [fullRun, stepRs, stepW] using this
    | rd e pt now ms =>
      have he : e < v.nDevs := hall (.rd e pt now ms) (by simp)
      obtain ⟨a, b'⟩ := appendReading_omInv v o e pt now ms he h hs
      have c := (appendReading_chains 0 v o e pt now ms he h hs hc).2
      have hn : (appendReading v o e pt now ms).1.nDevs = v.nDevs := by unfold World.nDevs; rw [appendReading_devs]
      have := ih _ (appendReading v o e pt now ms).2 _ a b' c (appendReading_hist v o e pt now ms b L he h hs hc H)
        (fun y hy => by rw [hn]; exact hall y (by simp [hy]))
      simpa [fullRun, stepRs, stepW, List.append_assoc] using this

/-- **From `Rel` and `HistInv` to the hypotheses of `crash_recovery`.** If the recovering world `W`
    is related to the live world `v` (index applied), `v` is `L` readings past the base `b`, and the
    device's open page started after `b` (first case of `HistInv`), then with
    `n = m - omCount` (its sealed readings since `b`): `n ≤ m`, `W.seq = b.seq + n` and `W.lastTs` is
    the timestamp of its `n`-th reading since `b` (`b.lastTs` if `n = 0`). -/
theorem crash_hyps (W v b : World) (L : List (Nat × ByteArray)) (d : Nat) (hd : d < v.nDevs)
    (hR : Rel W v) (H : HistInv b v L) (hfirst : (v.omCount d).toNat ≤ (devPts d L).length) :
    let n := (devPts d L).length - (v.omCount d).toNat
    n ≤ (devPts d L).length ∧ W.seq d = b.seq d + n.toUInt32 ∧
      W.lastTs d = (if n = 0 then b.lastTs d else (((devPts d L)[n - 1]?).map (fun pt => (rd64 pt 0).toInt64)).getD 0) := by
  intro n
  obtain ⟨a1, _, a3⟩ := H d hd
  obtain ⟨r1, r2⟩ := hR.2.2.2 d hd
  have hs : sealTs v d = ptTs b d L n := by
    rcases a3 with ⟨_, c2⟩ | ⟨c1, c2⟩
    · exact c2
    · have hcb : (b.omCount d).toNat = 0 := by omega
      have hn0 : n = 0 := by omega
      have hb0 : b.omCount d = 0 := UInt32.toNat_inj.mp (by simpa using hcb)
      rw [c2, hn0]; unfold sealTs ptTs; rw [if_pos hb0]; simp
  refine ⟨Nat.sub_le _ _, ?_, by rw [r2, hs]; rfl⟩
  have hc : (v.omCount d) = ((v.omCount d).toNat).toUInt32 := by simp
  have : W.seq d + (v.omCount d) = b.seq d + n.toUInt32 + (v.omCount d) := by
    have hm : (devPts d L).length = n + (v.omCount d).toNat := by omega
    rw [r1, a1, UInt32.add_assoc, hm]; simp
  exact u32_add_cancel _ _ _ this

end Ledger.Proofs
