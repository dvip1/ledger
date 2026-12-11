import Proofs.IdxRun
/-! # (b′) The open page is exactly the device's last `omCount` records

`OpenInv v H`: for every device, its open-page count is at most the number of its records in the
history `H` (all records appended since a world whose open pages were empty), and its open page
holds exactly the concatenation of its last `omCount` records of `H`. It holds for a fresh world,
is kept by catalog events, and over any run of readings and scan ticks with `H` extended by the
run's records (`fullRun_open`). -/
set_option linter.unusedSimpArgs false

namespace Ledger.Proofs
open Ledger

def OpenInv (v : World) (H : List (Nat × ByteArray)) : Prop :=
  ∀ d, d < v.nDevs → (v.omCount d).toNat ≤ (devRecs d H).length ∧
    v.opens[d]! = bcat ((devRecs d H).drop ((devRecs d H).length - (v.omCount d).toNat))

theorem devRecs_append (d : Nat) (A B : List (Nat × ByteArray)) : devRecs d (A ++ B) = devRecs d A ++ devRecs d B := by
  induction A with
  | nil => rfl
  | cons x t ih => obtain ⟨e, r⟩ := x; simp only [List.cons_append, devRecs]; split <;> simp [ih]

theorem bcat_append (A B : List ByteArray) : bcat (A ++ B) = bcat A ++ bcat B := by
  induction A with
  | nil => simp [bcat]
  | cons x t ih => simp [bcat, ih, ByteArray.append_assoc]

theorem OpenInv_init (w : World) (hd : w.nDevs = 0) : OpenInv w [] := fun d h => absurd h (by omega)

theorem sealPage_open (w : World) (o : Out) (d : Nat) (H : List (Nat × ByteArray)) (hd : d < w.nDevs)
    (h : OmInv w) (hs : SzInv w) (hI : OpenInv w H) : OpenInv (sealPage w o d).1 H := by
  by_cases h0 : w.omCount d = 0
  · rw [sealPage_noop w o d h0]; exact hI
  have hc' : (rd32 w.omet (omStride * d + 4) == 0) = false := by simpa [World.omCount] using h0
  have hop : (sealPage w o d).1.opens = w.opens.set! d (.emptyWithCapacity 4400) := by
    unfold sealPage; dsimp only; simp only [hc', Bool.false_eq_true, ite_false]
  have hn : (sealPage w o d).1.nDevs = w.nDevs := by unfold World.nDevs; rw [sealPage_devs]
  obtain ⟨_, hz, _, _⟩ := sealPage_sealed w o d h hs hd h0
  intro e he
  rw [hn] at he
  by_cases hed : e = d
  · subst hed
    rw [hz, hop]
    refine ⟨by simp, ?_⟩
    by_cases hlt : e < w.opens.size
    · rw [Array.getElem!_set!_self _ _ _ hlt]; simp [bcat]; rfl
    · rw [show w.opens.set! e (ByteArray.emptyWithCapacity 4400) = w.opens by simp [Array.set!, Array.setIfInBounds, hlt]]
      rw [getElem!_neg w.opens e hlt]; simp [bcat]; rfl
  · rw [sealPage_omCount_ne w o d e hed, hop, Array.getElem!_set!_ne _ _ _ _ (Ne.symm hed)]
    exact hI e he

theorem open_pre (v W1 : World) (d : Nat) (R : ByteArray) (H : List (Nat × ByteArray)) (hd : d < v.nDevs)
    (hsz : v.opens.size = v.nDevs) (hI : OpenInv v H)
    (f2 : W1.omCount d = v.omCount d + 1) (f4 : W1.nDevs = v.nDevs)
    (f5 : ∀ e, e ≠ d → W1.omCount e = v.omCount e)
    (hop : W1.opens = v.opens.modify d (fun p => pushSlice p R 0 R.size)) (hlt : (v.omCount d).toNat < 4096) :
    OpenInv W1 (H ++ [(d, R)]) := by
  intro e he
  rw [f4] at he
  rw [devRecs_append]
  by_cases hed : e = d
  · subst hed
    have hdo : e < v.opens.size := by rw [hsz]; exact hd
    obtain ⟨i1, i2⟩ := hI e he
    rw [f2, UInt32.toNat_add, UInt32.toNat_one, Nat.mod_eq_of_lt (by omega), hop, getElem!_modify_self _ _ _ hdo,
      pushSlice_all, i2]
    simp only [devRecs, ite_true, List.length_append, List.length_cons, List.length_nil]
    refine ⟨by omega, ?_⟩
    rw [show (devRecs e H).length + (0 + 1) - ((v.omCount e).toNat + 1) = (devRecs e H).length - (v.omCount e).toNat by omega,
      List.drop_append_of_le_length (by omega), bcat_append]
    simp [bcat]
  · rw [f5 e hed, hop, getElem!_modify_ne _ _ _ _ (Ne.symm hed)]
    simp only [devRecs, Ne.symm hed, ite_false, List.append_nil]
    exact hI e he

theorem open_full (v W1 : World) (O1 : Out) (d : Nat) (R : ByteArray) (H : List (Nat × ByteArray)) (hd : d < v.nDevs)
    (hsz : v.opens.size = v.nDevs) (hI : OpenInv v H) (i1 : OmInv W1) (i2 : SzInv W1)
    (f2 : W1.omCount d = v.omCount d + 1) (f4 : W1.nDevs = v.nDevs)
    (f5 : ∀ e, e ≠ d → W1.omCount e = v.omCount e)
    (hop : W1.opens = v.opens.modify d (fun p => pushSlice p R 0 R.size)) (hlt : (v.omCount d).toNat < 4096) :
    OpenInv (sealPage W1 O1 d).1 (H ++ [(d, R)]) :=
  sealPage_open _ _ d _ (by rw [f4]; exact hd) i1 i2 (open_pre v W1 d R H hd hsz hI f2 f4 f5 hop hlt)

/-- One reading keeps `OpenInv`, with its record added to the history. -/
theorem appendReading_open (v : World) (o : Out) (d : Nat) (pt : ByteArray) (now ms : UInt64)
    (H : List (Nat × ByteArray)) (hd : d < v.nDevs) (h : OmInv v) (hs : SzInv v) (hc : CntInv v) (hI : OpenInv v H) :
    OpenInv (appendReading v o d pt now ms).1
      (H ++ [(d, (Codec.encodeRecord v.enc (Codec.stride * d) pt 0 (v.lastTs d)).1)]) := by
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
  have hlt : (v.omCount d).toNat < 4096 := by have := hc.2 d hd; unfold sealBytes at this; omega
  have hlts : v.lastTs d = (rd64 v.dmeta (dmetaStride * d + 8)).toInt64 := rfl
  rw [hlts]
  unfold appendReading
  dsimp only
  generalize (Codec.encodeRecord v.enc (Codec.stride * d) pt 0 (rd64 v.dmeta (dmetaStride * d + 8)).toInt64) = RR at A B ⊢
  split
  · apply open_full v _ _ d RR.1 H hd hc.1 hI
    · refine (A _ ?_ ?_ ?_).1 <;> rfl
    · refine (A _ ?_ ?_ ?_).2 <;> rfl
    · refine (B _ ?_ ?_ ?_).2.1 <;> rfl
    · refine (B _ ?_ ?_ ?_).2.2.2.1 <;> rfl
    · intro e he; refine ((B _ ?_ ?_ ?_).2.2.2.2 e he).2.2 <;> rfl
    · rfl
    · exact hlt
  · apply open_pre v _ d RR.1 H hd hc.1 hI
    · refine (B _ ?_ ?_ ?_).2.1 <;> rfl
    · refine (B _ ?_ ?_ ?_).2.2.2.1 <;> rfl
    · intro e he; refine ((B _ ?_ ?_ ?_).2.2.2.2 e he).2.2 <;> rfl
    · rfl
    · exact hlt

theorem sealWhere_open (now : UInt64) (all : Bool) (H : List (Nat × ByteArray)) :
    ∀ (fuel : Nat) (w : World) (o : Out) (d : Nat), OmInv w → SzInv w → OpenInv w H →
    OpenInv (sealWhere w o now all d fuel).1 H := by
  intro fuel
  induction fuel with
  | zero => intro w o d _ _ hI; exact hI
  | succ f ih =>
    intro w o d h hs hI
    unfold sealWhere
    split
    · next hd =>
      dsimp only
      split
      · exact ih _ _ (d + 1) (sealPage_omInv w o d h hs) (sealPage_szInv w o d hs) (sealPage_open w o d H hd h hs hI)
      · exact ih w o (d + 1) h hs hI
    · exact hI

set_option maxRecDepth 10000 in
theorem scan_open (w : World) (o : Out) (now ms : UInt64) (H : List (Nat × ByteArray)) (h : OmInv w) (hs : SzInv w)
    (hI : OpenInv w H) : OpenInv (scan w o now ms).1 H := by
  unfold scan
  split
  · exact hI
  · dsimp only
    have := sealWhere_open now (decide (ms - w.lastDataMs ≥ quietMs)) H
      (({ w with nextScanMs := ms + 1000 } : World).nDevs) { w with nextScanMs := ms + 1000 } o 0 h hs hI
    generalize sealWhere _ _ _ _ _ _ = r at this
    unfold OpenInv World.nDevs World.omCount at *
    rw [(raiseLow_om _).1, (raiseLow_om _).2.2, (bumpSeg_om _ _).1, (bumpSeg_om _ _).2.2, raiseLow_opens, bumpSeg_opens]
    exact this

/-- **(b′) The open page over a run.** Over any interleaving of accepted readings (registered
    devices) and scan ticks, if every open page was its device's last `omCount` records of `H`
    before, then afterwards every open page is its device's last `omCount` records of `H` followed
    by the run's records. -/
theorem fullRun_open : ∀ (steps : List Step) (v : World) (o : Out) (H : List (Nat × ByteArray)),
    OmInv v → SzInv v → CntInv v → OpenInv v H → (∀ x ∈ steps, x.devLt v.nDevs) →
    OpenInv (fullRun v o steps).1 (H ++ fullRecs v o steps) := by
  intro steps
  induction steps with
  | nil => intro v o H _ _ _ hI _; simpa [fullRun, fullRecs] using hI
  | cons x t ih =>
    intro v o H h hs hc hI hall
    cases x with
    | tick now ms =>
      obtain ⟨a, b⟩ := scan_omInv v o now ms h hs
      have c := (scan_chains 0 v o now ms h hs hc).2
      have hn : (scan v o now ms).1.nDevs = v.nDevs := by
        unfold scan; split
        · rfl
        · dsimp only; unfold World.nDevs
          rw [(raiseLow_om _).2.2, (bumpSeg_om _ _).2.2, (sealWhere_J2_devs _ _ _ _ _ _)]
      have := ih _ (scan v o now ms).2 H a b c (scan_open v o now ms H h hs hI) (fun y hy => by rw [hn]; exact hall y (by simp [hy]))
      simpa [fullRun, fullRecs, stepW] using this
    | rd e pt now ms =>
      have he : e < v.nDevs := hall (.rd e pt now ms) (by simp)
      obtain ⟨a, b⟩ := appendReading_omInv v o e pt now ms he h hs
      have c := (appendReading_chains 0 v o e pt now ms he h hs hc).2
      have hn : (appendReading v o e pt now ms).1.nDevs = v.nDevs := by unfold World.nDevs; rw [appendReading_devs]
      have := ih _ (appendReading v o e pt now ms).2 _ a b c (appendReading_open v o e pt now ms H he h hs hc hI)
        (fun y hy => by rw [hn]; exact hall y (by simp [hy]))
      simpa [fullRun, fullRecs, stepW, List.append_assoc] using this

/-- Catalog events keep `OpenInv` (a new device's open page is empty, its count 0). -/
theorem applyEvent_open (w : World) (ev : Event) (H : List (Nat × ByteArray)) (hs : SzInv w) (hc : CntInv w)
    (hI : OpenInv w H) : OpenInv (w.applyEvent ev) H := by
  cases ev with
  | signup email salt hash =>
    simp only [World.applyEvent]
    by_cases hc : w.emails.contains email = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]; exact hI
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]; exact hI
  | tokNew owner secret name => exact hI
  | tokRevoke t => exact hI
  | devReg srno tok key lat lon name =>
    simp only [World.applyEvent]
    split
    · unfold OpenInv World.nDevs World.omCount at *
      dsimp only
      simp only [Array.size_modify]
      exact hI
    · unfold OpenInv SzInv CntInv World.nDevs World.omCount at *
      dsimp only
      intro d' hd'
      simp only [Array.size_push] at hd'
      by_cases hn : d' = w.devs.size
      · subst hn
        rw [hs.1, rd32_append_right, rd32_zeros omStride 4 (by unfold omStride; omega),
          show (w.opens.push (ByteArray.emptyWithCapacity 4400))[w.devs.size]! = ByteArray.emptyWithCapacity 4400 by
            rw [← hc.1]; simp]
        refine ⟨by simp, ?_⟩
        simp [bcat]; rfl
      · have hlt : d' < w.devs.size := by omega
        have hm : omStride * d' + 32 ≤ w.omet.size := by
          have := Nat.mul_le_mul_left omStride (show d' + 1 ≤ w.devs.size by omega); rw [hs.1] at this; unfold omStride at *; omega
        have hlo : d' < w.opens.size := by rw [hc.1]; exact hlt
        rw [rd32_append_left _ _ _ (by unfold omStride at *; omega),
          show (w.opens.push (ByteArray.emptyWithCapacity 4400))[d']! = w.opens[d']! by
            simp [getElem!_pos, hlo, Array.getElem_push_lt, Nat.lt_succ_of_lt hlo]]
        exact hI d' hlt

end Ledger.Proofs
