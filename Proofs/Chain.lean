import Proofs.QueryFull
/-! # Live side of crash recovery: the open-page count and the index-entry chain

`OmInv`: for every device, either its open page is empty (`omCount = 0`) or the page's first
record number plus its record count is the device's `seq`. So `seq - omCount` is the number of
the device's records in sealed pages (its *sealed count*). `sealPage` writes an index entry whose
`firstSeq` is that sealed count, whose `cnt` is the open count and whose `lastTs` is the device's
`lastTs`; after it, the sealed count has grown by `cnt` (`sealPage_entry`). This is the chain that
`applyIdxEntry` checks (`firstSeq = seq`) when it applies the entries in order. -/
set_option linter.unusedSimpArgs false

namespace Ledger.Proofs
open Ledger

def omFirst (w : World) (d : Nat) : UInt32 := rd32 w.omet (omStride * d)

def OmInv (w : World) : Prop :=
  ∀ d, d < w.nDevs → w.omCount d = 0 ∨ omFirst w d + w.omCount d = w.seq d

def SzInv (w : World) : Prop := omStride * w.nDevs = w.omet.size ∧ dmetaStride * w.nDevs ≤ w.dmeta.size

theorem sealPage_omet (w : World) (o : Out) (d : Nat) :
    (sealPage w o d).1.omet = w.omet ∨
      ∃ x, (sealPage w o d).1.omet = set32 (set32 w.omet (omStride * d + 4) 0) (omStride * d + 12) x := by
  unfold sealPage
  dsimp only
  split
  · exact Or.inl rfl
  · exact Or.inr ⟨_, rfl⟩

theorem sealPage_szInv (w : World) (o : Out) (d : Nat) (h : SzInv w) : SzInv (sealPage w o d).1 := by
  unfold SzInv World.nDevs at *
  rw [sealPage_devs, sealPage_dmeta]
  rcases sealPage_omet w o d with h1 | ⟨x, h1⟩ <;> rw [h1]
  · exact h
  · rw [size_set32, size_set32]; exact h

theorem sealPage_omInv (w : World) (o : Out) (d : Nat) (h : OmInv w) (hs : SzInv w) : OmInv (sealPage w o d).1 := by
  unfold OmInv SzInv World.nDevs at *
  rw [sealPage_devs]
  intro d' hd'
  simp only [World.omCount, World.seq, omFirst] at *
  rw [sealPage_dmeta]
  have hm : omStride * d' + 32 ≤ w.omet.size := by
    have := Nat.mul_le_mul_left omStride (show d' + 1 ≤ w.devs.size by omega); unfold omStride at *; omega
  rcases sealPage_omet w o d with h1 | ⟨x, h1⟩ <;> rw [h1]
  · exact h d' hd'
  · by_cases hdd : d' = d
    · subst hdd; left
      unfold omStride at *
      rw [rd32_set32_ne _ _ _ _ (by omega), rd32_set32_self _ _ _ (by omega)]
    · unfold omStride at *
      rw [rd32_set32_ne _ _ _ _ (by omega), rd32_set32_ne _ _ _ _ (by omega), rd32_set32_ne _ _ _ _ (by omega),
        rd32_set32_ne _ _ _ _ (by omega)]
      exact h d' hd'

/-- The world `appendReading` builds before a possible seal satisfies the invariants. -/
theorem om_shape (v W' : World) (d : Nat) (j s1 : UInt32) (s2 s3 X : UInt64)
    (hd : d < v.nDevs) (h : OmInv v) (hs : SzInv v)
    (hv : W'.devs = v.devs)
    (ho : W'.omet = set32 (if (rd32 v.omet (omStride * d + 4) == 0) = true then
          set64 (set64 (set32 (set32 (set32 v.omet (omStride * d) (rd32 v.dmeta (dmetaStride * d + 4))) (omStride * d + 8) j)
            (omStride * d + 12) s1) (omStride * d + 16) s2) (omStride * d + 24) s3
        else v.omet) (omStride * d + 4) (rd32 v.omet (omStride * d + 4) + 1))
    (hdm : W'.dmeta = set64 (set32 v.dmeta (dmetaStride * d + 4) (rd32 v.dmeta (dmetaStride * d + 4) + 1))
        (dmetaStride * d + 8) X) :
    OmInv W' ∧ SzInv W' := by
  unfold OmInv SzInv World.nDevs at *
  rw [hv]
  have hm : omStride * d + 32 ≤ v.omet.size := by
    have := Nat.mul_le_mul_left omStride (show d + 1 ≤ v.devs.size by omega); unfold omStride at *; omega
  have hdz : dmetaStride * d + 16 ≤ v.dmeta.size := by
    have := Nat.mul_le_mul_left dmetaStride (show d + 1 ≤ v.devs.size by omega); unfold dmetaStride at *; omega
  refine ⟨fun d' hd' => ?_, ?_, ?_⟩
  · unfold World.omCount World.seq omFirst at *
    rw [ho, hdm]
    have hm' : omStride * d' + 32 ≤ v.omet.size := by
      have := Nat.mul_le_mul_left omStride (show d' + 1 ≤ v.devs.size by omega); unfold omStride at *; omega
    unfold omStride dmetaStride at *
    by_cases hdd : d' = d
    · subst hdd; right
      rw [rd32_set32_self _ _ _ (by split <;> (try simp only [size_set32, size_set64]) <;> omega),
        rd32_set32_ne _ _ _ _ (by omega), rd32_set64_ne _ _ _ _ (by omega), rd32_set32_self _ _ _ (by omega)]
      split
      · next hc =>
        rw [rd32_set64_ne _ _ _ _ (by omega), rd32_set64_ne _ _ _ _ (by omega), rd32_set32_ne _ _ _ _ (by omega),
          rd32_set32_ne _ _ _ _ (by omega), rd32_set32_self _ _ _ (by omega)]
        have : rd32 v.omet (32 * d' + 4) = 0 := by simpa using hc
        rw [this]; simp
      · next hc =>
        have hne : rd32 v.omet (32 * d' + 4) ≠ 0 := by simpa using hc
        rcases h d' hd' with h0 | h1
        · exact absurd h0 hne
        · rw [← h1]; ac_rfl
    · have hsep : 32 * d' + 32 ≤ 32 * d ∨ 32 * d + 32 ≤ 32 * d' := by omega
      rw [rd32_set32_ne _ _ _ _ (by omega), rd32_set32_ne _ _ _ _ (by omega),
        rd32_set64_ne _ _ _ _ (by omega), rd32_set32_ne _ _ _ _ (by omega)]
      split
      · rw [rd32_set64_ne _ _ _ _ (by omega), rd32_set64_ne _ _ _ _ (by omega), rd32_set32_ne _ _ _ _ (by omega),
          rd32_set32_ne _ _ _ _ (by omega), rd32_set32_ne _ _ _ _ (by omega),
          rd32_set64_ne _ _ _ _ (by omega), rd32_set64_ne _ _ _ _ (by omega), rd32_set32_ne _ _ _ _ (by omega),
          rd32_set32_ne _ _ _ _ (by omega), rd32_set32_ne _ _ _ _ (by omega)]
        exact h d' hd'
      · exact h d' hd'
  · rw [ho]; split <;> simp only [size_set32, size_set64] <;> exact hs.1
  · rw [hdm, size_set64, size_set32]; exact hs.2

theorem appendReading_omInv (v : World) (o : Out) (d : Nat) (pt : ByteArray) (now ms : UInt64)
    (hd : d < v.nDevs) (h : OmInv v) (hs : SzInv v) :
    OmInv (appendReading v o d pt now ms).1 ∧ SzInv (appendReading v o d pt now ms).1 := by
  have A := fun W' => om_shape v W' d v.jseg
    ((rd32 v.omet (omStride * d + 12) &&& 2147483647) |||
      (if ((Codec.encodeRecord v.enc (Codec.stride * d) pt 0 (rd64 v.dmeta (dmetaStride * d + 8)).toInt64).1.get! 0 &&& 1 == 1) = true
        then 2147483648 else 0))
    now (rd64 pt 0).toInt64.toUInt64 (rd64 pt 0).toInt64.toUInt64 hd h hs
  unfold appendReading
  dsimp only
  split
  · refine ⟨sealPage_omInv _ _ _ ?_ ?_, sealPage_szInv _ _ _ ?_⟩
    · refine (A _ ?_ ?_ ?_).1 <;> rfl
    · refine (A _ ?_ ?_ ?_).2 <;> rfl
    · refine (A _ ?_ ?_ ?_).2 <;> rfl
  · refine A _ ?_ ?_ ?_ <;> rfl

theorem sealWhere_J2_devs (now : UInt64) (all : Bool) (fuel : Nat) (w : World) (o : Out) (d : Nat) :
    (sealWhere w o now all d fuel).1.devs = w.devs := by
  induction fuel generalizing w o d with
  | zero => rfl
  | succ f ih =>
    unfold sealWhere
    split
    · dsimp only
      split
      · rw [ih, sealPage_devs]
      · exact ih _ _ _
    · rfl

theorem sealWhere_omInv (now : UInt64) (all : Bool) : ∀ (fuel : Nat) (w : World) (o : Out) (d : Nat),
    OmInv w → SzInv w → OmInv (sealWhere w o now all d fuel).1 ∧ SzInv (sealWhere w o now all d fuel).1 := by
  intro fuel
  induction fuel with
  | zero => intro w o d h hs; exact ⟨h, hs⟩
  | succ f ih =>
    intro w o d h hs
    unfold sealWhere
    split
    · dsimp only
      split
      · exact ih _ _ _ (sealPage_omInv w o d h hs) (sealPage_szInv w o d hs)
      · exact ih w o (d + 1) h hs
    · exact ⟨h, hs⟩

theorem bumpSeg_om (w : World) (q : Bool) : (bumpSeg w q).omet = w.omet ∧ (bumpSeg w q).dmeta = w.dmeta ∧
    (bumpSeg w q).devs = w.devs := by
  unfold bumpSeg; split <;> exact ⟨rfl, rfl, rfl⟩

theorem raiseLow_om (w : World) : (raiseLow w).omet = w.omet ∧ (raiseLow w).dmeta = w.dmeta ∧ (raiseLow w).devs = w.devs := by
  unfold raiseLow; dsimp only; split <;> exact ⟨rfl, rfl, rfl⟩

set_option maxRecDepth 10000 in
theorem scan_omInv (w : World) (o : Out) (now ms : UInt64) (h : OmInv w) (hs : SzInv w) :
    OmInv (scan w o now ms).1 ∧ SzInv (scan w o now ms).1 := by
  unfold scan
  split
  · exact ⟨h, hs⟩
  · dsimp only
    have := sealWhere_omInv now (decide (ms - w.lastDataMs ≥ quietMs)) (({ w with nextScanMs := ms + 1000 } : World).nDevs)
      { w with nextScanMs := ms + 1000 } o 0 h hs
    generalize sealWhere _ _ _ _ _ _ = r at this
    unfold OmInv SzInv World.nDevs World.omCount World.seq omFirst at *
    rw [(raiseLow_om _).1, (raiseLow_om _).2.1, (raiseLow_om _).2.2, (bumpSeg_om _ _).1, (bumpSeg_om _ _).2.1,
      (bumpSeg_om _ _).2.2]
    exact this

/-- **OmInv over runs.** Any interleaving of accepted readings (for registered devices) and scan
    ticks keeps the open-page count invariant. -/
theorem fullRun_omInv : ∀ (steps : List Step) (v : World) (o : Out), OmInv v → SzInv v →
    (∀ x ∈ steps, x.devLt v.nDevs) → OmInv (fullRun v o steps).1 ∧ SzInv (fullRun v o steps).1 := by
  intro steps
  induction steps with
  | nil => intro v o h hs _; exact ⟨h, hs⟩
  | cons x t ih =>
    intro v o h hs hall
    cases x with
    | tick now ms =>
      obtain ⟨a, b⟩ := scan_omInv v o now ms h hs
      have hn : (scan v o now ms).1.nDevs = v.nDevs := by
        unfold scan; split
        · rfl
        · dsimp only; unfold World.nDevs
          rw [(raiseLow_om _).2.2, (bumpSeg_om _ _).2.2, (sealWhere_J2_devs _ _ _ _ _ _)]
      show OmInv (fullRun (scan v o now ms).1 (scan v o now ms).2 t).1 ∧ SzInv (fullRun (scan v o now ms).1 (scan v o now ms).2 t).1
      exact ih _ _ a b (fun y hy => by rw [hn]; exact hall y (by simp [hy]))
    | rd e pt now ms =>
      have he : e < v.nDevs := hall (.rd e pt now ms) (by simp)
      obtain ⟨a, b⟩ := appendReading_omInv v o e pt now ms he h hs
      have hn : (appendReading v o e pt now ms).1.nDevs = v.nDevs := by unfold World.nDevs; rw [appendReading_devs]
      show OmInv (fullRun (appendReading v o e pt now ms).1 (appendReading v o e pt now ms).2 t).1 ∧
        SzInv (fullRun (appendReading v o e pt now ms).1 (appendReading v o e pt now ms).2 t).1
      exact ih _ _ a b (fun y hy => by rw [hn]; exact hall y (by simp [hy]))

/-! The index entry `sealPage` writes -/

def idxEnt (d first cnt flags : UInt32) (off : UInt64) (len crc : UInt32) (fts lts : UInt64) : ByteArray :=
  push64 (push64 (push32 (push32 (push64 (push32 (push32 (push32 (push32 .empty d) first) cnt) flags) off) len) crc) fts) lts

theorem push32_app (X A : ByteArray) (v : UInt32) : push32 (X ++ A) v = X ++ push32 A v := by
  unfold push32; simp only [push_append]

theorem push64_app (X A : ByteArray) (v : UInt64) : push64 (X ++ A) v = X ++ push64 A v := by
  unfold push64; rw [push32_app, push32_app]

theorem rd32_push32_at (b : ByteArray) (v : UInt32) (i : Nat) (h : i = b.size) : rd32 (push32 b v) i = v := by
  subst h; exact rd32_push32_eq b v

theorem size_push64' (b : ByteArray) (v : UInt64) : (push64 b v).size = b.size + 8 := by
  unfold push64; rw [size_push32, size_push32]

theorem rd32_push64_lt (b : ByteArray) (v : UInt64) (i : Nat) (h : i + 4 ≤ b.size) : rd32 (push64 b v) i = rd32 b i := by
  unfold push64; rw [rd32_push32_lt _ _ _ (by rw [size_push32]; omega), rd32_push32_lt _ _ _ h]

theorem u64_split (v : UInt64) : v.toUInt32.toUInt64 ||| ((v >>> 32).toUInt32.toUInt64 <<< 32) = v := by
  bv_decide

theorem rd64_push64_at (b : ByteArray) (v : UInt64) (i : Nat) (h : i = b.size) : rd64 (push64 b v) i = v := by
  subst h
  unfold rd64 push64
  rw [rd32_push32_lt _ _ _ (by rw [size_push32]; omega), rd32_push32_at _ _ _ rfl, rd32_push32_at _ _ _ (by rw [size_push32])]
  exact u64_split v

theorem rd64_push64_lt (b : ByteArray) (v : UInt64) (i : Nat) (h : i + 8 ≤ b.size) : rd64 (push64 b v) i = rd64 b i := by
  unfold rd64; rw [rd32_push64_lt _ _ _ (by omega), rd32_push64_lt _ _ _ (by omega)]

theorem rd64_push32_lt (b : ByteArray) (v : UInt32) (i : Nat) (h : i + 8 ≤ b.size) : rd64 (push32 b v) i = rd64 b i := by
  unfold rd64; rw [rd32_push32_lt _ _ _ (by omega), rd32_push32_lt _ _ _ (by omega)]

theorem idxEnt_fields (d first cnt flags : UInt32) (off : UInt64) (len crc : UInt32) (fts lts : UInt64) :
    let E := idxEnt d first cnt flags off len crc fts lts
    E.size = 48 ∧ rd32 E 0 = d ∧ rd32 E 4 = first ∧ rd32 E 8 = cnt ∧ rd64 E 16 = off ∧ rd32 E 24 = len ∧
      rd64 E 40 = lts := by
  intro E
  have z : ∀ (b : ByteArray) (v : UInt32), (push32 b v).size = b.size + 4 := size_push32
  have z' : ∀ (b : ByteArray) (v : UInt64), (push64 b v).size = b.size + 8 := size_push64'
  refine ⟨by simp [E, idxEnt, z, z'], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try simp only [E, idxEnt])
  · rw [rd32_push64_lt _ _ _ (by simp [z, z']), rd32_push64_lt _ _ _ (by simp [z, z']), rd32_push32_lt _ _ _ (by simp [z, z']), rd32_push32_lt _ _ _ (by simp [z, z']), rd32_push64_lt _ _ _ (by simp [z, z']), rd32_push32_lt _ _ _ (by simp [z, z']), rd32_push32_lt _ _ _ (by simp [z, z']), rd32_push32_lt _ _ _ (by simp [z, z'])]
    exact rd32_push32_at _ _ _ (by simp)
  · rw [rd32_push64_lt _ _ _ (by simp [z, z']), rd32_push64_lt _ _ _ (by simp [z, z']), rd32_push32_lt _ _ _ (by simp [z, z']), rd32_push32_lt _ _ _ (by simp [z, z']), rd32_push64_lt _ _ _ (by simp [z, z']), rd32_push32_lt _ _ _ (by simp [z, z']), rd32_push32_lt _ _ _ (by simp [z, z'])]
    exact rd32_push32_at _ _ _ (by simp [z])
  · rw [rd32_push64_lt _ _ _ (by simp [z, z']), rd32_push64_lt _ _ _ (by simp [z, z']), rd32_push32_lt _ _ _ (by simp [z, z']), rd32_push32_lt _ _ _ (by simp [z, z']), rd32_push64_lt _ _ _ (by simp [z, z']), rd32_push32_lt _ _ _ (by simp [z, z'])]
    exact rd32_push32_at _ _ _ (by simp [z])
  · rw [rd64_push64_lt _ _ _ (by simp [z, z']), rd64_push64_lt _ _ _ (by simp [z, z']),
      rd64_push32_lt _ _ _ (by simp [z, z']), rd64_push32_lt _ _ _ (by simp [z, z'])]
    exact rd64_push64_at _ _ _ (by simp [z])
  · rw [rd32_push64_lt _ _ _ (by simp [z, z']), rd32_push64_lt _ _ _ (by simp [z, z']),
      rd32_push32_lt _ _ _ (by simp [z, z'])]
    exact rd32_push32_at _ _ _ (by simp [z, z'])
  · exact rd64_push64_at _ _ _ (by simp [z, z'])

/-- **The index entry of a seal.** Sealing a non-empty open page appends to `pages.idx` one
    48-byte entry naming the device, with `firstSeq` = the page's first record number, `cnt` = its
    record count, `off`/`len` = where the page goes in `pages.dat`, and `lastTs` = the device's
    `lastTs`; the page bytes are appended to the `pages.dat` output at `off`. -/
theorem sealPage_entry (w : World) (o : Out) (d : Nat) (hc : w.omCount d ≠ 0) :
    ∃ flags crc fts, (sealPage w o d).2.pidx = o.pidx ++ idxEnt d.toUInt32 (omFirst w d) (w.omCount d) flags
        (w.pagesSize + o.pages.size).toUInt64 (w.opens[d]!).size.toUInt32 crc fts (rd64 w.dmeta (dmetaStride * d + 8)) ∧
      (sealPage w o d).2.pages = o.pages ++ w.opens[d]! := by
  unfold sealPage
  dsimp only
  have hc' : (rd32 w.omet (omStride * d + 4) == 0) = false := by simpa [World.omCount] using hc
  simp only [hc', Bool.false_eq_true, ite_false]
  refine ⟨rd32 w.omet (omStride * d + 12) >>> 31, crc32c w.opens[d]! 0 w.opens[d]!.size.toUSize 0,
    rd64 w.omet (omStride * d + 24), ?_, by simp [pushSlice_all]⟩
  conv => lhs; rw [show o.pidx = o.pidx ++ ByteArray.empty by simp]
  simp only [push32_app, push64_app, idxEnt, omFirst, World.omCount]

/-- After a seal the device's sealed count (`seq - omCount`) is `firstSeq + cnt` of the entry,
    i.e. its `seq`; `seq` and `lastTs` are unchanged. -/
theorem sealPage_sealed (w : World) (o : Out) (d : Nat) (h : OmInv w) (hs : SzInv w) (hd : d < w.nDevs)
    (hc : w.omCount d ≠ 0) :
    omFirst w d + w.omCount d = w.seq d ∧ (sealPage w o d).1.omCount d = 0 ∧
      (sealPage w o d).1.seq d = w.seq d ∧ (sealPage w o d).1.lastTs d = w.lastTs d := by
  refine ⟨(h d hd).resolve_left hc, ?_, by simp [World.seq, sealPage_dmeta], by simp [World.lastTs, sealPage_dmeta]⟩
  have hm : omStride * d + 32 ≤ w.omet.size := by
    have := Nat.mul_le_mul_left omStride (show d + 1 ≤ w.nDevs by omega); rw [hs.1] at this; unfold omStride at *; omega
  have hc' : (rd32 w.omet (omStride * d + 4) == 0) = false := by simpa [World.omCount] using hc
  rcases sealPage_omet w o d with h1 | ⟨x, h1⟩
  · exfalso
    have : ∃ x, (sealPage w o d).1.omet = set32 (set32 w.omet (omStride * d + 4) 0) (omStride * d + 12) x := by
      unfold sealPage; dsimp only; simp only [hc', Bool.false_eq_true, ite_false]; exact ⟨_, rfl⟩
    obtain ⟨x, hx⟩ := this
    rw [hx] at h1
    apply hc
    unfold World.omCount
    rw [← h1]; unfold omStride at *
    rw [rd32_set32_ne _ _ _ _ (by omega), rd32_set32_self _ _ _ (by omega)]
  · unfold World.omCount; rw [h1]; unfold omStride at *
    rw [rd32_set32_ne _ _ _ _ (by omega), rd32_set32_self _ _ _ (by omega)]

theorem rd32_mid (P E Q : ByteArray) (j : Nat) (h : j + 4 ≤ E.size) : rd32 (P ++ E ++ Q) (P.size + j) = rd32 E j := by
  rw [rd32_append_left _ _ _ (by simp [ByteArray.size_append]; omega), rd32_append_right]

theorem rd64_mid (P E Q : ByteArray) (j : Nat) (h : j + 8 ≤ E.size) : rd64 (P ++ E ++ Q) (P.size + j) = rd64 E j := by
  unfold rd64; rw [rd32_mid _ _ _ _ (by omega), show P.size + j + 4 = P.size + (j + 4) by omega, rd32_mid _ _ _ _ (by omega)]

/-- **Applying a seal's index entry continues the chain.** If the recovering world's `seq` for the
    device is the entry's `firstSeq` (the device's sealed count before that seal), applying the
    entry wherever it sits in `pages.idx` (page inside `pages.dat`) sets `seq` to `firstSeq + cnt`
    and `lastTs` to the entry's `lastTs`: the live values right after the seal. -/
theorem apply_seal_entry (W : World) (P Q : ByteArray) (pdSize d : Nat) (first cnt flags : UInt32) (off : UInt64)
    (len crc : UInt32) (fts lts : UInt64)
    (hd : d < W.nDevs) (hd32 : d < 2 ^ 32) (hc : cnt ≠ 0) (hpd : off.toNat + len.toNat ≤ pdSize)
    (hs : W.seq d = first) (hsz : dmetaStride * d + dmetaStride ≤ W.dmeta.size) :
    let idx := P ++ idxEnt d.toUInt32 first cnt flags off len crc fts lts ++ Q
    let r := applyIdxEntry W idx P.size pdSize
    r.2 = true ∧ r.1.seq d = first + cnt ∧ r.1.lastTs d = lts.toInt64 ∧
      (∀ d', d' ≠ d → r.1.seq d' = W.seq d' ∧ r.1.lastTs d' = W.lastTs d') ∧ r.1.opens = W.opens ∧
      r.1.devs = W.devs ∧ r.1.dmeta.size = W.dmeta.size := by
  intro idx r
  obtain ⟨z, f0, f4, f8, f16, f24, f40⟩ := idxEnt_fields d.toUInt32 first cnt flags off len crc fts lts
  have g0 : rd32 idx P.size = d.toUInt32 := by
    have := rd32_mid P (idxEnt d.toUInt32 first cnt flags off len crc fts lts) Q 0 (by omega)
    rw [Nat.add_zero] at this; rw [this, f0]
  have g4 : rd32 idx (P.size + 4) = first := by rw [rd32_mid _ _ _ _ (by omega), f4]
  have g8 : rd32 idx (P.size + 8) = cnt := by rw [rd32_mid _ _ _ _ (by omega), f8]
  have g16 : rd64 idx (P.size + 16) = off := by rw [rd64_mid _ _ _ _ (by omega), f16]
  have g24 : rd32 idx (P.size + 24) = len := by rw [rd32_mid _ _ _ _ (by omega), f24]
  have g40 : rd64 idx (P.size + 40) = lts := by rw [rd64_mid _ _ _ _ (by omega), f40]
  have hdn : d.toUInt32.toNat = d := by simp; omega
  have hgood : ((decide ((rd32 idx P.size).toNat ≥ W.nDevs) || decide ((rd64 idx (P.size + 16)).toNat +
      (rd32 idx (P.size + 24)).toNat > pdSize) || rd32 idx (P.size + 8) == 0) = false) := by
    rw [g0, g16, g24, g8, hdn]
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
    refine ⟨⟨by omega, by omega⟩, by simpa using hc⟩
  have hs' : rd32 idx (P.size + 4) = W.seq (rd32 idx P.size).toNat := by rw [g4, g0, hdn, hs]
  have := applyIdxEntry_ok W idx P.size pdSize hgood hs' (by rw [g0, hdn]; exact hsz)
  simp only [g0, g4, g8, g40, hdn] at this
  exact this

/-- **(a) The chain, one seal.** Live: device `d` seals a non-empty page. Recovery: a world whose
    `seq` for `d` is the live sealed count before that seal (`omFirst`) applies the entry the seal
    wrote (anywhere in `pages.idx`, its page durable in `pages.dat`). Afterwards the recovered `seq`
    and `lastTs` of `d` equal the live ones right after the seal, and its sealed count matched the
    entry (`applyIdx` goes on). -/
theorem seal_then_apply (w : World) (o : Out) (d : Nat) (W : World) (P Q : ByteArray) (pdSize : Nat)
    (h : OmInv w) (hs : SzInv w) (hd : d < w.nDevs) (hc : w.omCount d ≠ 0)
    (hdW : d < W.nDevs) (hd32 : d < 2 ^ 32) (hWz : dmetaStride * d + dmetaStride ≤ W.dmeta.size)
    (hrec : W.seq d = omFirst w d) :
    ∃ E, (sealPage w o d).2.pidx = o.pidx ++ E ∧
      (((w.pagesSize + o.pages.size).toUInt64).toNat + (w.opens[d]!).size.toUInt32.toNat ≤ pdSize →
        let r := applyIdxEntry W (P ++ E ++ Q) P.size pdSize
        r.2 = true ∧ r.1.seq d = (sealPage w o d).1.seq d ∧ r.1.lastTs d = (sealPage w o d).1.lastTs d ∧
          (∀ d', d' ≠ d → r.1.seq d' = W.seq d' ∧ r.1.lastTs d' = W.lastTs d')) := by
  obtain ⟨flags, crc, fts, hp, _⟩ := sealPage_entry w o d hc
  obtain ⟨hsum, _, hseq, hlts⟩ := sealPage_sealed w o d h hs hd hc
  refine ⟨_, hp, fun hpd => ?_⟩
  obtain ⟨r1, r2, r3, r4, _⟩ := apply_seal_entry W P Q pdSize d (omFirst w d) (w.omCount d) flags _ _ crc fts
    (rd64 w.dmeta (dmetaStride * d + 8)) hdW hd32 hc hpd hrec hWz
  exact ⟨r1, by rw [r2, hseq, hsum], by rw [r3, hlts]; rfl, r4⟩

/-- **(b′) Registration keeps `OmInv`/`SzInv`.** A new device starts with an empty open page
    (zeroed `omet` slot); re-registration only rewrites the token field of `dmeta`. -/
theorem applyEvent_omInv (w : World) (ev : Event) (h : OmInv w) (hs : SzInv w) :
    OmInv (w.applyEvent ev) ∧ SzInv (w.applyEvent ev) := by
  cases ev with
  | signup email salt hash =>
    simp only [World.applyEvent]
    by_cases hc : w.emails.contains email = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]; exact ⟨h, hs⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]; exact ⟨h, hs⟩
  | tokNew owner secret name => exact ⟨h, hs⟩
  | tokRevoke t => exact ⟨h, hs⟩
  | devReg srno tok key lat lon name =>
    simp only [World.applyEvent]
    split
    · next d _ =>
      unfold OmInv SzInv World.nDevs World.omCount World.seq omFirst at *
      dsimp only
      simp only [Array.size_modify]
      refine ⟨fun d' hd' => ?_, hs.1, by rw [size_set32]; exact hs.2⟩
      unfold dmetaStride at *
      rw [rd32_set32_ne _ _ _ _ (by omega)]
      exact h d' hd'
    · unfold OmInv SzInv World.nDevs World.omCount World.seq omFirst at *
      dsimp only
      have hz : (ByteArray.mk (Array.replicate omStride (0 : UInt8))).size = omStride := by
        show (Array.replicate omStride (0 : UInt8)).size = omStride; simp
      have hp : ∀ (b : ByteArray), (push64 (push32 (push32 b tok.toUInt32) 0) (0x8000000000000000 : UInt64)).size = b.size + 16 := by
        intro b; rw [size_push64', size_push32, size_push32]
      refine ⟨fun d' hd' => ?_, by simp only [Array.size_push, ByteArray.size_append, hz]; rw [← hs.1]; unfold omStride; omega,
        by rw [hp, Array.size_push]; unfold dmetaStride at *; omega⟩
      simp only [Array.size_push] at hd'
      by_cases hn : d' = w.devs.size
      · subst hn; left
        rw [hs.1, rd32_append_right]
        exact rd32_zeros omStride 4 (by unfold omStride; omega)
      · have hlt : d' < w.devs.size := by omega
        have hm : omStride * d' + 32 ≤ w.omet.size := by
          have := Nat.mul_le_mul_left omStride (show d' + 1 ≤ w.devs.size by omega); rw [hs.1] at this; unfold omStride at *; omega
        have hdm : dmetaStride * d' + 16 ≤ w.dmeta.size := by
          have := Nat.mul_le_mul_left dmetaStride (show d' + 1 ≤ w.devs.size by omega); unfold dmetaStride at *; omega
        unfold omStride dmetaStride at *
        rw [rd32_append_left _ _ _ (by omega), rd32_append_left _ _ _ (by omega),
          rd32_push64_lt _ _ _ (by rw [size_push32, size_push32]; omega), rd32_push32_lt _ _ _ (by rw [size_push32]; omega),
          rd32_push32_lt _ _ _ (by omega)]
        exact h d' hlt

end Ledger.Proofs
