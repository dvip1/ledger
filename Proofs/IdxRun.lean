import Proofs.Chain
import Proofs.Crash
/-! # (a′) The index chain over a whole run

`Rel W v`: the recovering world `W` (built by `applyIdx`) agrees with the live world `v` on what
the sealed pages say: for each device, `W.seq` is the live *sealed count* (`seq - omCount`, i.e.
`seq` when the open page is empty and `omFirst` otherwise), and when the open page is empty
`W.lastTs` is the live `lastTs`.

`Chains pd w o w' o'`: going from live `(w, o)` to `(w', o')` appended `k` index entries `E` to
the batch's `pages.idx` bytes, and applying those `k` entries (wherever they sit, at an entry
boundary, with every page inside the first `pd` bytes of `pages.dat`) from any `W` with
`Rel W w` succeeds and ends in a world related to `w'`. It is reflexive and transitive, and holds
for `sealPage`, `appendReading`, `sealWhere`, `scan` and whole runs (`fullRun_chains`).

`applyN` applies `k` entries from entry number `i`; `applyIdx_applyN` says `recover`'s
`applyIdx` computes the same world when all of them are valid. -/
set_option linter.unusedSimpArgs false

namespace Ledger.Proofs
open Ledger

/-- Apply `k` index entries from entry number `i`, stopping at the first invalid one. -/
def applyN (w : World) (idx : ByteArray) (pd : Nat) (i : Nat) : Nat → World × Bool
  | 0 => (w, true)
  | k+1 =>
    if (applyIdxEntry w idx (idxEntry * i) pd).2 then applyN (applyIdxEntry w idx (idxEntry * i) pd).1 idx pd (i + 1) k
    else ((applyIdxEntry w idx (idxEntry * i) pd).1, false)

/-- **Split.** Entries `i..i+k1+k2` = entries `i..i+k1`, then `i+k1..i+k1+k2`, when the first part
    all succeeds. -/
theorem applyN_add (idx : ByteArray) (pd : Nat) : ∀ (k1 k2 : Nat) (w : World) (i : Nat),
    (applyN w idx pd i k1).2 = true →
    applyN w idx pd i (k1 + k2) = applyN (applyN w idx pd i k1).1 idx pd (i + k1) k2 := by
  intro k1
  induction k1 with
  | zero => intro k2 w i _; simp [applyN]
  | succ k ih =>
    intro k2 w i h
    rw [show k + 1 + k2 = (k + k2) + 1 by omega]
    simp only [applyN] at h ⊢
    split at h
    · next hc => rw [if_pos hc, if_pos hc, ih k2 _ _ h, show i + 1 + k = i + (k + 1) by omega]
    · simp at h

/-- `recover`'s `applyIdx` over entries `i..n` computes `applyN`'s world and reaches `n` when
    every entry is valid. -/
theorem applyIdx_applyN (idx : ByteArray) (pd n : Nat) : ∀ (fuel : Nat) (w : World) (i m : Nat),
    i ≤ n → n ≤ i + fuel → (applyN w idx pd i (n - i)).2 = true →
    (applyIdx w idx pd i n m fuel).1 = (applyN w idx pd i (n - i)).1 ∧ (applyIdx w idx pd i n m fuel).2.1 = n := by
  intro fuel
  induction fuel with
  | zero =>
    intro w i m h1 h2 _
    have : i = n := by omega
    subst this; simp [applyIdx, applyN]
  | succ f ih =>
    intro w i m h1 h2 h3
    by_cases hin : i = n
    · subst hin; simp [applyIdx, applyN]
    · obtain ⟨j, hj⟩ : ∃ j, n - i = j + 1 := ⟨n - i - 1, by omega⟩
      rw [hj] at h3 ⊢
      simp only [applyN] at h3 ⊢
      unfold applyIdx
      rw [if_neg (by omega)]
      dsimp only
      split at h3
      · next hc =>
        rw [if_pos hc]
        simp only [hc, Bool.not_true, Bool.false_eq_true, ite_false]
        have := ih _ (i + 1) (max m ((rd64 idx (idxEntry * i + 16)).toNat + (rd32 idx (idxEntry * i + 24)).toNat))
          (by omega) (by omega) (by rw [show n - (i + 1) = j by omega]; exact h3)
        rw [show n - (i + 1) = j by omega] at this
        exact this
      · simp at h3

/-- Recovering world `W` vs live world `v`: same device table, `W.seq` = live sealed count,
    `W.lastTs` = live `lastTs` for devices whose open page is empty. -/
def Rel (W v : World) : Prop :=
  W.devs = v.devs ∧ dmetaStride * W.nDevs ≤ W.dmeta.size ∧ v.nDevs < 2 ^ 32 ∧
    ∀ d, d < v.nDevs → W.seq d + v.omCount d = v.seq d ∧ (v.omCount d = 0 → W.lastTs d = v.lastTs d)

/-- Live open pages: one per device, each below `sealBytes`, holding at least as many bytes as
    records (so `omCount` never wraps). -/
def CntInv (v : World) : Prop :=
  v.opens.size = v.nDevs ∧ ∀ d, d < v.nDevs → (v.omCount d).toNat ≤ (v.opens[d]!).size ∧ (v.opens[d]!).size < sealBytes

def Chains (pd : Nat) (w : World) (o : Out) (w' : World) (o' : Out) : Prop :=
  w'.pagesSize = w.pagesSize ∧ o.pages.size ≤ o'.pages.size ∧
  ∃ k E, E.size = idxEntry * k ∧ o'.pidx = o.pidx ++ E ∧
    (w'.pagesSize + o'.pages.size ≤ pd → ∀ W, Rel W w → ∀ (P Q : ByteArray) (i : Nat), P.size = idxEntry * i →
      (applyN W (P ++ E ++ Q) pd i k).2 = true ∧ Rel (applyN W (P ++ E ++ Q) pd i k).1 w')

theorem Chains.refl (pd : Nat) (w : World) (o : Out) : Chains pd w o w o :=
  ⟨rfl, Nat.le_refl _, 0, .empty, rfl, by simp, fun _ W hW P Q i _ => by simp [applyN]; exact hW⟩

theorem Chains.trans {pd : Nat} {w w1 w2 : World} {o o1 o2 : Out} (h1 : Chains pd w o w1 o1)
    (h2 : Chains pd w1 o1 w2 o2) : Chains pd w o w2 o2 := by
  obtain ⟨a1, b1, k1, E1, s1, p1, c1⟩ := h1
  obtain ⟨a2, b2, k2, E2, s2, p2, c2⟩ := h2
  refine ⟨by rw [a2, a1], by omega, k1 + k2, E1 ++ E2, by rw [ByteArray.size_append, s1, s2, Nat.mul_add],
    by rw [p2, p1, ByteArray.append_assoc], fun hpd W hW P Q i hP => ?_⟩
  have hpd1 : w1.pagesSize + o1.pages.size ≤ pd := by rw [a2] at hpd; omega
  obtain ⟨r1, R1⟩ := c1 hpd1 W hW P (E2 ++ Q) i hP
  have hb : P ++ (E1 ++ E2) ++ Q = P ++ E1 ++ (E2 ++ Q) := by simp [ByteArray.append_assoc]
  have hb2 : P ++ E1 ++ (E2 ++ Q) = (P ++ E1) ++ E2 ++ Q := by simp [ByteArray.append_assoc]
  obtain ⟨r2, R2⟩ := c2 hpd _ R1 (P ++ E1) Q (i + k1) (by rw [ByteArray.size_append, hP, s1, Nat.mul_add])
  rw [hb, applyN_add _ _ _ _ _ _ r1, hb2]
  rw [← hb2] at r2 R2 ⊢
  exact ⟨r2, R2⟩

/-! One seal -/

theorem sealPage_pagesSize (w : World) (o : Out) (d : Nat) : (sealPage w o d).1.pagesSize = w.pagesSize := by
  unfold sealPage; dsimp only; split <;> rfl

theorem sealPage_pages_le (w : World) (o : Out) (d : Nat) : o.pages.size ≤ (sealPage w o d).2.pages.size := by
  rcases sealPage_store w o d with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> simp [ByteArray.size_append]

theorem sealPage_noop (w : World) (o : Out) (d : Nat) (hc : w.omCount d = 0) : sealPage w o d = (w, o) := by
  unfold sealPage
  have : (rd32 w.omet (omStride * d + 4) == 0) = true := by simpa [World.omCount] using hc
  simp only [this, ite_true]

theorem sealPage_omCount_ne (w : World) (o : Out) (d e : Nat) (he : e ≠ d) :
    (sealPage w o d).1.omCount e = w.omCount e := by
  unfold World.omCount
  rcases sealPage_omet w o d with h1 | ⟨x, h1⟩ <;> rw [h1]
  unfold omStride
  rw [rd32_set32_ne _ _ _ _ (by rcases Nat.lt_or_gt_of_ne he with h | h <;> omega),
    rd32_set32_ne _ _ _ _ (by rcases Nat.lt_or_gt_of_ne he with h | h <;> omega)]

theorem u32_add_cancel (a b c : UInt32) (h : a + c = b + c) : a = b := by
  have := congrArg (· - c) h; simpa using this

theorem toNat_toUInt64_le (n : Nat) : n.toUInt64.toNat ≤ n := by
  simp [Nat.toUInt64]; exact Nat.mod_le _ _

theorem toNat_toUInt32_le (n : Nat) : n.toUInt32.toNat ≤ n := by
  simp [Nat.toUInt32]; exact Nat.mod_le _ _

/-- **(a′) One seal.** `sealPage` chains: its index entry, applied from a related world, gives a
    world related to the live one after the seal. -/
theorem sealPage_chains (pd : Nat) (w : World) (o : Out) (d : Nat) (hd : d < w.nDevs) (h : OmInv w) (hs : SzInv w) :
    Chains pd w o (sealPage w o d).1 (sealPage w o d).2 := by
  by_cases hc : w.omCount d = 0
  · rw [sealPage_noop w o d hc]; exact Chains.refl pd w o
  obtain ⟨flags, crc, fts, hp, hpg⟩ := sealPage_entry w o d hc
  obtain ⟨hsum, hz, hseq, hlts⟩ := sealPage_sealed w o d h hs hd hc
  refine ⟨sealPage_pagesSize w o d, sealPage_pages_le w o d, 1, _, (idxEnt_fields _ _ _ _ _ _ _ _ _).1, hp,
    fun hpd W hW P Q i hP => ?_⟩
  obtain ⟨hdv, hwz, h32, hR⟩ := hW
  have hdW : d < W.nDevs := by unfold World.nDevs at *; rw [hdv]; exact hd
  have hWz : dmetaStride * d + dmetaStride ≤ W.dmeta.size := by
    have := Nat.mul_le_mul_left dmetaStride (show d + 1 ≤ W.nDevs by omega)
    rw [Nat.mul_add, Nat.mul_one] at this; omega
  have hrec : W.seq d = omFirst w d := u32_add_cancel _ _ (w.omCount d) (by rw [(hR d hd).1, hsum])
  have hpd' : ((w.pagesSize + o.pages.size).toUInt64).toNat + (w.opens[d]!).size.toUInt32.toNat ≤ pd := by
    rw [sealPage_pagesSize, hpg, ByteArray.size_append] at hpd
    have := toNat_toUInt64_le (w.pagesSize + o.pages.size)
    have := toNat_toUInt32_le (w.opens[d]!).size
    omega
  obtain ⟨r1, r2, r3, r4, _, r6, r7⟩ := apply_seal_entry W P Q pd d (omFirst w d) (w.omCount d) flags _ _ crc fts
    (rd64 w.dmeta (dmetaStride * d + 8)) hdW (by omega) hc hpd' hrec hWz
  have hN : applyN W (P ++ idxEnt d.toUInt32 (omFirst w d) (w.omCount d) flags (w.pagesSize + o.pages.size).toUInt64
      (w.opens[d]!).size.toUInt32 crc fts (rd64 w.dmeta (dmetaStride * d + 8)) ++ Q) pd i 1 =
      ((applyIdxEntry W (P ++ idxEnt d.toUInt32 (omFirst w d) (w.omCount d) flags (w.pagesSize + o.pages.size).toUInt64
      (w.opens[d]!).size.toUInt32 crc fts (rd64 w.dmeta (dmetaStride * d + 8)) ++ Q) P.size pd).1, true) := by
    simp only [applyN, ← hP, r1, ite_true]
  rw [hN]
  refine ⟨rfl, ?_, ?_, ?_, fun e he => ?_⟩
  · rw [r6, hdv, sealPage_devs]
  · unfold World.nDevs; rw [r6, r7]; exact hwz
  · unfold World.nDevs; rw [sealPage_devs]; exact h32
  · have he' : e < w.nDevs := by unfold World.nDevs at *; rw [sealPage_devs] at he; exact he
    by_cases hed : e = d
    · subst hed
      rw [hz, r2, hseq, ← hsum]
      exact ⟨by simp, fun _ => by rw [r3, hlts]; rfl⟩
    · obtain ⟨s1, s2⟩ := r4 e hed
      have hse : (sealPage w o d).1.seq e = w.seq e := by simp [World.seq, sealPage_dmeta]
      have hle : (sealPage w o d).1.lastTs e = w.lastTs e := by simp [World.lastTs, sealPage_dmeta]
      rw [s1, s2, hse, hle, sealPage_omCount_ne w o d e hed]
      exact hR e he'

/-! One reading -/

/-- What `appendReading` does to the counters before a possible seal. -/
theorem pre_facts (v W' : World) (d : Nat) (s0 j s1 : UInt32) (s2 s3 X : UInt64)
    (hd : d < v.nDevs) (hs : SzInv v) (hv : W'.devs = v.devs)
    (ho : W'.omet = set32 (if (rd32 v.omet (omStride * d + 4) == 0) = true then
          set64 (set64 (set32 (set32 (set32 v.omet (omStride * d) s0) (omStride * d + 8) j)
            (omStride * d + 12) s1) (omStride * d + 16) s2) (omStride * d + 24) s3
        else v.omet) (omStride * d + 4) (rd32 v.omet (omStride * d + 4) + 1))
    (hdm : W'.dmeta = set64 (set32 v.dmeta (dmetaStride * d + 4) (rd32 v.dmeta (dmetaStride * d + 4) + 1))
        (dmetaStride * d + 8) X) :
    W'.seq d = v.seq d + 1 ∧ W'.omCount d = v.omCount d + 1 ∧ W'.dmeta.size = v.dmeta.size ∧ W'.nDevs = v.nDevs ∧
      ∀ e, e ≠ d → W'.seq e = v.seq e ∧ W'.lastTs e = v.lastTs e ∧ W'.omCount e = v.omCount e := by
  unfold SzInv World.nDevs at *
  have hm : omStride * d + 32 ≤ v.omet.size := by
    have := Nat.mul_le_mul_left omStride (show d + 1 ≤ v.devs.size by omega); unfold omStride at *; omega
  have hdz : dmetaStride * d + 16 ≤ v.dmeta.size := by
    have := Nat.mul_le_mul_left dmetaStride (show d + 1 ≤ v.devs.size by omega); unfold dmetaStride at *; omega
  have hMs : (if (rd32 v.omet (omStride * d + 4) == 0) = true then
          set64 (set64 (set32 (set32 (set32 v.omet (omStride * d) s0) (omStride * d + 8) j)
            (omStride * d + 12) s1) (omStride * d + 16) s2) (omStride * d + 24) s3
        else v.omet).size = v.omet.size := by split <;> simp only [size_set32, size_set64]
  refine ⟨?_, ?_, by rw [hdm, size_set64, size_set32], by rw [hv], fun e he => ⟨?_, ?_, ?_⟩⟩
  · simp only [World.seq]; rw [hdm]; unfold dmetaStride at *
    rw [rd32_set64_ne _ _ _ _ (by omega), rd32_set32_self _ _ _ (by omega)]
  · simp only [World.omCount]; rw [ho, rd32_set32_self _ _ _ (by rw [hMs]; omega)]
  · simp only [World.seq]; rw [hdm]; unfold dmetaStride at *
    rw [rd32_set64_ne _ _ _ _ (by rcases Nat.lt_or_gt_of_ne he with h | h <;> omega),
      rd32_set32_ne _ _ _ _ (by rcases Nat.lt_or_gt_of_ne he with h | h <;> omega)]
  · simp only [World.lastTs]; rw [hdm]; unfold dmetaStride at *
    rw [rd64_set64_ne _ _ _ _ (by rcases Nat.lt_or_gt_of_ne he with h | h <;> omega)]
    unfold rd64
    rw [rd32_set32_ne _ _ _ _ (by rcases Nat.lt_or_gt_of_ne he with h | h <;> omega),
      rd32_set32_ne _ _ _ _ (by rcases Nat.lt_or_gt_of_ne he with h | h <;> omega)]
  · simp only [World.omCount]; rw [ho]
    have hed := he
    rw [rd32_set32_ne _ _ _ _ (sep d e 4 4 (by omega) (by omega) (Ne.symm hed))]
    split
    · have s0' := sep d e 0 4 (by omega) (by omega) (Ne.symm hed)
      have s8 := sep d e 8 4 (by omega) (by omega) (Ne.symm hed)
      have s12 := sep d e 12 4 (by omega) (by omega) (Ne.symm hed)
      have s16 : omStride * e + 4 + 4 ≤ omStride * d + 16 ∨ omStride * d + 16 + 8 ≤ omStride * e + 4 := by
        unfold omStride; rcases Nat.lt_or_gt_of_ne hed with h | h <;> omega
      have s24 : omStride * e + 4 + 4 ≤ omStride * d + 24 ∨ omStride * d + 24 + 8 ≤ omStride * e + 4 := by
        unfold omStride; rcases Nat.lt_or_gt_of_ne hed with h | h <;> omega
      rw [rd32_set64_ne _ _ _ _ s24, rd32_set64_ne _ _ _ _ s16, rd32_set32_ne _ _ _ _ s12,
        rd32_set32_ne _ _ _ _ s8, rd32_set32_ne _ _ _ _ (by simpa using s0')]
    · rfl

theorem u32_succ_ne_zero (c : UInt32) (h : c.toNat < 4096) : c + 1 ≠ 0 := by
  intro h0
  have := congrArg UInt32.toNat h0
  simp only [UInt32.toNat_add, UInt32.toNat_one, UInt32.toNat_zero] at this
  rw [Nat.mod_eq_of_lt (by omega)] at this
  omega

/-- The world before the seal decision is related to any `W` related to the live world. -/
theorem pre_chains (pd : Nat) (v W' : World) (o O' : Out) (d : Nat) (hd : d < v.nDevs) (hc : CntInv v)
    (f1 : W'.seq d = v.seq d + 1) (f2 : W'.omCount d = v.omCount d + 1) (f4 : W'.nDevs = v.nDevs)
    (f5 : ∀ e, e ≠ d → W'.seq e = v.seq e ∧ W'.lastTs e = v.lastTs e ∧ W'.omCount e = v.omCount e)
    (hdv : W'.devs = v.devs) (hps : W'.pagesSize = v.pagesSize) (hpi : O'.pidx = o.pidx) (hpg : O'.pages = o.pages) :
    Chains pd v o W' O' := by
  refine ⟨hps, by rw [hpg]; exact Nat.le_refl _, 0, .empty, rfl, by rw [hpi]; simp, fun _ W hW P Q i _ => ?_⟩
  simp only [applyN, true_and]
  obtain ⟨a, b, c, r⟩ := hW
  refine ⟨by rw [a, hdv], b, by rw [f4]; exact c, fun e he => ?_⟩
  rw [f4] at he
  by_cases hed : e = d
  · subst hed
    obtain ⟨r1, _⟩ := r e he
    have hlt : (v.omCount e).toNat < 4096 := by have := (hc.2 e he); unfold sealBytes at this; omega
    refine ⟨by rw [f2, f1, ← r1]; ac_rfl, fun h0 => absurd (f2 ▸ h0) (u32_succ_ne_zero _ hlt)⟩
  · obtain ⟨g1, g2, g3⟩ := f5 e hed
    rw [g1, g2, g3]; exact r e he

theorem sealPage_cnt (w : World) (o : Out) (d : Nat) (hd : d < w.nDevs) (h : OmInv w) (hs : SzInv w)
    (hc : w.omCount d ≠ 0) (hsz : w.opens.size = w.nDevs)
    (hoth : ∀ e, e < w.nDevs → e ≠ d → (w.omCount e).toNat ≤ (w.opens[e]!).size ∧ (w.opens[e]!).size < sealBytes) :
    CntInv (sealPage w o d).1 := by
  have hc' : (rd32 w.omet (omStride * d + 4) == 0) = false := by simpa [World.omCount] using hc
  have hop : (sealPage w o d).1.opens = w.opens.set! d (.emptyWithCapacity 4400) := by
    unfold sealPage; dsimp only; simp only [hc', Bool.false_eq_true, ite_false]
  have hn : (sealPage w o d).1.nDevs = w.nDevs := by unfold World.nDevs; rw [sealPage_devs]
  obtain ⟨_, hz, _, _⟩ := sealPage_sealed w o d h hs hd hc
  refine ⟨by rw [hop, hn]; simpa using hsz, fun e he => ?_⟩
  rw [hn] at he
  by_cases hed : e = d
  · subst hed
    rw [hz, hop, Array.getElem!_set!_self _ _ _ (by omega)]
    refine ⟨by simp, ?_⟩
    simp only [sealBytes, ByteArray.emptyWithCapacity]; exact (by decide : 0 < 4096)
  · rw [sealPage_omCount_ne w o d e hed, hop, Array.getElem!_set!_ne _ _ _ _ (Ne.symm hed)]
    exact hoth e he hed

theorem sealPage_cntInv (w : World) (o : Out) (d : Nat) (hd : d < w.nDevs) (h : OmInv w) (hs : SzInv w)
    (hc : CntInv w) : CntInv (sealPage w o d).1 := by
  by_cases h0 : w.omCount d = 0
  · rw [sealPage_noop w o d h0]; exact hc
  · exact sealPage_cnt w o d hd h hs h0 hc.1 (fun e he _ => hc.2 e he)

theorem full_case (pd : Nat) (v : World) (o : Out) (d : Nat) (W1 : World) (O1 : Out) (R : ByteArray)
    (hd : d < v.nDevs) (hc : CntInv v) (i1 : OmInv W1) (i2 : SzInv W1)
    (f1 : W1.seq d = v.seq d + 1) (f2 : W1.omCount d = v.omCount d + 1) (f4 : W1.nDevs = v.nDevs)
    (f5 : ∀ e, e ≠ d → W1.seq e = v.seq e ∧ W1.lastTs e = v.lastTs e ∧ W1.omCount e = v.omCount e)
    (hdv : W1.devs = v.devs) (hps : W1.pagesSize = v.pagesSize) (hpi : O1.pidx = o.pidx) (hpg : O1.pages = o.pages)
    (hop : W1.opens = v.opens.modify d (fun p => pushSlice p R 0 R.size)) :
    Chains pd v o (sealPage W1 O1 d).1 (sealPage W1 O1 d).2 ∧ CntInv (sealPage W1 O1 d).1 := by
  have hd1 : d < W1.nDevs := by rw [f4]; exact hd
  have hlt : (v.omCount d).toNat < 4096 := by have := hc.2 d hd; unfold sealBytes at this; omega
  refine ⟨Chains.trans (pre_chains pd v W1 o O1 d hd hc f1 f2 f4 f5 hdv hps hpi hpg) (sealPage_chains pd _ _ d hd1 i1 i2),
    sealPage_cnt _ _ d hd1 i1 i2 (by rw [f2]; exact u32_succ_ne_zero _ hlt) (by rw [hop, f4, Array.size_modify]; exact hc.1)
    (fun e he hed => ?_)⟩
  rw [(f5 e hed).2.2, hop, getElem!_modify_ne _ _ _ _ (Ne.symm hed)]
  exact hc.2 e (by rw [← f4]; exact he)

theorem nofull_case (pd : Nat) (v : World) (o : Out) (d : Nat) (W1 : World) (O1 : Out) (R : ByteArray)
    (hd : d < v.nDevs) (hc : CntInv v) (hpos : 0 < R.size)
    (f1 : W1.seq d = v.seq d + 1) (f2 : W1.omCount d = v.omCount d + 1) (f4 : W1.nDevs = v.nDevs)
    (f5 : ∀ e, e ≠ d → W1.seq e = v.seq e ∧ W1.lastTs e = v.lastTs e ∧ W1.omCount e = v.omCount e)
    (hdv : W1.devs = v.devs) (hps : W1.pagesSize = v.pagesSize) (hpi : O1.pidx = o.pidx) (hpg : O1.pages = o.pages)
    (hop : W1.opens = v.opens.modify d (fun p => pushSlice p R 0 R.size)) (hnf : ¬ (W1.opens[d]!).size ≥ sealBytes) :
    Chains pd v o W1 O1 ∧ CntInv W1 := by
  refine ⟨pre_chains pd v W1 o O1 d hd hc f1 f2 f4 f5 hdv hps hpi hpg,
    by rw [hop, f4, Array.size_modify]; exact hc.1, fun e he => ?_⟩
  rw [f4] at he
  by_cases hed : e = d
  · subst hed
    have hdo : e < v.opens.size := by rw [hc.1]; exact hd
    have hlt : (v.omCount e).toNat < 4096 := by have := hc.2 e hd; unfold sealBytes at this; omega
    refine ⟨?_, by omega⟩
    rw [hop, getElem!_modify_self _ _ _ hdo, pushSlice_all, ByteArray.size_append, f2, UInt32.toNat_add,
      UInt32.toNat_one, Nat.mod_eq_of_lt (by omega)]
    have := (hc.2 e hd).1
    omega
  · rw [(f5 e hed).2.2, hop, getElem!_modify_ne _ _ _ _ (Ne.symm hed)]
    exact hc.2 e he

/-- **(a′) One reading.** `appendReading` chains (with its seal, if the page fills up) and keeps
    `CntInv`. -/
theorem appendReading_chains (pd : Nat) (v : World) (o : Out) (d : Nat) (pt : ByteArray) (now ms : UInt64)
    (hd : d < v.nDevs) (h : OmInv v) (hs : SzInv v) (hc : CntInv v) :
    Chains pd v o (appendReading v o d pt now ms).1 (appendReading v o d pt now ms).2 ∧
      CntInv (appendReading v o d pt now ms).1 := by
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
  have hpos := encodeRecord_size_pos v.enc (Codec.stride * d) pt 0 (rd64 v.dmeta (dmetaStride * d + 8)).toInt64
  unfold appendReading
  dsimp only
  generalize (Codec.encodeRecord v.enc (Codec.stride * d) pt 0 (rd64 v.dmeta (dmetaStride * d + 8)).toInt64) = RR at A B hpos ⊢
  split
  · apply full_case pd v o d _ _ RR.1 hd hc
    · refine (A _ ?_ ?_ ?_).1 <;> rfl
    · refine (A _ ?_ ?_ ?_).2 <;> rfl
    · refine (B _ ?_ ?_ ?_).1 <;> rfl
    · refine (B _ ?_ ?_ ?_).2.1 <;> rfl
    · refine (B _ ?_ ?_ ?_).2.2.2.1 <;> rfl
    · refine (B _ ?_ ?_ ?_).2.2.2.2 <;> rfl
    all_goals rfl
  · apply nofull_case pd v o d _ _ RR.1 hd hc hpos
    · refine (B _ ?_ ?_ ?_).1 <;> rfl
    · refine (B _ ?_ ?_ ?_).2.1 <;> rfl
    · refine (B _ ?_ ?_ ?_).2.2.2.1 <;> rfl
    · refine (B _ ?_ ?_ ?_).2.2.2.2 <;> rfl
    all_goals first | rfl | assumption

end Ledger.Proofs
