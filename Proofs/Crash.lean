import Proofs.RecoverIdx
/-! # Crash model: journal replay from a recovered world that is ahead of the live journal

After `pages.idx` has been applied, a recovered device's `seq`/`lastTs` equal the live device's
after its last sealed record, which is in general *later* than the start of the retained journal.
Replay then skips that device's journal records until the live trajectory reaches the recovered
state (`seq` mismatch), and applies every record from there on.

`StatusK w D rs d k`: the recovered world `w` matches the live `dmeta` trajectory of device `d`
after the first `k` readings of `rs` (and not before: the live `seq` differs from `w`'s at every
earlier point). `replay_run_crash`: replaying the journal bytes of a live batch from such a `w`
ends with every device's `seq` and `lastTs` equal to the live world's after the batch, and every
device's open page = its recovered open page ++ its records from the catch-up point on. -/
set_option linter.unusedSimpArgs false

namespace Ledger.Proofs
open Ledger Ledger.Codec

theorem replay_core_opens (w : World) (A rec rest : ByteArray) (d : Nat) (seq : UInt32) (stop : Nat) (seg : UInt32)
    (now' : UInt64) (ts : Int64)
    (hseq : w.seq d = seq) (hd : d < w.nDevs) (hd32 : d < 2 ^ 32) (hlen : rec.size < 65536)
    (hrts : recordTs rec 0 (w.lastTs d) = ts) (hts : w.lastTs d < ts)
    (hstop : A.size + 11 + rec.size ≤ stop) :
    (replayRecord w (jhdr A d seq rec.size ++ rec ++ rest) A.size stop seg now').1.opens =
      w.opens.modify d (fun b => b ++ rec) := by
  have hH := size_jhdr A d seq rec.size
  generalize hHd : jhdr A d seq rec.size = H at hH
  have k2 : (H ++ rec ++ rest).get! A.size = 2 := by
    rw [get!_append_left _ _ _ (by simp [ByteArray.size_append]; omega), get!_append_left _ _ _ (by omega), ← hHd,
      jhdr_kind]
  have kd : rd32 (H ++ rec ++ rest) (A.size + 1) = d.toUInt32 := by
    rw [rd32_append_left _ _ _ (by simp [ByteArray.size_append]; omega), rd32_append_left _ _ _ (by omega), ← hHd,
      jhdr_dev]
  have ks : rd32 (H ++ rec ++ rest) (A.size + 5) = seq := by
    rw [rd32_append_left _ _ _ (by simp [ByteArray.size_append]; omega), rd32_append_left _ _ _ (by omega), ← hHd,
      jhdr_seq]
  have kl : rd16 (H ++ rec ++ rest) (A.size + 9) = rec.size.toUInt16 := by
    rw [rd16_append_left _ _ _ (by simp [ByteArray.size_append]; omega), rd16_append_left _ _ _ (by omega), ← hHd,
      jhdr_len]
  have kx : (H ++ rec ++ rest).extract (A.size + 11) (A.size + 11 + rec.size) = rec := by
    rw [ByteArray.append_assoc, ← hH, ByteArray.extract_append]
    have he : H.extract H.size (H.size + rec.size) = .empty := ByteArray.extract_eq_empty_iff.mpr (by omega)
    simp [ByteArray.extract_append_eq_left, he]
  have hdn : d.toUInt32.toNat = d := by simp; omega
  have hln : rec.size.toUInt16.toNat = rec.size := by simp; omega
  have c1 : ¬ (A.size + 11 > stop) := by omega
  have c2 : ¬ (A.size + 11 + rec.size > stop) := by omega
  have c3 : ¬ (d ≥ w.nDevs) := by omega
  have c4 : ¬ (ts ≤ w.lastTs d) := fun h => absurd h (Int64.not_le.mpr hts)
  unfold replayRecord
  simp only [k2, kd, ks, kl, hdn, hln, kx, hseq, hrts, c1, c2, c3, c4, decide_false, Bool.false_or,
    bne_self_eq_false, Bool.false_eq_true, ite_false]
  simp [pushSlice_all]

theorem replay_core_skip (w : World) (A rec rest : ByteArray) (d : Nat) (seq : UInt32) (stop : Nat) (seg : UInt32)
    (now' : UInt64) (hd32 : d < 2 ^ 32) (hlen : rec.size < 65536)
    (hstop : A.size + 11 + rec.size ≤ stop) (hne : seq ≠ w.seq d) :
    replayRecord w (jhdr A d seq rec.size ++ rec ++ rest) A.size stop seg now' = (w, A.size + 11 + rec.size) := by
  have hH := size_jhdr A d seq rec.size
  generalize hHd : jhdr A d seq rec.size = H at hH
  have k2 : (H ++ rec ++ rest).get! A.size = 2 := by
    rw [get!_append_left _ _ _ (by simp [ByteArray.size_append]; omega), get!_append_left _ _ _ (by omega), ← hHd,
      jhdr_kind]
  have kd : rd32 (H ++ rec ++ rest) (A.size + 1) = d.toUInt32 := by
    rw [rd32_append_left _ _ _ (by simp [ByteArray.size_append]; omega), rd32_append_left _ _ _ (by omega), ← hHd,
      jhdr_dev]
  have ks : rd32 (H ++ rec ++ rest) (A.size + 5) = seq := by
    rw [rd32_append_left _ _ _ (by simp [ByteArray.size_append]; omega), rd32_append_left _ _ _ (by omega), ← hHd,
      jhdr_seq]
  have kl : rd16 (H ++ rec ++ rest) (A.size + 9) = rec.size.toUInt16 := by
    rw [rd16_append_left _ _ _ (by simp [ByteArray.size_append]; omega), rd16_append_left _ _ _ (by omega), ← hHd,
      jhdr_len]
  have hdn : d.toUInt32.toNat = d := by simp; omega
  have hln : rec.size.toUInt16.toNat = rec.size := by simp; omega
  rw [replay_sealed_skip w _ _ stop seg now' (by omega) k2 (by rw [kl, hln]; omega) (by rw [ks, kd, hdn]; exact hne),
    kl, hln]

/-! The live `dmeta` trajectory (it does not depend on seals or the output buffer). -/

def dstep (D : ByteArray) (e : Nat) (pt : ByteArray) : ByteArray :=
  set64 (set32 D (dmetaStride * e + 4) (rd32 D (dmetaStride * e + 4) + 1)) (dmetaStride * e + 8) (rd64 pt 0)

def dmRun (D : ByteArray) : List (Nat × ByteArray) → ByteArray
  | [] => D
  | (e, pt) :: t => dmRun (dstep D e pt) t

theorem liveRun_dmeta (now ms : UInt64) : ∀ (rs : List (Nat × ByteArray)) (v : World) (o : Out),
    (liveRun v o now ms rs).1.dmeta = dmRun v.dmeta rs := by
  intro rs
  induction rs with
  | nil => intro v o; rfl
  | cons x t ih =>
    intro v o; obtain ⟨e, pt⟩ := x
    simp only [liveRun, dmRun]; rw [ih, appendReading_dmeta]; rfl

def seqAt (D : ByteArray) (d : Nat) : UInt32 := rd32 D (dmetaStride * d + 4)
def tsAt (D : ByteArray) (d : Nat) : Int64 := (rd64 D (dmetaStride * d + 8)).toInt64

def MatchD (W D : ByteArray) (d : Nat) : Prop := seqAt W d = seqAt D d ∧ tsAt W d = tsAt D d

theorem size_dstep (D : ByteArray) (e : Nat) (pt : ByteArray) : (dstep D e pt).size = D.size := by
  unfold dstep; rw [size_set64, size_set32]

theorem dstep_other (D : ByteArray) (e d : Nat) (pt : ByteArray) (h : d ≠ e) :
    seqAt (dstep D e pt) d = seqAt D d ∧ tsAt (dstep D e pt) d = tsAt D d := by
  unfold seqAt tsAt dstep dmetaStride
  have hs : 16 * d + 16 ≤ 16 * e ∨ 16 * e + 16 ≤ 16 * d := by omega
  refine ⟨?_, ?_⟩
  · rw [rd32_set64_ne _ _ _ _ (by omega), rd32_set32_ne _ _ _ _ (by omega)]
  · rw [rd64_set64_ne _ _ _ _ (by omega)]
    unfold rd64
    rw [rd32_set32_ne _ _ _ _ (by omega), rd32_set32_ne _ _ _ _ (by omega)]

theorem dstep_self (D : ByteArray) (e : Nat) (pt : ByteArray) (h : dmetaStride * e + dmetaStride ≤ D.size) :
    seqAt (dstep D e pt) e = seqAt D e + 1 ∧ tsAt (dstep D e pt) e = (rd64 pt 0).toInt64 := by
  unfold seqAt tsAt dstep dmetaStride at *
  refine ⟨?_, ?_⟩
  · rw [rd32_set64_ne _ _ _ _ (by omega), rd32_set32_self _ _ _ (by omega)]
  · rw [rd64_set64_self _ _ _ (by rw [size_set32]; omega)]

/-- Recovered `W` meets the live trajectory of device `d` after `k` readings of `rs`, not before. -/
def StatusK (W D : ByteArray) (rs : List (Nat × ByteArray)) (d k : Nat) : Prop :=
  k ≤ rs.length ∧ MatchD W (dmRun D (rs.take k)) d ∧ ∀ j, j < k → seqAt (dmRun D (rs.take j)) d ≠ seqAt W d

theorem statusK_shift (W W' D : ByteArray) (e : Nat) (pt : ByteArray) (t : List (Nat × ByteArray)) (d k : Nat)
    (hS : StatusK W D ((e, pt) :: t) d k) (hk : 0 < k) (hW : seqAt W' d = seqAt W d ∧ tsAt W' d = tsAt W d) :
    StatusK W' (dstep D e pt) t d (k - 1) := by
  obtain ⟨h1, ⟨m1, m2⟩, h3⟩ := hS
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  simp only [List.length_cons, List.take_succ_cons, dmRun, Nat.add_sub_cancel] at *
  refine ⟨by omega, ⟨by rw [hW.1, m1], by rw [hW.2, m2]⟩, fun j hj => ?_⟩
  have := h3 (j + 1) (by omega)
  simp only [List.take_succ_cons, dmRun] at this
  rw [hW.1]; exact this

theorem statusK_zero_other (W W' D : ByteArray) (e : Nat) (pt : ByteArray) (t : List (Nat × ByteArray)) (d : Nat)
    (hS : StatusK W D ((e, pt) :: t) d 0) (hde : d ≠ e) (hW : seqAt W' d = seqAt W d ∧ tsAt W' d = tsAt W d) :
    StatusK W' (dstep D e pt) t d 0 := by
  obtain ⟨_, ⟨m1, m2⟩, _⟩ := hS
  simp only [List.take_zero, dmRun] at *
  have := dstep_other D e d pt hde
  exact ⟨by omega, ⟨by simp only [List.take_zero, dmRun]; rw [hW.1, m1, this.1], by simp only [List.take_zero, dmRun]; rw [hW.2, m2, this.2]⟩, fun j hj => absurd hj (by omega)⟩

theorem statusK_zero_self (W D : ByteArray) (e : Nat) (pt : ByteArray) (t : List (Nat × ByteArray))
    (hS : StatusK W D ((e, pt) :: t) e 0) (hW : dmetaStride * e + dmetaStride ≤ W.size)
    (hD : dmetaStride * e + dmetaStride ≤ D.size) :
    StatusK (dstep W e pt) (dstep D e pt) t e 0 := by
  obtain ⟨_, ⟨m1, m2⟩, _⟩ := hS
  simp only [List.take_zero, dmRun] at *
  have a := dstep_self W e pt hW
  have b := dstep_self D e pt hD
  exact ⟨by omega, ⟨by simp only [List.take_zero, dmRun]; rw [a.1, b.1, m1], by simp only [List.take_zero, dmRun]; rw [a.2, b.2]⟩, fun j hj => absurd hj (by omega)⟩

theorem devCat_drop_cons (d e k : Nat) (r : ByteArray) (L : List (Nat × ByteArray)) (hk : 0 < k) :
    devCat d (((e, r) :: L).drop k) = devCat d (L.drop (k - 1)) := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  simp

/-- **Crash replay (one batch).** Replaying a live batch's journal bytes from a recovered world
    whose every device is at, or ahead of, the live trajectory (`StatusK` with catch-up index `K d`)
    ends with every device's `seq` and `lastTs` equal to the live world's after the batch, and every
    device's open page = its open page before replay ++ its records from the catch-up point on. -/
theorem replay_run_crash (now ms : UInt64) (X : ByteArray) (seg : UInt32) (now' : UInt64) (fut : List (Nat × ByteArray)) :
    ∀ (rs : List (Nat × ByteArray)) (w v : World) (o : Out) (rest : ByteArray) (fuel : Nat) (K : Nat → Nat),
    w.devs = v.devs → dmetaStride * w.nDevs ≤ w.dmeta.size → dmetaStride * v.nDevs ≤ v.dmeta.size →
    RunOk now ms v o rs → rs.length ≤ fuel → (∀ x ∈ rs, x.1 < w.opens.size) →
    (∀ d, d < w.nDevs → StatusK w.dmeta v.dmeta (rs ++ fut) d (K d)) →
    let R := replayFrame w (X ++ (liveRun v o now ms rs).2.jrec ++ rest) (X.size + o.jrec.size)
        (X.size + (liveRun v o now ms rs).2.jrec.size) seg now' fuel
    (∀ d, d < w.nDevs → StatusK R.dmeta (liveRun v o now ms rs).1.dmeta fut d (K d - rs.length)) ∧
    (∀ d, d < w.nDevs → R.opens[d]! = w.opens[d]! ++ devCat d ((runRecs now ms v o rs).drop (K d))) ∧
    R.devs = w.devs ∧ R.dmeta.size = w.dmeta.size ∧ R.opens.size = w.opens.size := by
  intro rs
  induction rs with
  | nil =>
    intro w v o rest fuel K _ _ _ _ _ _ hS
    dsimp only
    have hR : ∀ q, replayFrame w q (X.size + o.jrec.size) (X.size + (liveRun v o now ms []).2.jrec.size) seg now' fuel = w := by
      intro q
      cases fuel with
      | zero => rfl
      | succ f => unfold replayFrame; simp [liveRun]
    rw [hR]
    refine ⟨fun d hd => ?_, fun d hd => ?_, rfl, rfl, rfl⟩
    · simpa [liveRun] using hS d hd
    · simp [runRecs, devCat]
  | cons x t ih =>
    intro w v o rest fuel K hdv hwz hvz hok hf hops hS
    dsimp only
    obtain ⟨e, pt⟩ := x
    obtain ⟨he, hd32, hlen, hts, hok'⟩ := hok
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    have hnd : w.nDevs = v.nDevs := by unfold World.nDevs; rw [hdv]
    have hew : e < w.nDevs := by omega
    have heo : e < w.opens.size := hops (e, pt) (by simp)
    have hwe : dmetaStride * e + dmetaStride ≤ w.dmeta.size := by
      have := Nat.mul_le_mul_left dmetaStride (show e + 1 ≤ w.nDevs by omega); rw [Nat.mul_add, Nat.mul_one] at this; omega
    have hve : dmetaStride * e + dmetaStride ≤ v.dmeta.size := by
      have := Nat.mul_le_mul_left dmetaStride (show e + 1 ≤ v.nDevs by omega); rw [Nat.mul_add, Nat.mul_one] at this; omega
    generalize hrec : (encodeRecord v.enc (Codec.stride * e) pt 0 (v.lastTs e)).1 = rec at hlen
    have hrj := appendReading_jrec v o e pt now ms
    rw [hrec] at hrj
    generalize hr : appendReading v o e pt now ms = r at hok' hrj
    obtain ⟨S, hS'⟩ := liveRun_jrec now ms t r.1 r.2
    have hpos := encodeRecord_size_pos v.enc (Codec.stride * e) pt 0 (v.lastTs e)
    rw [hrec] at hpos
    have hrs : r.2.jrec.size = o.jrec.size + 11 + rec.size := by rw [hrj, ByteArray.size_append, size_jhdr]
    have hsz : (liveRun r.1 r.2 now ms t).2.jrec.size = r.2.jrec.size + S.size := by rw [hS', ByteArray.size_append]
    have hb : X ++ (liveRun r.1 r.2 now ms t).2.jrec ++ rest = jhdr (X ++ o.jrec) e (v.seq e) rec.size ++ rec ++ (S ++ rest) := by
      rw [hS', hrj, jhdr_append]; simp [ByteArray.append_assoc]
    have hA : X.size + o.jrec.size = (X ++ o.jrec).size := by simp
    have hlr : liveRun v o now ms ((e, pt) :: t) = liveRun r.1 r.2 now ms t := by simp only [liveRun]; rw [hr]
    have hrr : runRecs now ms v o ((e, pt) :: t) = (e, rec) :: runRecs now ms r.1 r.2 t := by
      simp only [runRecs]; rw [hrec, hr]
    have hrd : r.1.dmeta = dstep v.dmeta e pt := by rw [← hr, appendReading_dmeta]; rfl
    have hrdev : r.1.devs = v.devs := by rw [← hr, appendReading_devs]
    have hstop : (X ++ o.jrec).size + 11 + rec.size ≤ X.size + (liveRun r.1 r.2 now ms t).2.jrec.size := by
      rw [hsz, hrs]; simp; omega
    rw [hlr, hrr]
    unfold replayFrame
    have c : ¬ (X.size + o.jrec.size ≥ X.size + (liveRun r.1 r.2 now ms t).2.jrec.size) := by rw [hsz, hrs]; omega
    simp only [c, ite_false]
    rw [hb, hA]
    have hnext : (X ++ o.jrec).size + 11 + rec.size = X.size + r.2.jrec.size := by rw [hrs]; simp; omega
    have hb' : jhdr (X ++ o.jrec) e (v.seq e) rec.size ++ rec ++ (S ++ rest) = X ++ (liveRun r.1 r.2 now ms t).2.jrec ++ rest := hb.symm
    have hnd' : r.1.nDevs = v.nDevs := by unfold World.nDevs; rw [hrdev]
    have hrz : dmetaStride * r.1.nDevs ≤ r.1.dmeta.size := by rw [hnd', hrd, size_dstep]; exact hvz
    by_cases hK : K e = 0
    · -- device `e` is in step: the record is applied
      obtain ⟨_, ⟨m1, m2⟩, _⟩ := hS e hew
      rw [hK] at m1 m2; simp only [List.take_zero, dmRun] at m1 m2
      have hseq : w.seq e = v.seq e := m1
      have hlt : w.lastTs e = v.lastTs e := m2
      have hrts := recordTs_rt v.enc (Codec.stride * e) pt 0 (v.lastTs e)
      rw [hrec] at hrts
      obtain ⟨h1, h2, h3⟩ := replay_core w (X ++ o.jrec) rec (S ++ rest) e (v.seq e) _ seg now' (rd64 pt 0).toInt64
        hseq hew hd32 hlen (by rw [hlt]; exact hrts) (by rw [hlt]; exact hts) hstop
      have h4 := replay_core_opens w (X ++ o.jrec) rec (S ++ rest) e (v.seq e) _ seg now' (rd64 pt 0).toInt64
        hseq hew hd32 hlen (by rw [hlt]; exact hrts) (by rw [hlt]; exact hts) hstop
      generalize replayRecord w (jhdr (X ++ o.jrec) e (v.seq e) rec.size ++ rec ++ (S ++ rest)) (X ++ o.jrec).size
        (X.size + (liveRun r.1 r.2 now ms t).2.jrec.size) seg now' = Q at h1 h2 h3 h4
      obtain ⟨W', off⟩ := Q
      dsimp only at h1 h2 h3 h4 ⊢
      have hWd : W'.dmeta = dstep w.dmeta e pt := by
        rw [h1]; unfold dstep; rw [← hseq]; simp [World.seq]
      rw [h2, hnext, hb']
      have hW'n : W'.nDevs = w.nDevs := by unfold World.nDevs; rw [h3]
      have hops' : ∀ y ∈ t, y.1 < W'.opens.size := fun y hy => by rw [h4]; simp; exact hops y (by simp [hy])
      obtain ⟨i1, i2, i3, i4, i5⟩ := ih W' r.1 r.2 rest f (fun d => K d - 1) (by rw [h3, hdv, hrdev])
        (by rw [hW'n, hWd, size_dstep]; exact hwz) hrz hok' (by simp at hf; omega) hops'
        (fun d hd => by
          rw [hW'n] at hd
          rw [hWd, hrd]
          by_cases hde : d = e
          · subst hde; rw [hK]; exact statusK_zero_self _ _ _ _ _ (by rw [← hK]; exact hS d hd) hwe hve
          · by_cases hk : K d = 0
            · rw [hk]; exact statusK_zero_other _ _ _ _ _ _ _ (by rw [← hk]; exact hS d hd) hde (dstep_other _ _ _ _ hde)
            · exact statusK_shift _ _ _ _ _ _ _ _ (hS d hd) (by omega) (dstep_other _ _ _ _ hde))
      refine ⟨fun d hd => ?_, fun d hd => ?_, by rw [i3, h3], by rw [i4, hWd, size_dstep], by rw [i5, h4]; simp⟩
      · have := i1 d (by rw [hW'n]; exact hd)
        rw [List.length_cons, show K d - (t.length + 1) = K d - 1 - t.length by omega]; exact this
      rw [i2 d (by rw [hW'n]; exact hd), h4]
      by_cases hde : d = e
      · subst hde
        rw [getElem!_modify_self _ _ _ heo, hK]
        simp [devCat, ByteArray.append_assoc]
      · rw [getElem!_modify_ne _ _ _ _ (Ne.symm hde)]
        by_cases hk : K d = 0
        · rw [hk]; simp [devCat, Ne.symm hde]
        · rw [devCat_drop_cons _ _ _ _ _ (by omega)]
    · -- device `e` is ahead: the record is skipped
      have hne : v.seq e ≠ w.seq e := by
        have := (hS e hew).2.2 0 (by omega)
        simpa [dmRun, seqAt, World.seq] using this
      rw [replay_core_skip w (X ++ o.jrec) rec (S ++ rest) e (v.seq e) _ seg now' hd32 hlen hstop hne]
      dsimp only
      rw [hnext, hb']
      obtain ⟨i1, i2, i3, i4, i5⟩ := ih w r.1 r.2 rest f (fun d => K d - 1) (by rw [hdv, hrdev]) hwz hrz hok'
        (by simp at hf; omega) (fun y hy => hops y (by simp [hy]))
        (fun d hd => by
          rw [hrd]
          by_cases hk : K d = 0
          · have hde : d ≠ e := fun h => hK (h ▸ hk)
            rw [hk]; exact statusK_zero_other _ _ _ _ _ _ _ (by rw [← hk]; exact hS d hd) hde ⟨rfl, rfl⟩
          · exact statusK_shift _ _ _ _ _ _ _ _ (hS d hd) (by omega) ⟨rfl, rfl⟩)
      refine ⟨fun d hd => ?_, fun d hd => ?_, i3, i4, i5⟩
      · have := i1 d hd
        rw [List.length_cons, show K d - (t.length + 1) = K d - 1 - t.length by omega]; exact this
      rw [i2 d hd]
      by_cases hk : K d = 0
      · have hde : d ≠ e := fun h => hK (h ▸ hk)
        rw [hk]; simp [devCat, Ne.symm hde]
      · rw [devCat_drop_cons _ _ _ _ _ (by omega)]

/-! Segments: a sequence of batches -/

def allRs : List (Out × List (Nat × ByteArray)) → List (Nat × ByteArray)
  | [] => []
  | (_, rs) :: t => rs ++ allRs t

def segRecs (now ms : UInt64) : World → List (Out × List (Nat × ByteArray)) → List (Nat × ByteArray)
  | _, [] => []
  | v, (o, rs) :: t => runRecs now ms v o rs ++ segRecs now ms (liveRun v o now ms rs).1 t

theorem runRecs_length (now ms : UInt64) : ∀ (rs : List (Nat × ByteArray)) (v : World) (o : Out),
    (runRecs now ms v o rs).length = rs.length := by
  intro rs
  induction rs with
  | nil => intro v o; rfl
  | cons x t ih => intro v o; obtain ⟨d, pt⟩ := x; simp [runRecs, ih]

theorem devCat_append' (e : Nat) (A B : List (Nat × ByteArray)) : devCat e (A ++ B) = devCat e A ++ devCat e B := by
  induction A with
  | nil => simp [devCat]
  | cons x t ih => obtain ⟨d, b⟩ := x; simp [devCat, ih, ByteArray.append_assoc]

theorem liveRun_dmeta_size (now ms : UInt64) (rs : List (Nat × ByteArray)) (v : World) (o : Out) :
    (liveRun v o now ms rs).1.dmeta.size = v.dmeta.size := by
  rw [liveRun_dmeta]
  induction rs generalizing v with
  | nil => rfl
  | cons x t ih =>
    obtain ⟨e, pt⟩ := x
    simp only [dmRun]
    have := ih { v with dmeta := dstep v.dmeta e pt }
    simp only at this
    rw [this, size_dstep]

/-- **Crash replay (segment).** A journal segment holding the frames of a sequence of live batches
    (followed by anything), replayed as `recover` does from a recovered world whose every device
    meets the live trajectory at catch-up index `K d` (counted in readings over all the batches),
    ends with: each device still on the live trajectory (index `K d` minus the readings replayed),
    each device's open page = its open page before ++ its records from the catch-up point on. -/
theorem replay_segment_crash (now ms : UInt64) (sg : UInt32) (now' : UInt64) (fut : List (Nat × ByteArray)) :
    ∀ (bs : List (Out × List (Nat × ByteArray))) (A T : ByteArray) (w v : World) (K : Nat → Nat),
    w.devs = v.devs → dmetaStride * w.nDevs ≤ w.dmeta.size → dmetaStride * v.nDevs ≤ v.dmeta.size →
    SeqOk now ms v bs → (∀ x ∈ allRs bs, x.1 < w.opens.size) →
    (∀ d, d < w.nDevs → StatusK w.dmeta v.dmeta (allRs bs ++ fut) d (K d)) →
    let R := replayEntries w (A ++ (frames (payloads now ms v bs) ++ T)) sg now' (entries A.size (payloads now ms v bs))
    (∀ d, d < w.nDevs → StatusK R.dmeta (liveSeq now ms v bs).dmeta fut d (K d - (allRs bs).length)) ∧
    (∀ d, d < w.nDevs → R.opens[d]! = w.opens[d]! ++ devCat d ((segRecs now ms v bs).drop (K d))) ∧
    R.devs = w.devs ∧ R.dmeta.size = w.dmeta.size ∧ R.opens.size = w.opens.size := by
  intro bs
  induction bs with
  | nil =>
    intro A T w v K _ _ _ _ _ hS
    simp only [payloads, entries, frames, replayEntries, liveSeq, allRs, segRecs, List.nil_append, List.length_nil,
      Nat.sub_zero]
    refine ⟨fun d hd => by simpa [allRs] using hS d hd, fun d _ => by simp [devCat], ?_, ?_, ?_⟩ <;> simp
  | cons b t ih =>
    intro A T w v K hdv hwz hvz hok hops hS
    obtain ⟨o, rs⟩ := b
    obtain ⟨hj, hrun, hok'⟩ := hok
    simp only [payloads, entries, frames, replayEntries, liveSeq, allRs, segRecs]
    generalize hJ : (liveRun v o now ms rs).2.jrec = J
    have hfe := frame_eq J
    generalize hH : push32 (push32 .empty J.size.toUInt32) (crc32c J 0 J.size.toUSize 0) = Hd at hfe
    have hHs : Hd.size = 8 := by rw [← hH, size_push32, size_push32]; rfl
    have hb : A ++ (frame J ++ frames (payloads now ms (liveRun v o now ms rs).1 t) ++ T) =
        (A ++ Hd) ++ J ++ (frames (payloads now ms (liveRun v o now ms rs).1 t) ++ T) := by
      rw [hfe]; simp [ByteArray.append_assoc]
    rw [hb]
    have hst : ∀ d, d < w.nDevs → StatusK w.dmeta v.dmeta (rs ++ (allRs t ++ fut)) d (K d) := by
      intro d hd; have := hS d hd; simp only [allRs, List.append_assoc] at this; exact this
    have hrr := replay_run_crash now ms (A ++ Hd) sg now' (allRs t ++ fut) rs w v o
      (frames (payloads now ms (liveRun v o now ms rs).1 t) ++ T) J.size K hdv hwz hvz hrun
      (by have := liveRun_size now ms rs v o; rw [hJ] at this; omega)
      (fun x hx => hops x (by simp [allRs, hx])) hst
    dsimp only at hrr
    rw [hJ, hj] at hrr
    simp only [ByteArray.size_append, hHs, ByteArray.size_empty, Nat.add_zero] at hrr
    obtain ⟨r1, r2, r3, r4, r5⟩ := hrr
    have hb2 : (A ++ Hd) ++ J ++ (frames (payloads now ms (liveRun v o now ms rs).1 t) ++ T) =
        (A ++ frame J) ++ (frames (payloads now ms (liveRun v o now ms rs).1 t) ++ T) := by
      rw [hfe]; simp [ByteArray.append_assoc]
    have hAs : (A ++ frame J).size = A.size + 8 + J.size := by rw [ByteArray.size_append, size_frame]; omega
    generalize hW : replayFrame w ((A ++ Hd) ++ J ++ (frames (payloads now ms (liveRun v o now ms rs).1 t) ++ T))
        (A.size + 8) (A.size + 8 + J.size) sg now' J.size = W at r1 r2 r3 r4 r5
    have hWn : W.nDevs = w.nDevs := by unfold World.nDevs; rw [r3]
    have hvn : (liveRun v o now ms rs).1.nDevs = v.nDevs := by unfold World.nDevs; rw [liveRun_devs]
    have := ih (A ++ frame J) T W (liveRun v o now ms rs).1 (fun d => K d - rs.length)
      (by rw [r3, hdv, liveRun_devs]) (by rw [hWn, r4]; exact hwz) (by rw [hvn, liveRun_dmeta_size]; exact hvz) hok'
      (fun x hx => by rw [r5]; exact hops x (by simp [allRs, hx])) (fun d hd => r1 d (by rw [← hWn]; exact hd))
    rw [hAs, ← hb2] at this
    obtain ⟨q1, q2, q3, q4, q5⟩ := this
    refine ⟨fun d hd => ?_, fun d hd => ?_, by rw [q3, r3], by rw [q4, r4], by rw [q5, r5]⟩
    · have := q1 d (by rw [hWn]; exact hd)
      rw [List.length_append, show K d - (rs.length + (allRs t).length) = K d - rs.length - (allRs t).length by omega]
      exact this
    · rw [q2 d (by rw [hWn]; exact hd), r2 d hd, ByteArray.append_assoc, List.drop_append, devCat_append',
        runRecs_length]

/-! From "the recovered device is `n` records ahead of the live start" to `StatusK` -/

theorem u32_ne_add (a : UInt32) (n : Nat) (h0 : 0 < n) (h : a.toNat + n < 2^32) : a ≠ a + n.toUInt32 := by
  intro heq
  have := congrArg UInt32.toNat heq
  simp only [UInt32.toNat_add, Nat.toUInt32_eq, UInt32.toNat_ofNat'] at this
  rw [Nat.mod_eq_of_lt (show n < 2^32 by omega), Nat.mod_eq_of_lt (by omega)] at this
  omega
theorem u32_shift (a : UInt32) (n : Nat) (h0 : 0 < n) (h : a.toNat + n < 2^32) : a + 1 + (n-1).toUInt32 = a + n.toUInt32 := by
  apply UInt32.toNat_inj.mp
  simp only [UInt32.toNat_add, Nat.toUInt32_eq, UInt32.toNat_ofNat', UInt32.toNat_one]
  rw [Nat.mod_eq_of_lt (show n < 2^32 by omega), Nat.mod_eq_of_lt (show n - 1 < 2^32 by omega),
    Nat.mod_eq_of_lt (show a.toNat + 1 < 2^32 by omega),
    Nat.mod_eq_of_lt (show a.toNat + 1 + (n-1) < 2^32 by omega), Nat.mod_eq_of_lt (show a.toNat + n < 2^32 by omega)]
  omega

def devRecs (d : Nat) : List (Nat × ByteArray) → List ByteArray
  | [] => []
  | (e, r) :: t => if e = d then r :: devRecs d t else devRecs d t

def bcat : List ByteArray → ByteArray
  | [] => .empty
  | b :: t => b ++ bcat t

theorem devCat_eq_bcat (d : Nat) : ∀ L : List (Nat × ByteArray), devCat d L = bcat (devRecs d L) := by
  intro L
  induction L with
  | nil => rfl
  | cons x t ih =>
    obtain ⟨e, r⟩ := x
    simp only [devCat, devRecs]
    by_cases h : e = d
    · simp [h, bcat, ih]
    · simp [h, ih]

/-- A recovered device whose `seq` is `n` past the live trajectory's start (no wrap), and whose
    `lastTs` is that of its `n`-th reading in `rs`, meets the trajectory at some `k`; the records
    after `k` are exactly its records after the first `n`. -/
theorem status_of_count (W : ByteArray) (d : Nat) : ∀ (rs L : List (Nat × ByteArray)) (D : ByteArray) (n : Nat),
    L.map Prod.fst = rs.map Prod.fst → n ≤ (devPts d rs).length → (seqAt D d).toNat + n < 2 ^ 32 →
    dmetaStride * d + dmetaStride ≤ D.size → seqAt W d = seqAt D d + n.toUInt32 →
    tsAt W d = (if n = 0 then tsAt D d else (((devPts d rs)[n - 1]?).map (fun pt => (rd64 pt 0).toInt64)).getD 0) →
    ∃ k, StatusK W D rs d k ∧ devCat d (L.drop k) = bcat ((devRecs d L).drop n) := by
  intro rs
  induction rs with
  | nil =>
    intro L D n hL hn _ _ hs ht
    have hL0 : L = [] := by simpa using hL
    subst hL0
    simp only [devPts, List.length_nil, Nat.le_zero] at hn
    subst hn
    refine ⟨0, ⟨by simp, ⟨by simpa [dmRun] using hs, by simpa [dmRun] using ht⟩, fun j hj => absurd hj (by omega)⟩, ?_⟩
    simp [devCat, devRecs, bcat]
  | cons x t ih =>
    intro L D n hL hn hno hsz hs ht
    obtain ⟨e, pt⟩ := x
    obtain ⟨y, L', rfl, hL'⟩ : ∃ y L', L = y :: L' ∧ L'.map Prod.fst = t.map Prod.fst := by
      cases L with
      | nil => simp at hL
      | cons y L' => exact ⟨y, L', rfl, by simp at hL; exact hL.2⟩
    obtain ⟨e', r⟩ := y
    have hee : e' = e := by simp at hL; exact hL.1
    subst hee
    by_cases hn0 : n = 0
    · subst hn0
      refine ⟨0, ⟨by simp, ⟨by simpa [dmRun] using hs, by simpa [dmRun] using ht⟩, fun j hj => absurd hj (by omega)⟩, ?_⟩
      simp only [List.drop_zero]; exact devCat_eq_bcat d _
    · have hne0 : seqAt D d ≠ seqAt W d := by rw [hs]; exact u32_ne_add _ _ (by omega) hno
      have hD' : dmetaStride * d + dmetaStride ≤ (dstep D e' pt).size := by rw [size_dstep]; exact hsz
      by_cases hed : e' = d
      · subst hed
        have hself := dstep_self D e' pt hsz
        have hnt : (seqAt (dstep D e' pt) e').toNat = (seqAt D e').toNat + 1 := by
          rw [hself.1, UInt32.toNat_add, UInt32.toNat_one, Nat.mod_eq_of_lt (by omega)]
        simp only [devPts, ite_true, List.length_cons] at hn
        obtain ⟨k', ⟨k1, ⟨m1, m2⟩, k3⟩, hc⟩ := ih L' (dstep D e' pt) (n - 1) hL' (by omega) (by rw [hnt]; omega) hD'
          (by rw [hself.1, u32_shift _ _ (by omega) hno]; exact hs)
          (by
            rw [ht]; simp only [hn0, ite_false, devPts, ite_true]
            by_cases h1 : n - 1 = 0
            · simp only [h1, ite_true, hself.2]
              simp
            · simp only [h1, ite_false]
              obtain ⟨m, hm⟩ : ∃ m, n - 1 = m + 1 := ⟨n - 2, by omega⟩
              rw [hm]; simp)
        refine ⟨k' + 1, ⟨by simp; omega, ⟨by simpa [dmRun] using m1, by simpa [dmRun] using m2⟩, fun j hj => ?_⟩, ?_⟩
        · cases j with
          | zero => simpa [dmRun] using hne0
          | succ j' => simpa [dmRun] using k3 j' (by omega)
        · simp only [List.drop_succ_cons, devRecs, ite_true]
          rw [hc]
          obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
          simp
      · have hoth := dstep_other D e' d pt (Ne.symm hed)
        simp only [devPts, hed, ite_false] at hn ht
        obtain ⟨k', ⟨k1, ⟨m1, m2⟩, k3⟩, hc⟩ := ih L' (dstep D e' pt) n hL' hn (by rw [hoth.1]; exact hno) hD'
          (by rw [hoth.1]; exact hs) (by rw [ht]; simp [hn0])
        refine ⟨k' + 1, ⟨by simp; omega, ⟨by simpa [dmRun] using m1, by simpa [dmRun] using m2⟩, fun j hj => ?_⟩, ?_⟩
        · cases j with
          | zero => simpa [dmRun] using hne0
          | succ j' => simpa [dmRun] using k3 j' (by omega)
        · simp only [List.drop_succ_cons, devRecs, hed, ite_false]
          exact hc

theorem runRecs_tags (now ms : UInt64) : ∀ (rs : List (Nat × ByteArray)) (v : World) (o : Out),
    (runRecs now ms v o rs).map Prod.fst = rs.map Prod.fst := by
  intro rs
  induction rs with
  | nil => intro v o; rfl
  | cons x t ih => intro v o; obtain ⟨d, pt⟩ := x; simp [runRecs, ih]

theorem segRecs_tags (now ms : UInt64) : ∀ (bs : List (Out × List (Nat × ByteArray))) (v : World),
    (segRecs now ms v bs).map Prod.fst = (allRs bs).map Prod.fst := by
  intro bs
  induction bs with
  | nil => intro v; rfl
  | cons b t ih => intro v; obtain ⟨o, rs⟩ := b; simp [segRecs, allRs, runRecs_tags, ih]

/-- **Crash recovery (R2 and open pages across a crash).** Let a journal segment hold the frames
    of live batches `bs` run from `v`. Let `w` be the world recovery has built before replaying
    it (catalog and `pages.idx` applied), with the live device table, and suppose each device `d`
    is `n d` records into the segment: its `seq` is the live start's plus `n d` (no wrap) and its
    `lastTs` is that of its `n d`-th reading (as `applyIdxEntry_ok` sets them from the index of
    its sealed pages). Then replaying the segment, as `recover` does, gives every device exactly
    the live `seq` and `lastTs` after the last batch (R2 across the crash), and an open page equal
    to its open page before replay followed by its records from the segment after the first
    `n d` (the unsealed ones). -/
theorem crash_recovery (now ms : UInt64) (sg : UInt32) (now' : UInt64) (bs : List (Out × List (Nat × ByteArray)))
    (A T : ByteArray) (w v : World) (n : Nat → Nat)
    (hdv : w.devs = v.devs) (hwz : dmetaStride * w.nDevs ≤ w.dmeta.size) (hvz : dmetaStride * v.nDevs ≤ v.dmeta.size)
    (hok : SeqOk now ms v bs) (hops : ∀ x ∈ allRs bs, x.1 < w.opens.size)
    (hn : ∀ d, d < w.nDevs → n d ≤ (devPts d (allRs bs)).length ∧ (v.seq d).toNat + n d < 2 ^ 32 ∧
      w.seq d = v.seq d + (n d).toUInt32 ∧
      w.lastTs d = (if n d = 0 then v.lastTs d else
        (((devPts d (allRs bs))[n d - 1]?).map (fun pt => (rd64 pt 0).toInt64)).getD 0)) :
    let R := replayEntries w (A ++ (frames (payloads now ms v bs) ++ T)) sg now' (entries A.size (payloads now ms v bs))
    ∀ d, d < w.nDevs → R.seq d = (liveSeq now ms v bs).seq d ∧ R.lastTs d = (liveSeq now ms v bs).lastTs d ∧
      R.opens[d]! = w.opens[d]! ++ bcat ((devRecs d (segRecs now ms v bs)).drop (n d)) := by
  intro R
  have hnd : w.nDevs = v.nDevs := by unfold World.nDevs; rw [hdv]
  have hex : ∀ d, ∃ k, d < w.nDevs → StatusK w.dmeta v.dmeta (allRs bs ++ []) d k ∧
      devCat d ((segRecs now ms v bs).drop k) = bcat ((devRecs d (segRecs now ms v bs)).drop (n d)) := by
    intro d
    by_cases hd : d < w.nDevs
    · obtain ⟨h1, h2, h3, h4⟩ := hn d hd
      have hsz : dmetaStride * d + dmetaStride ≤ v.dmeta.size := by
        have := Nat.mul_le_mul_left dmetaStride (show d + 1 ≤ v.nDevs by omega)
        rw [Nat.mul_add, Nat.mul_one] at this; omega
      obtain ⟨k, hk1, hk2⟩ := status_of_count w.dmeta d (allRs bs ++ []) (segRecs now ms v bs) v.dmeta (n d)
        (by rw [segRecs_tags, List.append_nil]) (by simpa using h1) h2 hsz h3 (by simpa [tsAt, World.lastTs] using h4)
      exact ⟨k, fun _ => ⟨hk1, hk2⟩⟩
    · exact ⟨0, fun h => absurd h hd⟩
  let K := fun d => Classical.choose (hex d)
  have hK : ∀ d, d < w.nDevs → StatusK w.dmeta v.dmeta (allRs bs ++ []) d (K d) ∧
      devCat d ((segRecs now ms v bs).drop (K d)) = bcat ((devRecs d (segRecs now ms v bs)).drop (n d)) :=
    fun d hd => Classical.choose_spec (hex d) hd
  obtain ⟨r1, r2, _, _, _⟩ := replay_segment_crash now ms sg now' [] bs A T w v K hdv hwz hvz hok hops
    (fun d hd => (hK d hd).1)
  intro d hd
  obtain ⟨k1, ⟨m1, m2⟩, _⟩ := r1 d hd
  simp only [List.length_nil, Nat.le_zero] at k1
  rw [k1] at m1 m2
  simp only [List.take_zero, dmRun] at m1 m2
  exact ⟨m1, m2, by rw [r2 d hd, (hK d hd).2]⟩

end Ledger.Proofs
