import Ledger.Recover
import Proofs.Page
import Proofs.Replay
import Proofs.Journal
/-! # W3: replaying the journal restores each device's `seq` and `lastTs`

`appendReading` appends a journal record `2 ‖ dev u32 ‖ seq u32 ‖ len u16 ‖ record bits` and sets
the device's `seq` and `lastTs` (both in `dmeta`). Recovery's `replayRecord` reads that record
back: it decodes only the timestamp (`recordTs`) and sets the same two fields the same way.

`replay_appendReading`: if the recovering world's `dmeta` equals the live world's before an
accepted reading, then after replaying that reading's journal record it equals the live world's
after `appendReading`, and the replay offset moves exactly past the record. -/
set_option linter.unusedSimpArgs false

namespace Ledger.Proofs
open Ledger Ledger.Codec

attribute [local irreducible] nCols

/-! Timestamps: `recordTs` reads back what `encodeRecord` wrote -/

theorem recordTs_eq (b : ByteArray) (pos : Nat) (prev : Int64) :
    recordTs b pos prev =
      if readBits b pos 1 == 1 then (rd64bits b (pos + 1)).toInt64 else (decTs b (pos + 1) prev).1 := by
  unfold recordTs decTs rd64bits
  split
  · rfl
  · simp only [show pos + 1 + 1 = pos + 2 by omega, show pos + 1 + 5 = pos + 6 by omega,
      show pos + 6 + 32 = pos + 38 by omega]
    split <;> (try split) <;> rfl

theorem recTs_regular (r : W) (ts prevTs : Int64) (hv : WValid r)
    (E : Extends (encTs (wr (ByteArray.emptyWithCapacity 80, 0, 0) 0 1) ts prevTs) r) :
    (if readBits (wfinish r) 0 1 == 1 then (rd64bits (wfinish r) 1).toInt64
      else (decTs (wfinish r) 1 prevTs).1) = ts := by
  have ok1 := wr_ok _ 0 1 w0_valid (by decide)
  have hl1 : wlen (wr (ByteArray.emptyWithCapacity 80, 0, 0) 0 1) = 1 := by
    rw [wlen_wr _ _ _ w0_valid (by decide), w0_len]; rfl
  have hH : Holds (wfinish r) 0 r := holds_embed _ (wfinish r) 0 r hv rfl (fun k _ => by rw [Nat.mul_zero, Nat.zero_add])
  have E1 := Extends.trans (encTs_ok _ ts prevTs ok1.1).2 E
  have hb0 : readBits (wfinish r) 0 1 = 0 := by
    have := readBits_field (wfinish r) 0 _ r 0 1 (by omega) w0_valid hH E1
    rw [w0_len] at this; rw [this]; decide
  rw [hb0]
  simp only [show ((0 : UInt64) == 1) = false from rfl, Bool.false_eq_true, ite_false]
  have hts := ts_rt (wfinish r) 0 _ r ts prevTs ok1.1 hH E
  rw [hl1, Nat.zero_add] at hts
  rw [hts]

theorem recTs_reset (r : W) (ts prevTs : Int64) (hv : WValid r)
    (E : Extends (wr64 (wr (ByteArray.emptyWithCapacity 80, 0, 0) 1 1) ts.toUInt64) r) :
    (if readBits (wfinish r) 0 1 == 1 then (rd64bits (wfinish r) 1).toInt64
      else (decTs (wfinish r) 1 prevTs).1) = ts := by
  have ok1 := wr_ok _ 1 1 w0_valid (by decide)
  have hl1 : wlen (wr (ByteArray.emptyWithCapacity 80, 0, 0) 1 1) = 1 := by
    rw [wlen_wr _ _ _ w0_valid (by decide), w0_len]; rfl
  have hH : Holds (wfinish r) 0 r := holds_embed _ (wfinish r) 0 r hv rfl (fun k _ => by rw [Nat.mul_zero, Nat.zero_add])
  have E1 := Extends.trans (wr64_ok _ ts.toUInt64 ok1.1).2.1 E
  have hb1 : readBits (wfinish r) 0 1 = 1 := by
    have := readBits_field (wfinish r) 0 _ r 1 1 (by omega) w0_valid hH E1
    rw [w0_len] at this; rw [this]; decide
  rw [hb1]
  simp only [show ((1 : UInt64) == 1) = true from rfl, ite_true]
  have hts := wr64_rt (wfinish r) 0 _ r ts.toUInt64 ok1.1 hH E
  rw [hl1, Nat.zero_add] at hts
  rw [hts]; simp

theorem recordTs_rt (st : ByteArray) (base : Nat) (pt : ByteArray) (po : Nat) (prevTs : Int64) :
    recordTs (encodeRecord st base pt po prevTs).1 0 prevTs = (rd64 pt po).toInt64 := by
  rw [recordTs_eq, Nat.zero_add]
  cases h0 : (st.get! base == 0)
  · rw [encodeRecord_regular _ _ _ _ _ h0]
    dsimp only
    have ok1 := wr_ok _ 0 1 w0_valid (by decide)
    have ok2 := encTs_ok _ (rd64 pt po).toInt64 prevTs ok1.1
    have ok3 := encMask_ok _ (classifyCols st pt po base 0 (ByteArray.emptyWithCapacity (4 * nCols)) 0 nCols).2 ok2.1
    have okr := encCols_valid pt (classifyCols st pt po base 0 (ByteArray.emptyWithCapacity (4 * nCols)) 0 nCols).1
      po base (classifyCols st pt po base 0 (ByteArray.emptyWithCapacity (4 * nCols)) 0 nCols).2 nCols 0 st _ _ _ ok3.1
    exact recTs_regular _ _ _ okr.1 (Extends.trans ok3.2 okr.2)
  · rw [encodeRecord_reset _ _ _ _ _ h0]
    dsimp only
    have ok1 := wr_ok _ 1 1 w0_valid (by decide)
    have ok2 := wr64_ok _ (rd64 pt po).toInt64.toUInt64 ok1.1
    have okr := encResetCols_valid pt po base nCols 0 (resetState st base) _ _ _ ok2.1
    exact recTs_reset _ _ _ okr.1 okr.2

/-! The journal record `appendReading` writes -/

theorem sealPage_jrec (w : World) (o : Out) (d : Nat) : (sealPage w o d).2.jrec = o.jrec := by
  unfold sealPage; dsimp only; split <;> rfl

/-- The journal record header for device `d`, sequence `seq`, `len` bits bytes, after `A`. -/
def jhdr (A : ByteArray) (d : Nat) (seq : UInt32) (len : Nat) : ByteArray :=
  push16 (push32 (push32 (A.push 2) d.toUInt32) seq) len.toUInt16

theorem appendReading_jrec (v : World) (o : Out) (d : Nat) (pt : ByteArray) (now ms : UInt64) :
    (appendReading v o d pt now ms).2.jrec =
      jhdr o.jrec d (v.seq d) (encodeRecord v.enc (Codec.stride * d) pt 0 (v.lastTs d)).1.size ++
        (encodeRecord v.enc (Codec.stride * d) pt 0 (v.lastTs d)).1 := by
  unfold appendReading
  dsimp only
  split
  · rw [sealPage_jrec]; simp only [pushSlice_all, jhdr, World.seq, World.lastTs]
  · simp only [pushSlice_all, jhdr, World.seq, World.lastTs]

theorem size_jhdr (A : ByteArray) (d : Nat) (seq : UInt32) (len : Nat) : (jhdr A d seq len).size = A.size + 11 := by
  simp [jhdr, push16, size_push32]

theorem get!_push16_lt (X : ByteArray) (x : UInt16) (i : Nat) (h : i < X.size) : (push16 X x).get! i = X.get! i := by
  unfold push16
  rw [get!_push_lt _ _ i (by simp; omega), get!_push_lt _ _ i h]

theorem get!_push32_lt (X : ByteArray) (x : UInt32) (i : Nat) (h : i < X.size) : (push32 X x).get! i = X.get! i := by
  unfold push32
  rw [get!_push_lt _ _ i (by simp; omega), get!_push_lt _ _ i (by simp; omega), get!_push_lt _ _ i (by simp; omega),
    get!_push_lt _ _ i h]

theorem rd32_push16_lt (X : ByteArray) (x : UInt16) (i : Nat) (h : i + 4 ≤ X.size) : rd32 (push16 X x) i = rd32 X i := by
  unfold rd32
  rw [get!_push16_lt _ _ i (by omega), get!_push16_lt _ _ (i+1) (by omega), get!_push16_lt _ _ (i+2) (by omega),
    get!_push16_lt _ _ (i+3) (by omega)]

theorem jhdr_kind (A : ByteArray) (d : Nat) (seq : UInt32) (len : Nat) : (jhdr A d seq len).get! A.size = 2 := by
  unfold jhdr
  rw [get!_push16_lt _ _ _ (by simp [size_push32]; omega), get!_push32_lt _ _ _ (by simp [size_push32]; omega),
    get!_push32_lt _ _ _ (by simp)]
  exact get!_push_eq _ _

theorem jhdr_dev (A : ByteArray) (d : Nat) (seq : UInt32) (len : Nat) : rd32 (jhdr A d seq len) (A.size + 1) = d.toUInt32 := by
  unfold jhdr
  rw [rd32_push16_lt _ _ _ (by simp [size_push32]), rd32_push32_lt _ _ _ (by simp [size_push32])]
  have : A.size + 1 = (A.push 2).size := by simp
  rw [this, rd32_push32_eq]

theorem jhdr_seq (A : ByteArray) (d : Nat) (seq : UInt32) (len : Nat) : rd32 (jhdr A d seq len) (A.size + 5) = seq := by
  unfold jhdr
  rw [rd32_push16_lt _ _ _ (by simp [size_push32])]
  have : A.size + 5 = (push32 (A.push 2) d.toUInt32).size := by simp [size_push32]
  rw [this, rd32_push32_eq]

theorem jhdr_len (A : ByteArray) (d : Nat) (seq : UInt32) (len : Nat) :
    rd16 (jhdr A d seq len) (A.size + 9) = len.toUInt16 := by
  unfold jhdr rd16 push16
  have : A.size + 9 = (push32 (push32 (A.push 2) d.toUInt32) seq).size := by simp [size_push32]
  rw [get!_push_lt _ _ _ (by simp [size_push32]; try omega), this, get!_push_eq]
  rw [show (push32 (push32 (A.push 2) d.toUInt32) seq).size + 1 =
    ((push32 (push32 (A.push 2) d.toUInt32) seq).push len.toUInt16.toUInt8).size by simp, get!_push_eq]
  bv_decide

theorem rd16_append_left (X Y : ByteArray) (j : Nat) (h : j + 2 ≤ X.size) : rd16 (X ++ Y) j = rd16 X j := by
  unfold rd16
  rw [get!_append_left _ _ _ (by omega), get!_append_left _ _ _ (by omega)]

/-- Replaying one journal record laid out as `appendReading` lays it out. -/
theorem replay_core (w : World) (A rec rest : ByteArray) (d : Nat) (seq : UInt32) (stop : Nat) (seg : UInt32)
    (now' : UInt64) (ts : Int64)
    (hseq : w.seq d = seq) (hd : d < w.nDevs) (hd32 : d < 2 ^ 32) (hlen : rec.size < 65536)
    (hrts : recordTs rec 0 (w.lastTs d) = ts) (hts : w.lastTs d < ts)
    (hstop : A.size + 11 + rec.size ≤ stop) :
    (replayRecord w (jhdr A d seq rec.size ++ rec ++ rest) A.size stop seg now').1.dmeta =
        set64 (set32 w.dmeta (dmetaStride * d + 4) (seq + 1)) (dmetaStride * d + 8) ts.toUInt64 ∧
      (replayRecord w (jhdr A d seq rec.size ++ rec ++ rest) A.size stop seg now').2 = A.size + 11 + rec.size ∧
      (replayRecord w (jhdr A d seq rec.size ++ rec ++ rest) A.size stop seg now').1.devs = w.devs := by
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
  simp

theorem push_append (X A : ByteArray) (x : UInt8) : (X ++ A).push x = X ++ A.push x := by
  rw [← ByteArray.append_toByteArray_singleton, ← ByteArray.append_toByteArray_singleton, ByteArray.append_assoc]

theorem jhdr_append (X A : ByteArray) (d : Nat) (seq : UInt32) (len : Nat) :
    jhdr (X ++ A) d seq len = X ++ jhdr A d seq len := by
  simp only [jhdr, push16, push32, push_append]

theorem sealPage_devs (w : World) (o : Out) (d : Nat) : (sealPage w o d).1.devs = w.devs := by
  unfold sealPage; dsimp only; split <;> rfl

theorem appendReading_devs (v : World) (o : Out) (d : Nat) (pt : ByteArray) (now ms : UInt64) :
    (appendReading v o d pt now ms).1.devs = v.devs := by
  unfold appendReading; dsimp only
  split
  · rw [sealPage_devs]
  · rfl

/-- **W3 (one record).** Replaying the journal record of an accepted reading (wherever the batch's
    journal bytes sit in a segment: `X` is everything before them), on a world whose `dmeta`
    (every device's token, `seq` and `lastTs`) equals the live world's before the reading, gives
    the live world's `dmeta` after `appendReading`, and moves past exactly that record. -/
theorem replay_appendReading (w v : World) (o : Out) (d : Nat) (pt : ByteArray) (now ms : UInt64)
    (X rest : ByteArray) (stop : Nat) (seg : UInt32) (now' : UInt64)
    (hdm : w.dmeta = v.dmeta) (hd : d < w.nDevs) (hd32 : d < 2 ^ 32)
    (hlen : (encodeRecord v.enc (Codec.stride * d) pt 0 (v.lastTs d)).1.size < 65536)
    (hts : v.lastTs d < (rd64 pt 0).toInt64)
    (hstop : X.size + o.jrec.size + 11 + (encodeRecord v.enc (Codec.stride * d) pt 0 (v.lastTs d)).1.size ≤ stop) :
    (replayRecord w (X ++ (appendReading v o d pt now ms).2.jrec ++ rest) (X.size + o.jrec.size) stop seg now').1.dmeta =
        (appendReading v o d pt now ms).1.dmeta ∧
      (replayRecord w (X ++ (appendReading v o d pt now ms).2.jrec ++ rest) (X.size + o.jrec.size) stop seg now').2 =
        X.size + o.jrec.size + 11 + (encodeRecord v.enc (Codec.stride * d) pt 0 (v.lastTs d)).1.size ∧
      (replayRecord w (X ++ (appendReading v o d pt now ms).2.jrec ++ rest) (X.size + o.jrec.size) stop seg now').1.devs =
        w.devs := by
  rw [appendReading_jrec, appendReading_dmeta]
  have hrts := recordTs_rt v.enc (Codec.stride * d) pt 0 (v.lastTs d)
  generalize (encodeRecord v.enc (Codec.stride * d) pt 0 (v.lastTs d)).1 = rec at hlen hstop hrts ⊢
  have hseq : w.seq d = v.seq d := by simp [World.seq, hdm]
  have hlt : w.lastTs d = v.lastTs d := by simp [World.lastTs, hdm]
  have hb : X ++ (jhdr o.jrec d (v.seq d) rec.size ++ rec) ++ rest =
      jhdr (X ++ o.jrec) d (v.seq d) rec.size ++ rec ++ rest := by
    rw [jhdr_append]; simp [ByteArray.append_assoc]
  have hA : X.size + o.jrec.size = (X ++ o.jrec).size := by simp
  rw [hb, hA]
  obtain ⟨h1, h2, h3⟩ := replay_core w (X ++ o.jrec) rec rest d (v.seq d) stop seg now' (rd64 pt 0).toInt64 hseq hd hd32
    hlen (by rw [hlt]; exact hrts) (by rw [hlt]; exact hts) (by simp; omega)
  refine ⟨?_, by rw [h2], h3⟩
  rw [h1, hdm]; simp [World.seq]

/-- A batch's accepted readings, applied in order by the live server. -/
def liveRun (v : World) (o : Out) (now ms : UInt64) : List (Nat × ByteArray) → World × Out
  | [] => (v, o)
  | (d, pt) :: t => liveRun (appendReading v o d pt now ms).1 (appendReading v o d pt now ms).2 now ms t

/-- Each reading of the run was accepted (`checkPacket` guarantees `ts > lastTs` and a
    registered device) and its record fits the 16-bit length field. -/
def RunOk (now ms : UInt64) : World → Out → List (Nat × ByteArray) → Prop
  | _, _, [] => True
  | v, o, (d, pt) :: t =>
    d < v.nDevs ∧ d < 2 ^ 32 ∧ (encodeRecord v.enc (Codec.stride * d) pt 0 (v.lastTs d)).1.size < 65536 ∧
      v.lastTs d < (rd64 pt 0).toInt64 ∧
      RunOk now ms (appendReading v o d pt now ms).1 (appendReading v o d pt now ms).2 t

theorem liveRun_jrec (now ms : UInt64) : ∀ (rs : List (Nat × ByteArray)) (v : World) (o : Out),
    ∃ S, (liveRun v o now ms rs).2.jrec = o.jrec ++ S := by
  intro rs
  induction rs with
  | nil => intro v o; exact ⟨.empty, by simp [liveRun]⟩
  | cons x t ih =>
    intro v o
    obtain ⟨d, pt⟩ := x
    obtain ⟨S, hS⟩ := ih (appendReading v o d pt now ms).1 (appendReading v o d pt now ms).2
    simp only [liveRun]
    rw [hS, appendReading_jrec]
    have hj := jhdr_append o.jrec .empty d (v.seq d) (encodeRecord v.enc (Codec.stride * d) pt 0 (v.lastTs d)).1.size
    simp only [ByteArray.append_empty] at hj
    rw [hj]
    exact ⟨_, by rw [ByteArray.append_assoc, ByteArray.append_assoc]⟩

/-- **W3 (one batch).** The batch's journal payload, replayed by `replayFrame` from wherever it
    sits in a segment, turns a world whose `dmeta` and device table equal the live world's before
    the batch into one whose `dmeta` (all devices' `seq` and `lastTs`) equals the live world's
    after it. -/
theorem replay_run (now ms : UInt64) (X : ByteArray) (seg : UInt32) (now' : UInt64) :
    ∀ (rs : List (Nat × ByteArray)) (w v : World) (o : Out) (rest : ByteArray) (fuel : Nat),
    w.dmeta = v.dmeta → w.devs = v.devs → RunOk now ms v o rs → rs.length ≤ fuel →
    (replayFrame w (X ++ (liveRun v o now ms rs).2.jrec ++ rest) (X.size + o.jrec.size)
        (X.size + (liveRun v o now ms rs).2.jrec.size) seg now' fuel).dmeta =
      (liveRun v o now ms rs).1.dmeta := by
  intro rs
  induction rs with
  | nil =>
    intro w v o rest fuel hdm _ _ _
    simp only [liveRun]
    cases fuel with
    | zero => exact hdm
    | succ f => unfold replayFrame; simp [hdm]
  | cons x t ih =>
    intro w v o rest fuel hdm hdv hok hf
    obtain ⟨d, pt⟩ := x
    obtain ⟨hd, hd32, hlen, hts, hok'⟩ := hok
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    simp only [liveRun]
    generalize hr : appendReading v o d pt now ms = r at hok'
    obtain ⟨S, hS⟩ := liveRun_jrec now ms t r.1 r.2
    have hpos := encodeRecord_size_pos v.enc (Codec.stride * d) pt 0 (v.lastTs d)
    have hrj := appendReading_jrec v o d pt now ms
    rw [hr] at hrj
    have hrs : r.2.jrec.size = o.jrec.size + 11 + (encodeRecord v.enc (Codec.stride * d) pt 0 (v.lastTs d)).1.size := by
      rw [hrj, ByteArray.size_append, size_jhdr]
    have hb : X ++ (liveRun r.1 r.2 now ms t).2.jrec ++ rest = X ++ r.2.jrec ++ (S ++ rest) := by
      rw [hS]; simp [ByteArray.append_assoc]
    have hsz : (liveRun r.1 r.2 now ms t).2.jrec.size = r.2.jrec.size + S.size := by
      rw [hS, ByteArray.size_append]
    have hnd : d < w.nDevs := by unfold World.nDevs at *; rw [hdv]; exact hd
    obtain ⟨h1, h2, h3⟩ := replay_appendReading w v o d pt now ms X (S ++ rest)
      (X.size + (liveRun r.1 r.2 now ms t).2.jrec.size) seg now' hdm hnd hd32 hlen hts
      (by rw [hsz, hrs]; omega)
    rw [hr] at h1 h2 h3
    unfold replayFrame
    have c : ¬ (X.size + o.jrec.size ≥ X.size + (liveRun r.1 r.2 now ms t).2.jrec.size) := by
      rw [hsz, hrs]; omega
    simp only [c, ite_false]
    rw [hb]
    generalize hR : replayRecord w (X ++ r.2.jrec ++ (S ++ rest)) (X.size + o.jrec.size)
      (X.size + (liveRun r.1 r.2 now ms t).2.jrec.size) seg now' = R at h1 h2 h3
    obtain ⟨W', off⟩ := R
    dsimp only at h1 h2 h3 ⊢
    rw [← hb, h2, show X.size + o.jrec.size + 11 + (encodeRecord v.enc (Codec.stride * d) pt 0 (v.lastTs d)).1.size =
      X.size + r.2.jrec.size by rw [hrs]; omega]
    have := ih W' r.1 r.2 rest f (by rw [h1, ← hr]) (by rw [h3, hdv, ← hr, appendReading_devs]) hok' (by simp at hf; omega)
    exact this

theorem replayRecord_devs (w : World) (p : ByteArray) (o stop : Nat) (seg : UInt32) (now : UInt64) :
    (replayRecord w p o stop seg now).1.devs = w.devs := by
  unfold replayRecord
  dsimp only
  repeat (first | rfl | split)

theorem replayFrame_devs (p : ByteArray) (stop : Nat) (seg : UInt32) (now : UInt64) :
    ∀ (fuel : Nat) (w : World) (o : Nat), (replayFrame w p o stop seg now fuel).devs = w.devs := by
  intro fuel
  induction fuel with
  | zero => intro w o; rfl
  | succ f ih =>
    intro w o
    unfold replayFrame
    split
    · rfl
    · dsimp only; rw [ih, replayRecord_devs]

theorem liveRun_devs (now ms : UInt64) : ∀ (rs : List (Nat × ByteArray)) (v : World) (o : Out),
    (liveRun v o now ms rs).1.devs = v.devs := by
  intro rs
  induction rs with
  | nil => intro v o; rfl
  | cons x t ih => intro v o; obtain ⟨d, pt⟩ := x; simp only [liveRun]; rw [ih, appendReading_devs]

theorem liveRun_size (now ms : UInt64) : ∀ (rs : List (Nat × ByteArray)) (v : World) (o : Out),
    o.jrec.size + rs.length ≤ (liveRun v o now ms rs).2.jrec.size := by
  intro rs
  induction rs with
  | nil => intro v o; simp [liveRun]
  | cons x t ih =>
    intro v o; obtain ⟨d, pt⟩ := x; simp only [liveRun, List.length_cons]
    have h1 := ih (appendReading v o d pt now ms).1 (appendReading v o d pt now ms).2
    have h2 : (appendReading v o d pt now ms).2.jrec.size ≥ o.jrec.size + 1 := by
      rw [appendReading_jrec, ByteArray.size_append, size_jhdr]; omega
    omega

/-- Recovery's loop over one segment's parsed frames (`recover` runs it over the `Array`
    `parseFrames` returns). -/
def replayEntries (w : World) (sg : ByteArray) (s : UInt32) (now : UInt64) : List (Nat × Nat) → World
  | [] => w
  | (o, len) :: t => replayEntries (replayFrame w sg o (o + len) s now len) sg s now t

/-- Batches applied in order by the live server; each starts with an empty journal buffer. -/
def liveSeq (now ms : UInt64) : World → List (Out × List (Nat × ByteArray)) → World
  | v, [] => v
  | v, (o, rs) :: t => liveSeq now ms (liveRun v o now ms rs).1 t

/-- The journal frame payloads of those batches. -/
def payloads (now ms : UInt64) : World → List (Out × List (Nat × ByteArray)) → List ByteArray
  | _, [] => []
  | v, (o, rs) :: t => (liveRun v o now ms rs).2.jrec :: payloads now ms (liveRun v o now ms rs).1 t

def SeqOk (now ms : UInt64) : World → List (Out × List (Nat × ByteArray)) → Prop
  | _, [] => True
  | v, (o, rs) :: t => o.jrec = .empty ∧ RunOk now ms v o rs ∧ SeqOk now ms (liveRun v o now ms rs).1 t

/-- **W3 (segment).** A journal segment holding the frames of a sequence of batches (followed by
    anything), replayed frame by frame as `recover` does, turns a world whose `dmeta` and device
    table equal the live world's before the first batch into one whose `dmeta` equals the live
    world's after the last: every device's `seq` and `lastTs` are restored, so R1 (strictly
    increasing timestamps, replays rejected) continues across the crash. -/
theorem replay_segment (now ms : UInt64) (s : UInt32) (now' : UInt64) :
    ∀ (bs : List (Out × List (Nat × ByteArray))) (A T : ByteArray) (w v : World),
    w.dmeta = v.dmeta → w.devs = v.devs → SeqOk now ms v bs →
    (replayEntries w (A ++ (frames (payloads now ms v bs) ++ T)) s now' (entries A.size (payloads now ms v bs))).dmeta =
      (liveSeq now ms v bs).dmeta := by
  intro bs
  induction bs with
  | nil => intro A T w v hdm _ _; simpa [payloads, entries, replayEntries, liveSeq] using hdm
  | cons b t ih =>
    intro A T w v hdm hdv hok
    obtain ⟨o, rs⟩ := b
    obtain ⟨hj, hrun, hok'⟩ := hok
    simp only [payloads, entries, frames, replayEntries, liveSeq]
    generalize hJ : (liveRun v o now ms rs).2.jrec = J
    have hfe := frame_eq J
    generalize hH : push32 (push32 .empty J.size.toUInt32) (crc32c J 0 J.size.toUSize 0) = Hd at hfe
    have hHs : Hd.size = 8 := by rw [← hH, size_push32, size_push32]; rfl
    have hb : A ++ (frame J ++ frames (payloads now ms (liveRun v o now ms rs).1 t) ++ T) =
        (A ++ Hd) ++ J ++ (frames (payloads now ms (liveRun v o now ms rs).1 t) ++ T) := by
      rw [hfe]; simp [ByteArray.append_assoc]
    rw [hb]
    have hrr := replay_run now ms (A ++ Hd) s now' rs w v o (frames (payloads now ms (liveRun v o now ms rs).1 t) ++ T)
      J.size hdm hdv hrun (by have := liveRun_size now ms rs v o; rw [hJ] at this; omega)
    rw [hJ, hj] at hrr
    simp only [ByteArray.size_append, hHs, ByteArray.size_empty, Nat.add_zero] at hrr
    have hdv' : (replayFrame w ((A ++ Hd) ++ J ++ (frames (payloads now ms (liveRun v o now ms rs).1 t) ++ T))
        (A.size + 8) (A.size + 8 + J.size) s now' J.size).devs = (liveRun v o now ms rs).1.devs := by
      rw [replayFrame_devs, liveRun_devs, hdv]
    have hb2 : (A ++ Hd) ++ J ++ (frames (payloads now ms (liveRun v o now ms rs).1 t) ++ T) =
        (A ++ frame J) ++ (frames (payloads now ms (liveRun v o now ms rs).1 t) ++ T) := by
      rw [hfe]; simp [ByteArray.append_assoc]
    have hAs : (A ++ frame J).size = A.size + 8 + J.size := by rw [ByteArray.size_append, size_frame]; omega
    have := ih (A ++ frame J) T _ _ hrr hdv' hok'
    rw [hAs, ← hb2] at this
    exact this

/-- **R1 across a crash.** After that replay, every device's newest timestamp and sequence number
    are the live server's, so (by `replay_rejected`) a packet accepted after the restart is newer
    than every reading accepted before the crash in these batches. -/
theorem recovered_lastTs_seq (now ms : UInt64) (s : UInt32) (now' : UInt64)
    (bs : List (Out × List (Nat × ByteArray))) (A T : ByteArray) (w v : World)
    (hdm : w.dmeta = v.dmeta) (hdv : w.devs = v.devs) (hok : SeqOk now ms v bs) (d : Nat) :
    (replayEntries w (A ++ (frames (payloads now ms v bs) ++ T)) s now' (entries A.size (payloads now ms v bs))).lastTs d =
        (liveSeq now ms v bs).lastTs d ∧
      (replayEntries w (A ++ (frames (payloads now ms v bs) ++ T)) s now' (entries A.size (payloads now ms v bs))).seq d =
        (liveSeq now ms v bs).seq d := by
  have h := replay_segment now ms s now' bs A T w v hdm hdv hok
  exact ⟨by unfold World.lastTs; rw [h], by unfold World.seq; rw [h]⟩

end Ledger.Proofs