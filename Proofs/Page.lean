import Ledger.Store
import Proofs.Stream
/-! # Q1 (partial): the real page decoder renders the stream it was given

`Store.decodePage` is the query loop over one page. For a page that is a device's record stream
(`encodeStream`), with every timestamp in `[lo, hi]` and a limit not reached, its JSON body is the
readings rendered in order: the body grows by `pushDecoded` of exactly the outputs that
`decodeStream` produces (and C7 says those are the readings, bit-exact). -/
set_option linter.unusedSimpArgs false

namespace Ledger.Proofs
open Ledger Ledger.Codec

attribute [local irreducible] nCols

theorem encodeRecord_size_pos (st : ByteArray) (base : Nat) (pt : ByteArray) (po : Nat) (prevTs : Int64) :
    0 < (encodeRecord st base pt po prevTs).1.size := by
  cases h0 : (st.get! base == 0)
  · rw [encodeRecord_regular _ _ _ _ _ h0]
    dsimp only
    generalize classifyCols st pt po base 0 (ByteArray.emptyWithCapacity (4 * nCols)) 0 nCols = km
    obtain ⟨ks, mask⟩ := km
    dsimp only
    have ok1 := wr_ok _ 0 1 w0_valid (by decide)
    have hl1 : wlen (wr (ByteArray.emptyWithCapacity 80, 0, 0) 0 1) = 1 := by
      rw [wlen_wr _ _ _ w0_valid (by decide), w0_len]; rfl
    generalize wr (ByteArray.emptyWithCapacity 80, 0, 0) 0 1 = w1 at *
    have ok2 := encTs_ok w1 (rd64 pt po).toInt64 prevTs ok1.1
    generalize encTs w1 (rd64 pt po).toInt64 prevTs = w2 at *
    have ok3 := encMask_ok w2 mask ok2.1
    generalize encMask w2 mask = w3 at *
    obtain ⟨buf, acc, n⟩ := w3
    have okr := encCols_valid pt ks po base mask nCols 0 st buf acc n ok3.1
    generalize encCols pt ks po base mask 0 st buf acc n nCols = r at *
    have E1 : Extends w1 r.1 := Extends.trans ok2.2 (Extends.trans ok3.2 okr.2)
    have := wlen_le_size r.1
    have := E1.1
    omega
  · rw [encodeRecord_reset _ _ _ _ _ h0]
    dsimp only
    have ok1 := wr_ok _ 1 1 w0_valid (by decide)
    have hl1 : wlen (wr (ByteArray.emptyWithCapacity 80, 0, 0) 1 1) = 1 := by
      rw [wlen_wr _ _ _ w0_valid (by decide), w0_len]; rfl
    generalize wr (ByteArray.emptyWithCapacity 80, 0, 0) 1 1 = w1 at *
    have ok2 := wr64_ok w1 (rd64 pt po).toInt64.toUInt64 ok1.1
    generalize wr64 w1 (rd64 pt po).toInt64.toUInt64 = w2 at *
    obtain ⟨buf, acc, n⟩ := w2
    have okr := encResetCols_valid pt po base nCols 0 (resetState st base) buf acc n ok2.1
    generalize encResetCols pt po base 0 (resetState st base) buf acc n nCols = r at *
    have E1 : Extends w1 r.1 := Extends.trans ok2.2.1 okr.2
    have := wlen_le_size r.1
    have := E1.1
    omega

/-- The body `decodePage` builds from decoded outputs (all in range, limit not reached). -/
def renderAll (body : ByteArray) (cnt : Nat) : List (Int64 × ByteArray) → ByteArray
  | [] => body
  | (_, out) :: t => renderAll (pushDecoded (if cnt > 0 then body.push 44 else body) out 0) (cnt + 1) t

theorem extract_zero_zero (b : ByteArray) : b.extract 0 0 = .empty := ByteArray.extract_same

theorem size_encodeStream_ge : ∀ (pts : List ByteArray) (st : ByteArray) (prev : Int64),
    pts.length ≤ (encodeStream st prev pts).1.size := by
  intro pts
  induction pts with
  | nil => intro _ _; simp
  | cons pt t ih =>
    intro st prev
    simp only [encodeStream, ByteArray.size_append, List.length_cons]
    have := encodeRecord_size_pos st 0 pt 0 prev
    have := ih (encodeRecord st 0 pt 0 prev).2 (rd64 pt 0).toInt64
    omega

/-- **Q1 (page level).** On a page holding a device's record stream, with every timestamp in
    `[lo, hi]` and the limit not reached, `decodePage` appends exactly the rendering of the decoded
    stream, in order. -/
theorem decodePage_stream : ∀ (pts : List ByteArray) (pre : ByteArray) (st : ByteArray) (prev : Int64)
    (lo hi : Int) (lim : Nat) (q : QState) (fuel : Nat),
    (∀ pt ∈ pts, lo ≤ (rd64 pt 0).toInt64.toInt ∧ (rd64 pt 0).toInt64.toInt ≤ hi) →
    q.cnt + pts.length < lim → q.done = false → q.st = st → q.prev = prev → pts.length ≤ fuel →
    (decodePage (pre ++ (encodeStream st prev pts).1) lo hi lim q (8 * pre.size) fuel).body =
      renderAll q.body q.cnt (decodeStream (pre ++ (encodeStream st prev pts).1) (8 * pre.size) st prev pts.length) := by
  intro pts
  induction pts with
  | nil =>
    intro pre st prev lo hi lim q fuel _ _ hd _ _ _
    simp only [encodeStream, decodeStream, renderAll]
    cases fuel with
    | zero => rfl
    | succ f =>
      unfold decodePage
      have : 8 * pre.size + 8 > 8 * (pre ++ ByteArray.empty).size := by simp
      simp [this, hd, decodeStream, renderAll]
  | cons pt t ih =>
    intro pre st prev lo hi lim q fuel hr hlim hd hst hpv hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    simp only [encodeStream, List.length_cons, decodeStream]
    generalize hr0 : encodeRecord st 0 pt 0 prev = r
    have hpos := encodeRecord_size_pos st 0 pt 0 prev
    rw [hr0] at hpos
    generalize hR : (encodeStream r.2 (rd64 pt 0).toInt64 t).1 = R
    have hb : pre ++ (r.1 ++ R) = pre ++ r.1 ++ R := by simp [ByteArray.append_assoc]
    rw [hb]
    have hdec := record_rt st 0 pt 0 prev (pre ++ r.1 ++ R) pre.size .empty
      (by rw [hr0]; exact fun k hk => embed_mid _ _ _ k hk)
      (by rw [hr0]; simp [ByteArray.size_append])
    rw [hr0] at hdec
    rw [hdec]
    dsimp only
    unfold decodePage
    have c1 : ¬ (8 * pre.size + 8 > 8 * (pre ++ r.1 ++ R).size) := by
      simp [ByteArray.size_append]; omega
    simp only [hd, Bool.false_or, c1, Bool.false_eq_true, ite_false]
    rw [extract_zero_zero, hst, hpv, hdec]
    dsimp only
    have hin := hr pt (by simp)
    have c2 : ¬ ((rd64 pt 0).toInt64.toInt > hi) := by omega
    have c3 : (rd64 pt 0).toInt64.toInt ≥ lo := hin.1
    simp only [c2, c3, ite_false, ite_true, renderAll]
    have := ih (pre ++ r.1) r.2 (rd64 pt 0).toInt64 lo hi lim
      { q with body := pushDecoded (if q.cnt > 0 then q.body.push 44 else q.body)
                        (encOutRecord st 0 pt 0 ByteArray.empty) 0,
               cnt := q.cnt + 1, st := r.2, prev := (rd64 pt 0).toInt64,
               scratch := encOutRecord st 0 pt 0 ByteArray.empty,
               done := decide (q.cnt + 1 ≥ lim) } f
      (fun p hp => hr p (by simp [hp])) (by simp at hlim ⊢; omega) (by simp at hlim ⊢; omega) rfl rfl (by simp at hf; omega)
    rw [ByteArray.size_append, Nat.mul_add, hR] at this
    rw [Nat.mul_add]
    exact this

end Ledger.Proofs
