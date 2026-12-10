import Proofs.Meaning
/-! # C7: a stream of records decodes to the stream of readings

`encodeStream` is what ingest does for one device: encode each reading against the running codec
state, with the previous reading's timestamp, and append the record bytes. `decodeStream` is the
query-side loop: decode record after record, threading state and timestamp. -/
set_option linter.unusedSimpArgs false

namespace Ledger.Proofs
open Ledger Ledger.Codec

theorem byteZ_append (a b : ByteArray) (i : Nat) :
    byteZ (a ++ b) i = if i < a.size then byteZ a i else byteZ b (i - a.size) := by
  unfold byteZ
  by_cases h1 : i < a.size
  · have h2 : i < (a ++ b).size := by rw [ByteArray.size_append]; omega
    simp only [h1, h2, dite_true, ite_true]
    exact ByteArray.getElem_append_left h1
  · simp only [h1, ite_false]
    by_cases h3 : i < (a ++ b).size
    · have h4 : i - a.size < b.size := by rw [ByteArray.size_append] at h3; omega
      simp only [h3, h4, dite_true]
      exact ByteArray.getElem_append_right (by omega)
    · have h4 : ¬ i - a.size < b.size := by rw [ByteArray.size_append] at h3; omega
      simp [h3, h4]
      intro h; rw [ByteArray.size_append] at h3; omega

theorem bitOf_append (a b : ByteArray) (k : Nat) :
    bitOf (a ++ b) k = if k < 8 * a.size then bitOf a k else bitOf b (k - 8 * a.size) := by
  unfold bitOf
  rw [byteZ_append]
  by_cases h : k < 8 * a.size
  · have : k / 8 < a.size := by omega
    simp [h, this]
  · have : ¬ k / 8 < a.size := by omega
    simp only [h, this, ite_false]
    have e1 : k / 8 - a.size = (k - 8 * a.size) / 8 := by omega
    have e2 : k % 8 = (k - 8 * a.size) % 8 := by omega
    rw [e1, e2]

/-- Bytes `pre ++ r ++ post` carry `r` at byte `pre.size`. -/
theorem embed_mid (pre r post : ByteArray) (k : Nat) (hk : k < 8 * r.size) :
    bitOf (pre ++ r ++ post) (8 * pre.size + k) = bitOf r k := by
  rw [bitOf_append, ByteArray.size_append]
  have : 8 * pre.size + k < 8 * (pre.size + r.size) := by omega
  simp only [this, ite_true]
  rw [bitOf_append]
  have : ¬ 8 * pre.size + k < 8 * pre.size := by omega
  simp only [this, ite_false, Nat.add_sub_cancel_left]

/-- Ingest for one device: encode each plaintext and append the record. -/
def encodeStream (st : ByteArray) (prev : Int64) : List ByteArray → ByteArray × ByteArray
  | [] => (.empty, st)
  | pt :: t =>
    let r := encodeRecord st 0 pt 0 prev
    let rest := encodeStream r.2 (rd64 pt 0).toInt64 t
    (r.1 ++ rest.1, rest.2)

/-- Query side: decode `n` records starting at bit `pos`. -/
def decodeStream (b : ByteArray) (pos : Nat) (st : ByteArray) (prev : Int64) : Nat → List (Int64 × ByteArray)
  | 0 => []
  | n+1 =>
    match decodeRecord b pos st 0 prev .empty with
    | none => []
    | some (pos', st', out, ts) => (ts, out) :: decodeStream b pos' st' ts n

/-- What a decoded reading must be: the plaintext's timestamp, then 64 pairs rendering to its
    sensors exactly. -/
def DecodesTo (pt : ByteArray) (d : Int64 × ByteArray) : Prop :=
  d.1 = (rd64 pt 0).toInt64 ∧
    ∃ l, l.length = 64 ∧ PairsOk pt 0 0 l ∧ d.2 = pushPairs (push64 .empty (rd64 pt 0).toInt64.toUInt64) l

/-- Readings and decoded results correspond one to one, in order. -/
def Matches : List ByteArray → List (Int64 × ByteArray) → Prop
  | [], [] => True
  | p :: ps, d :: ds => DecodesTo p d ∧ Matches ps ds
  | _, _ => False

/-- **C7.** The records of a stream, placed anywhere in a byte array, decode in order to the
    readings that were encoded, each exactly. -/
theorem stream_roundtrip : ∀ (pts : List ByteArray) (st : ByteArray) (prev : Int64) (pre post : ByteArray),
    Matches pts
      (decodeStream (pre ++ (encodeStream st prev pts).1 ++ post) (8 * pre.size) st prev pts.length) := by
  intro pts
  induction pts with
  | nil => intro st prev pre post; simp [decodeStream, Matches]
  | cons pt t ih =>
    intro st prev pre post
    simp only [encodeStream, List.length_cons, decodeStream]
    generalize hr : encodeRecord st 0 pt 0 prev = r
    have hb : pre ++ (r.1 ++ (encodeStream r.2 (rd64 pt 0).toInt64 t).1) ++ post =
        pre ++ r.1 ++ ((encodeStream r.2 (rd64 pt 0).toInt64 t).1 ++ post) := by
      simp [ByteArray.append_assoc]
    rw [hb]
    obtain ⟨l, hlen, hok, hdec⟩ := record_roundtrip st 0 pt 0 prev (pre ++ r.1 ++ ((encodeStream r.2 (rd64 pt 0).toInt64 t).1 ++ post))
      pre.size .empty (by rw [hr]; exact fun k hk => embed_mid _ _ _ k hk)
      (by rw [hr]; simp [ByteArray.size_append])
    rw [hr] at hdec
    rw [hdec]
    dsimp only
    refine ⟨⟨rfl, l, hlen, hok, rfl⟩, ?_⟩
    have := ih r.2 (rd64 pt 0).toInt64 (pre ++ r.1) post
    rw [ByteArray.size_append, Nat.mul_add] at this
    have hb2 : pre ++ r.1 ++ (encodeStream r.2 (rd64 pt 0).toInt64 t).1 ++ post =
        pre ++ r.1 ++ ((encodeStream r.2 (rd64 pt 0).toInt64 t).1 ++ post) := by
      simp [ByteArray.append_assoc]
    rw [hb2] at this
    rw [Nat.mul_add]
    exact this

end Ledger.Proofs
