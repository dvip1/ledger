import Ledger.Render
import Spec.Json
/-! # C4: the decimal text the server renders parses back exactly

`pushScaled o k e` renders `k · 10^-e` ("23.45", "-0.005", "7"). `Spec.Json.parseDecimal` reads
the JSON number grammar's `[-] int [. digits]` into (mantissa, fraction digits). C4: the rendered
bytes parse back to exactly `(k, e)`, so a correctly rounded client gets the double nearest to
`k · 10^-e` (with C3, the exact float32 the device sent). -/
set_option linter.unusedSimpArgs false

namespace Ledger.Proofs
open Ledger Ledger.Render Spec.Json

theorem toList_push (b : ByteArray) (c : UInt8) : (b.push c).data.toList = b.data.toList ++ [c] := by
  simp [ByteArray.push]

theorem toList_pushNat (b : ByteArray) (n : Nat) : (pushNat b n).data.toList = b.data.toList ++ natDigits n := by
  induction n using Nat.strongRecOn generalizing b with
  | _ n ih =>
    unfold pushNat natDigits
    by_cases h : n < 10
    · simp only [h, ite_true, dite_true, toList_push]
    · simp only [h, ite_false, dite_false, toList_push]
      rw [ih (n / 10) (by omega), List.append_assoc]

theorem toList_foldl_push (l : List UInt8) : ∀ (o : ByteArray),
    (l.foldl (fun o c => o.push c) o).data.toList = o.data.toList ++ l := by
  induction l with
  | nil => intro o; simp
  | cons c t ih => intro o; simp only [List.foldl_cons]; rw [ih, toList_push, List.append_assoc]; rfl

theorem digit_facts (d : Nat) (h : d < 10) :
    isDigit (48 + d).toUInt8 = true ∧ ((48 + d).toUInt8 - 48).toNat = d ∧ (48 + d).toUInt8 ≠ 46 ∧
      (48 + d).toUInt8 ≠ 45 ∧ ((48 + d).toUInt8 ≠ 48 ↔ d ≠ 0) := by
  have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem natDigits_digits : ∀ n, ∀ c ∈ natDigits n, isDigit c = true := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro c hc
    unfold natDigits at hc
    split at hc
    · rw [List.mem_singleton] at hc; subst hc; exact (digit_facts n (by omega)).1
    · rw [List.mem_append, List.mem_singleton] at hc
      rcases hc with hc | hc
      · exact ih (n / 10) (by omega) c hc
      · subst hc; exact (digit_facts (n % 10) (by omega)).1

theorem isDigit_ne46 (c : UInt8) (h : isDigit c = true) : c ≠ 46 := by
  intro e; subst e; simp [isDigit] at h

theorem digitsVal_append : ∀ (l1 l2 : List UInt8) (acc : Nat),
    digitsVal (l1 ++ l2) acc = digitsVal l2 (digitsVal l1 acc) := by
  intro l1
  induction l1 with
  | nil => intro l2 acc; rfl
  | cons c t ih => intro l2 acc; simp only [List.cons_append, digitsVal]; rw [ih]

theorem digitsVal_natDigits : ∀ n acc, digitsVal (natDigits n) acc = acc * 10 ^ (natDigits n).length + n := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro acc
    unfold natDigits
    split
    · next h => simp only [digitsVal, (digit_facts n h).2.1, List.length_singleton, Nat.pow_one]
    · next h =>
      rw [digitsVal_append, ih (n / 10) (by omega)]
      simp only [digitsVal, List.length_append, List.length_singleton, (digit_facts (n % 10) (by omega)).2.1]
      rw [Nat.pow_succ]
      have := Nat.div_add_mod n 10
      rw [Nat.add_mul, ← Nat.mul_assoc]
      omega

theorem digitsVal_zeros : ∀ k acc, digitsVal (List.replicate k (48 : UInt8)) acc = acc * 10 ^ k := by
  intro k
  induction k with
  | zero => intro acc; simp [digitsVal]
  | succ k ih => intro acc; simp only [List.replicate_succ, digitsVal]; rw [ih, show ((48 : UInt8) - 48).toNat = 0 from rfl, Nat.add_zero, Nat.pow_succ, Nat.mul_comm (10 ^ k) 10, Nat.mul_assoc]

theorem natDigits_cons : ∀ n, ∃ c t, natDigits n = c :: t ∧ isDigit c = true ∧ (1 ≤ n → c ≠ 48) ∧
    (t = [] ↔ n < 10) := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    unfold natDigits
    split
    · next h =>
      have f := digit_facts n h
      exact ⟨_, [], rfl, f.1, fun h1 => f.2.2.2.2.mpr (by omega), by simp [h]⟩
    · next h =>
      obtain ⟨c, t, ht, hd, hz, _⟩ := ih (n / 10) (by omega)
      rw [ht]
      exact ⟨c, t ++ _, rfl, hd, fun _ => hz (by omega), by simp; omega⟩

theorem validInt_natDigits (n : Nat) : validInt (natDigits n) = true := by
  obtain ⟨c, t, ht, hd, hz, hl⟩ := natDigits_cons n
  rw [ht]
  unfold validInt
  cases t with
  | nil => exact hd
  | cons c2 t2 =>
    have hn : 1 ≤ n := by
      rcases Nat.lt_or_ge n 1 with h | h
      · have := hl.mpr (by omega); simp at this
      · exact h
    have hall := natDigits_digits n
    rw [ht] at hall
    show (isDigit c && c != 48 && (c :: c2 :: t2).all isDigit) = true
    simp only [hd, Bool.true_and, Bool.and_eq_true, List.all_eq_true]
    exact ⟨by simpa using hz hn, fun x hx => hall x hx⟩

theorem natDigits_length_le : ∀ n e, 1 ≤ e → n < 10 ^ e → (natDigits n).length ≤ e := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro e he hn
    unfold natDigits
    split
    · simp; omega
    · next h =>
      obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
      have he' : 1 ≤ e' := by
        cases e' with
        | zero => simp at hn; omega
        | succ _ => omega
      have := ih (n / 10) (by omega) e' he' (by rw [Nat.pow_succ] at hn; omega)
      simp; omega

theorem takeWhile_dot (ip fp : List UInt8) (h : ∀ c ∈ ip, c ≠ 46) :
    (ip ++ 46 :: fp).takeWhile (· != 46) = ip ∧ (ip ++ 46 :: fp).dropWhile (· != 46) = 46 :: fp := by
  induction ip with
  | nil => simp
  | cons c t ih =>
    have hc : c ≠ 46 := h c (by simp)
    obtain ⟨a, b⟩ := ih (fun x hx => h x (by simp [hx]))
    simp [List.takeWhile_cons, List.dropWhile_cons, hc, a, b]

theorem takeWhile_nodot (ip : List UInt8) (h : ∀ c ∈ ip, c ≠ 46) :
    ip.takeWhile (· != 46) = ip ∧ ip.dropWhile (· != 46) = [] := by
  induction ip with
  | nil => simp
  | cons c t ih =>
    have hc : c ≠ 46 := h c (by simp)
    obtain ⟨a, b⟩ := ih (fun x hx => h x (by simp [hx]))
    simp [List.takeWhile_cons, List.dropWhile_cons, hc, a, b]

/-- The rendered text: an optional "-" and digits, or digits "." fraction-digits. -/
theorem parse_body (n e : Nat) (neg : Bool) (body : List UInt8)
    (hb : body = if e = 0 then natDigits n else
      natDigits (n / 10 ^ e) ++ 46 :: (List.replicate (e - (natDigits (n % 10 ^ e)).length) 48 ++ natDigits (n % 10 ^ e))) :
    parseDecimal ((if neg then [45] else []) ++ body) = some (if neg then -(n : Int) else n, e) := by
  obtain ⟨c, t, hct, hd⟩ : ∃ c t, body = c :: t ∧ isDigit c = true := by
    rw [hb]
    split
    · obtain ⟨c, t, ht, hd, _⟩ := natDigits_cons n; exact ⟨c, t, ht, hd⟩
    · obtain ⟨c, t, ht, hd, _⟩ := natDigits_cons (n / 10 ^ e); exact ⟨c, _, by rw [ht]; rfl, hd⟩
  have hc45 : c ≠ 45 := by intro e; subst e; simp [isDigit] at hd
  unfold parseDecimal
  cases neg
  · simp only [Bool.false_eq_true, ite_false, List.nil_append]
    rw [hct]
    split
    · next heq => simp at heq; exact absurd heq.1 hc45
    · rw [← hct]
      dsimp only
      simp only [Bool.false_eq_true, ite_false]
      by_cases he : e = 0
      · subst he
        simp only [ite_true] at hb
        subst hb
        obtain ⟨a, b⟩ := takeWhile_nodot (natDigits n) (fun c hc => isDigit_ne46 c (natDigits_digits n c hc))
        rw [a, b, validInt_natDigits]
        simp [digitsVal_natDigits]
      · simp only [he, ite_false] at hb
        subst hb
        have hp : 0 < 10 ^ e := Nat.pow_pos (by omega)
        have hlen := natDigits_length_le (n % 10 ^ e) e (by omega) (Nat.mod_lt _ hp)
        obtain ⟨a, b⟩ := takeWhile_dot (natDigits (n / 10 ^ e))
          (List.replicate (e - (natDigits (n % 10 ^ e)).length) 48 ++ natDigits (n % 10 ^ e))
          (fun c hc => isDigit_ne46 c (natDigits_digits _ c hc))
        rw [a, b, validInt_natDigits]
        have hfl : (List.replicate (e - (natDigits (n % 10 ^ e)).length) (48 : UInt8) ++ natDigits (n % 10 ^ e)).length = e := by
          simp; omega
        have hne : (List.replicate (e - (natDigits (n % 10 ^ e)).length) (48 : UInt8) ++ natDigits (n % 10 ^ e)).isEmpty = false := by
          rw [List.isEmpty_eq_false_iff_exists_mem]
          obtain ⟨c, t, ht, _⟩ := natDigits_cons (n % 10 ^ e)
          exact ⟨c, by rw [ht]; simp⟩
        have hall : (List.replicate (e - (natDigits (n % 10 ^ e)).length) (48 : UInt8) ++ natDigits (n % 10 ^ e)).all isDigit = true := by
          rw [List.all_eq_true]
          intro x hx
          rw [List.mem_append] at hx
          rcases hx with hx | hx
          · rw [List.eq_of_mem_replicate hx]; rfl
          · exact natDigits_digits _ x hx
        simp only [Bool.not_true, Bool.false_eq_true, ite_false, hne, hall, Bool.not_true, Bool.or_false, hfl]
        rw [digitsVal_append, digitsVal_append, digitsVal_natDigits, digitsVal_zeros, digitsVal_natDigits]
        have hdm := Nat.div_add_mod n (10 ^ e)
        have hpow : (0 * 10 ^ (natDigits (n / 10 ^ e)).length + n / 10 ^ e) * 10 ^ (e - (natDigits (n % 10 ^ e)).length) *
            10 ^ (natDigits (n % 10 ^ e)).length = n / 10 ^ e * 10 ^ e := by
          rw [Nat.zero_mul, Nat.zero_add, Nat.mul_assoc, ← Nat.pow_add, Nat.sub_add_cancel hlen]
        rw [hpow]
        have : n / 10 ^ e * 10 ^ e + n % 10 ^ e = n := by rw [Nat.mul_comm]; exact hdm
        rw [this]
  · simp only [ite_true, List.singleton_append]
    by_cases he : e = 0
    · subst he
      simp only [ite_true] at hb
      subst hb
      obtain ⟨a, b⟩ := takeWhile_nodot (natDigits n) (fun c hc => isDigit_ne46 c (natDigits_digits n c hc))
      rw [a, b, validInt_natDigits]
      simp [digitsVal_natDigits]
    · simp only [he, ite_false] at hb
      subst hb
      have hp : 0 < 10 ^ e := Nat.pow_pos (by omega)
      have hlen := natDigits_length_le (n % 10 ^ e) e (by omega) (Nat.mod_lt _ hp)
      obtain ⟨a, b⟩ := takeWhile_dot (natDigits (n / 10 ^ e))
        (List.replicate (e - (natDigits (n % 10 ^ e)).length) 48 ++ natDigits (n % 10 ^ e))
        (fun c hc => isDigit_ne46 c (natDigits_digits _ c hc))
      rw [a, b, validInt_natDigits]
      have hfl : (List.replicate (e - (natDigits (n % 10 ^ e)).length) (48 : UInt8) ++ natDigits (n % 10 ^ e)).length = e := by
        simp; omega
      have hne : (List.replicate (e - (natDigits (n % 10 ^ e)).length) (48 : UInt8) ++ natDigits (n % 10 ^ e)).isEmpty = false := by
        rw [List.isEmpty_eq_false_iff_exists_mem]
        obtain ⟨c, t, ht, _⟩ := natDigits_cons (n % 10 ^ e)
        exact ⟨c, by rw [ht]; simp⟩
      have hall : (List.replicate (e - (natDigits (n % 10 ^ e)).length) (48 : UInt8) ++ natDigits (n % 10 ^ e)).all isDigit = true := by
        rw [List.all_eq_true]
        intro x hx
        rw [List.mem_append] at hx
        rcases hx with hx | hx
        · rw [List.eq_of_mem_replicate hx]; rfl
        · exact natDigits_digits _ x hx
      simp only [Bool.not_true, Bool.false_eq_true, ite_false, hne, hall, Bool.not_true, Bool.or_false, hfl]
      rw [digitsVal_append, digitsVal_append, digitsVal_natDigits, digitsVal_zeros, digitsVal_natDigits]
      have hdm := Nat.div_add_mod n (10 ^ e)
      have hpow : (0 * 10 ^ (natDigits (n / 10 ^ e)).length + n / 10 ^ e) * 10 ^ (e - (natDigits (n % 10 ^ e)).length) *
          10 ^ (natDigits (n % 10 ^ e)).length = n / 10 ^ e * 10 ^ e := by
        rw [Nat.zero_mul, Nat.zero_add, Nat.mul_assoc, ← Nat.pow_add, Nat.sub_add_cancel hlen]
      rw [hpow]
      have : n / 10 ^ e * 10 ^ e + n % 10 ^ e = n := by rw [Nat.mul_comm]; exact hdm
      rw [this]

theorem toList_pushScaled (k : Int) (e : Nat) :
    (pushScaled .empty k e).data.toList = (if k < 0 then [45] else []) ++
      (if e = 0 then natDigits k.natAbs else
        natDigits (k.natAbs / 10 ^ e) ++ 46 :: (List.replicate (e - (natDigits (k.natAbs % 10 ^ e)).length) 48 ++
          natDigits (k.natAbs % 10 ^ e))) := by
  unfold pushScaled
  have ho : (if k < 0 then ByteArray.empty.push 45 else ByteArray.empty).data.toList = (if k < 0 then [45] else []) := by
    split <;> simp [ByteArray.push]
  dsimp only
  by_cases he : e = 0
  · simp only [he, beq_self_eq_true, ite_true, toList_pushNat, ho]
  · have : (e == 0) = false := by simp [he]
    simp only [this, he, Bool.false_eq_true, ite_false, toList_foldl_push, toList_push, toList_pushNat, ho,
      List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]

/-- **C4.** The decimal text `pushScaled` renders for `k · 10^-e` parses back to exactly `(k, e)`. -/
theorem parseDecimal_pushScaled (k : Int) (e : Nat) :
    parseDecimal (pushScaled .empty k e).data.toList = some (k, e) := by
  rw [toList_pushScaled]
  have hpb := parse_body k.natAbs e (decide (k < 0)) _ rfl
  have hk : (if decide (k < 0) = true then -(k.natAbs : Int) else (k.natAbs : Int)) = k := by
    by_cases h : k < 0 <;> simp [h] <;> omega
  rw [hk] at hpb
  have hpre : (if k < 0 then [(45 : UInt8)] else []) = (if decide (k < 0) = true then [45] else []) := by simp
  rw [hpre]
  exact hpb

end Ledger.Proofs
