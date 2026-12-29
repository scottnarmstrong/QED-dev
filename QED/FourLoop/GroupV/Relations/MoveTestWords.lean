/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Relations.MoveTestParts

/-!
# Move Test Words

Decodes packed polynomial terms and proves that merging the terms adds their coefficients.
-/

@[expose] public section

open QED.DimReg.GaussCert

namespace QED.FourLoop.GroupV.Relations.MoveTestProof

/-- Reads the monomial key of a packed term. -/
def wordKey (x : ℕ) : ℕ := x / 18446744073709551616
/-- Reads the positive coefficient field of a packed term. -/
def wordPos (x : ℕ) : ℕ := x / 4294967296 % 4294967296
/-- Reads the negative coefficient field of a packed term. -/
def wordNeg (x : ℕ) : ℕ := x % 4294967296
/-- Packs a monomial key and its two coefficient fields. -/
def word (k p n : ℕ) : ℕ := k * 18446744073709551616 + p * 4294967296 + n

/-- Reassembles a packed term from its key and unsigned coefficient fields. -/
theorem word_parts (x : ℕ) : word (wordKey x) (wordPos x) (wordNeg x) = x := by
  unfold word wordKey wordPos wordNeg
  omega

/-- A packed term with coefficient fields below `2 ^ 32` gives back its key and its two fields. -/
theorem word_digits (k p n : ℕ) (hp : p < 4294967296) (hn : n < 4294967296) :
    wordKey (word k p n) = k ∧ wordPos (word k p n) = p ∧ wordNeg (word k p n) = n := by
  unfold word wordKey wordPos wordNeg
  omega

/-- The lowest 64 bits of a packed term are its two coefficient fields. -/
theorem word_low (x : ℕ) : x &&& 0xffffffffffffffff = wordPos x * 4294967296 + wordNeg x := by
  rw [Nat.and_two_pow_sub_one_eq_mod x 64]
  change x % 18446744073709551616 = _
  unfold wordPos wordNeg
  omega

/-- The upper half of the lowest 64 bits of a packed term is its positive field. -/
theorem word_pos_bits (x : ℕ) : (x &&& 0xffffffffffffffff) >>> 32 = wordPos x := by
  rw [word_low, Nat.shiftRight_eq_div_pow]
  change (wordPos x * 4294967296 + wordNeg x) / 4294967296 = wordPos x
  have := Nat.mod_lt x (by decide : 0 < (4294967296 : ℕ))
  unfold wordNeg
  omega

/-- The lowest 32 bits of a packed term are its negative field. -/
theorem word_neg_bits (x : ℕ) : x &&& 0xffffffff = wordNeg x := by
  exact Nat.and_two_pow_sub_one_eq_mod x 32

/-- The bits of a packed term from bit 64 on are its key. -/
theorem word_key_bits (x : ℕ) : x >>> 64 = wordKey x := Nat.shiftRight_eq_div_pow _ _

/-- Sums the two unsigned coefficient fields of a packed term. -/
def wordMass (x : ℕ) : ℕ := wordPos x + wordNeg x
/-- Returns the signed coefficient of a packed term. -/
def wordCoeff (x : ℕ) : ℤ := (wordPos x : ℤ) - wordNeg x

/-- Sums the unsigned coefficient fields over a list of packed terms. -/
def mass (l : List ℕ) : ℕ := (l.map wordMass).sum

/-- Evaluates the terms using the supplied interpretation of the monomial keys. -/
def wordSum {R : Type*} [Ring R] (l : List ℕ) (F : ℕ → R) : R :=
  (l.map fun x => (wordCoeff x : R) * F (wordKey x)).sum

/-- Asserts that a predicate holds on the keys of all packed terms in a list. -/
def GoodKeys (P : ℕ → Prop) (l : List ℕ) : Prop :=
  ∀ x ∈ l, P (wordKey x)

/-- The empty list has mass zero. -/
@[simp] theorem mass_nil : mass [] = 0 := rfl
/-- The mass of a list with a first term is the mass of this term plus that of the rest. -/
@[simp] theorem mass_cons (x : ℕ) (l : List ℕ) : mass (x :: l) = wordMass x + mass l := rfl
/-- The value of the empty list of terms is zero. -/
@[simp] theorem wordSum_nil {R : Type*} [Ring R] (F : ℕ → R) : wordSum [] F = 0 := rfl
/-- The value of a list with a first term is its coefficient times the value of its key plus the
value of the rest. -/
@[simp] theorem wordSum_cons {R : Type*} [Ring R] (x : ℕ) (l : List ℕ) (F : ℕ → R) :
    wordSum (x :: l) F = (wordCoeff x : R) * F (wordKey x) + wordSum l F := rfl
/-- A predicate holds on all keys of a list with a first term if and only if it holds on this key
and on the rest. -/
@[simp] theorem goodKeys_cons (P : ℕ → Prop) (x : ℕ) (l : List ℕ) :
    GoodKeys P (x :: l) ↔ P (wordKey x) ∧ GoodKeys P l := List.forall_mem_cons

/-- The mass of a term of a list is at most the mass of the list. -/
theorem wordMass_le {x : ℕ} {l : List ℕ} (h : x ∈ l) : wordMass x ≤ mass l :=
  List.le_sum_of_mem (List.mem_map_of_mem h)

private theorem xor_small (a b : ℕ) : Nat.ble (a ^^^ b) 0xffffffffffffffff = true ↔
    wordKey a = wordKey b := by
  rw [Nat.ble_eq, show ∀ z : ℕ, z ≤ 0xffffffffffffffff ↔ z / 18446744073709551616 = 0
    from fun z => by omega]
  change (a ^^^ b) / 2 ^ 64 = 0 ↔ _
  rw [Nat.xor_div_two_pow]
  change (wordKey a ^^^ wordKey b) = 0 ↔ _
  constructor
  · intro h
    have hx := congrArg (fun x => wordKey a ^^^ x) h
    simpa only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor, Nat.xor_zero] using hx.symm
  · rintro h
    rw [h, Nat.xor_self]

private theorem merge_digits {a b : ℕ}
    (hm : wordMass a + wordMass b < 4294967296) :
    let z := a + (b &&& 0xffffffffffffffff)
    wordKey z = wordKey a ∧ wordMass z = wordMass a + wordMass b ∧
    wordCoeff z = wordCoeff a + wordCoeff b := by
  have he : a + (b &&& 0xffffffffffffffff) =
      word (wordKey a) (wordPos a + wordPos b) (wordNeg a + wordNeg b) := by
    calc
      _ = word (wordKey a) (wordPos a) (wordNeg a) + (b &&& 0xffffffffffffffff) :=
        congrArg (· + (b &&& 0xffffffffffffffff)) (word_parts a).symm
      _ = _ := by rw [word_low]; simp only [word]; omega
  have hp : wordPos a + wordPos b < 4294967296 := by
    unfold wordMass at hm
    omega
  have hn : wordNeg a + wordNeg b < 4294967296 := by
    unfold wordMass at hm
    omega
  dsimp only
  rw [he]
  obtain ⟨hkey, hpos, hneg⟩ := word_digits _ _ _ hp hn
  refine ⟨hkey, ?_, ?_⟩
  · simp only [wordMass, hpos, hneg]
    omega
  · simp only [wordCoeff, hpos, hneg, Nat.cast_add]
    abel

private theorem mrg_nil_left (r : List ℕ) : mrg [] r = r := rfl
private theorem mrg_nil_right (r : List ℕ) : mrg r [] = r := by cases r <;> rfl
private theorem mrg_cons (a b : ℕ) (p q : List ℕ) :
    mrg (a :: p) (b :: q) =
      if wordKey a = wordKey b then (a + (b &&& 0xffffffffffffffff)) :: mrg p q
      else if a ≤ b then a :: mrg p (b :: q) else b :: mrg (a :: p) q := by
  have h : mrg (a :: p) (b :: q) =
      Bool.rec (Bool.rec (b :: mrg (a :: p) q) (a :: mrg p (b :: q)) (Nat.ble a b))
        ((a + (b &&& 0xffffffffffffffff)) :: mrg p q) (Nat.ble (a ^^^ b) 0xffffffffffffffff) := rfl
  rw [h]
  by_cases hk : wordKey a = wordKey b
  · rw [ite_eq_left hk, (xor_small a b).mpr hk]
  have hb : Nat.ble (a ^^^ b) 0xffffffffffffffff = false :=
    Bool.eq_false_iff.mpr fun ht => hk ((xor_small a b).mp ht)
  rw [ite_eq_right hk, hb]
  by_cases hab : a ≤ b
  · rw [ite_eq_left hab, Nat.ble_eq.mpr hab]
  have hble : Nat.ble a b = false := Bool.eq_false_iff.mpr fun ht => hab (Nat.ble_eq.mp ht)
  rw [ite_eq_right hab, hble]

/-- Shows that merging two packed polynomials adds their evaluations. -/
theorem mrg_correct {R : Type*} [Ring R] (P : ℕ → Prop) (F : ℕ → R)
    (p q : List ℕ) (h : mass p + mass q < 4294967296)
    (hp : GoodKeys P p) (hq : GoodKeys P q) :
    mass (mrg p q) = mass p + mass q ∧
    wordSum (mrg p q) F = wordSum p F + wordSum q F ∧ GoodKeys P (mrg p q) := by
  induction p generalizing q with
  | nil => simpa only [mrg_nil_left, mass_nil, wordSum_nil, zero_add] using
      (show mass q = mass q ∧ wordSum q F = wordSum q F ∧ GoodKeys P q from ⟨rfl, rfl, hq⟩)
  | cons a p ih =>
    induction q with
    | nil => simpa only [mrg_nil_right, mass_nil, wordSum_nil, add_zero] using
        (show mass (a :: p) = mass (a :: p) ∧
          wordSum (a :: p) F = wordSum (a :: p) F ∧ GoodKeys P (a :: p) from ⟨rfl, rfl, hp⟩)
    | cons b q jh =>
      rw [goodKeys_cons] at hp hq
      simp only [mrg_cons, mass_cons] at h ⊢
      split_ifs with hk hab
      · obtain ⟨hd, hv, hpp⟩ := ih q (by omega) hp.2 hq.2
        obtain ⟨he, hw, hc⟩ := merge_digits (by omega : wordMass a + wordMass b < _)
        simp only [mass_cons, hd, hw, wordSum_cons, hv, he, hc, Int.cast_add, add_mul, hk,
          goodKeys_cons]
        exact ⟨by omega, by abel, hq.1, hpp⟩
      · obtain ⟨hd, hv, hpp⟩ := ih (b :: q) (by simp only [mass_cons]; omega) hp.2
          ((goodKeys_cons ..).mpr hq)
        simp only [mass_cons, hd, wordSum_cons, hv, goodKeys_cons]
        exact ⟨by omega, by abel, hp.1, hpp⟩
      · obtain ⟨hd, hv, hpp⟩ := jh (by simp only [mass_cons]; omega) hq.2
        simp only [mass_cons, hd, wordSum_cons, hv, goodKeys_cons]
        exact ⟨by omega, by abel, hq.1, hpp⟩

end QED.FourLoop.GroupV.Relations.MoveTestProof
