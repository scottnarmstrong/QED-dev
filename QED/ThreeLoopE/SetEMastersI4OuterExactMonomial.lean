/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4OuterExactTerms
public import QED.ThreeLoopE.SetEMastersI4OuterExactQuotient
import Mathlib.Algebra.BigOperators.Group.List.Lemmas

/-!
# Set (e), master I₄: collecting finite expressions by monomial

Elementary or polylogarithmic factors are represented by natural
numbers. Arithmetic on the finite expression is expanded into
monomials before clearing the rational denominators.
-/

@[expose] public section

namespace QED.ThreeLoopE

abbrev I4ExactMonomial := I4ExactRational × List ℕ

/-- Value of a sum of monomials with exact rational coefficients. -/
noncomputable def i4ExactMonomialValue (y : ℝ) (g : ℕ → ℝ)
    (u : List I4ExactMonomial) : ℝ :=
  (u.map fun q => q.1.value y * (q.2.map g).prod).sum

/-- Insert an index into a sorted list of monomial factors. -/
def i4ExactInsertFactor (i : ℕ) : List ℕ → List ℕ
  | [] => [i]
  | j :: u => if i ≤ j then i :: j :: u else j :: i4ExactInsertFactor i u

/-- Sort a list of monomial factors by structural recursion. -/
def i4ExactSortFactors : List ℕ → List ℕ
  | [] => []
  | i :: u => i4ExactInsertFactor i (i4ExactSortFactors u)

/-- Product of two sums of monomials. -/
def i4ExactMonomialMul (u v : List I4ExactMonomial) : List I4ExactMonomial :=
  u.flatMap fun p => v.map fun q =>
    (p.1.mul q.1, i4ExactSortFactors (p.2 ++ q.2))

/-- Negate a sum of monomials. -/
def i4ExactMonomialNeg (u : List I4ExactMonomial) : List I4ExactMonomial :=
  u.map fun q => (q.1.neg, q.2)

private theorem monomial_value_append (y : ℝ) (g : ℕ → ℝ) (u v : List I4ExactMonomial) :
    i4ExactMonomialValue y g (u ++ v) =
      i4ExactMonomialValue y g u + i4ExactMonomialValue y g v := by
  simp only [i4ExactMonomialValue, List.map_append, List.sum_append]

private theorem i4_exact_insert_factor_prod (g : ℕ → ℝ) (i : ℕ) (u : List ℕ) :
    ((i4ExactInsertFactor i u).map g).prod = g i * (u.map g).prod := by
  induction u with
  | nil => simp [i4ExactInsertFactor]
  | cons j u ih =>
    rw [i4ExactInsertFactor]
    split
    · rfl
    · simp only [List.map_cons, List.prod_cons, ih]
      ring

private theorem i4_exact_sort_factor_prod (g : ℕ → ℝ) (u : List ℕ) :
    ((i4ExactSortFactors u).map g).prod = (u.map g).prod := by
  induction u with
  | nil => rfl
  | cons i u ih =>
    rw [i4ExactSortFactors, i4_exact_insert_factor_prod, ih, List.map_cons, List.prod_cons]

private theorem monomial_value_prod_sort (g : ℕ → ℝ) (u v : List ℕ) :
    ((i4ExactSortFactors (u ++ v)).map g).prod = (u.map g).prod * (v.map g).prod := by
  rw [i4_exact_sort_factor_prod, List.map_append, List.prod_append]

private theorem i4_exact_monomial_value_mul (y : ℝ) (g : ℕ → ℝ) (u v : List I4ExactMonomial) :
    i4ExactMonomialValue y g (i4ExactMonomialMul u v) =
      i4ExactMonomialValue y g u * i4ExactMonomialValue y g v := by
  induction u with
  | nil => simp [i4ExactMonomialMul, i4ExactMonomialValue]
  | cons p u ih =>
    rw [i4ExactMonomialMul, List.flatMap_cons, monomial_value_append,
      show u.flatMap _ = i4ExactMonomialMul u v from rfl, ih]
    have h :
        i4ExactMonomialValue y g (v.map fun q =>
          (p.1.mul q.1, i4ExactSortFactors (p.2 ++ q.2))) =
          (p.1.value y * (p.2.map g).prod) * i4ExactMonomialValue y g v := by
      simp only [i4ExactMonomialValue, List.map_map, Function.comp_def,
        i4_exact_rational_value_mul, monomial_value_prod_sort, ← List.sum_map_mul_left]
      congr 2
      funext q
      ring
    rw [h]
    simp only [i4ExactMonomialValue, List.map_cons, List.sum_cons, add_mul]

private theorem i4_exact_monomial_value_neg (y : ℝ) (g : ℕ → ℝ) (u : List I4ExactMonomial) :
    i4ExactMonomialValue y g (i4ExactMonomialNeg u) = -i4ExactMonomialValue y g u := by
  simp only [i4ExactMonomialValue, i4ExactMonomialNeg, List.map_map, Function.comp_def,
    i4_exact_rational_value_neg, neg_mul]
  induction u with
  | nil => simp
  | cons p u ih => simp only [List.map_cons, List.sum_cons, ih, neg_add]

/-- Expand a natural power in the monomial representation. -/
def i4ExactMonomialPow (u : List I4ExactMonomial) : ℕ → List I4ExactMonomial
  | 0 => [(.constant 1, [])]
  | n + 1 => i4ExactMonomialMul (i4ExactMonomialPow u n) u

private theorem i4_exact_monomial_value_pow (y : ℝ) (g : ℕ → ℝ) (u : List I4ExactMonomial) (n : ℕ) :
    i4ExactMonomialValue y g (i4ExactMonomialPow u n) = (i4ExactMonomialValue y g u) ^ n := by
  induction n with
  | zero => simp [i4ExactMonomialPow, i4ExactMonomialValue, i4_exact_rational_value_constant]
  | succ n ih => rw [i4ExactMonomialPow, i4_exact_monomial_value_mul, ih, pow_succ]

/-- Resolve primitive transcendental factors, then expand the remaining arithmetic. -/
def i4ExactFiniteMonomials (resolve : I4ExactFiniteValue → Option (List I4ExactMonomial)) :
    I4ExactFiniteValue → Option (List I4ExactMonomial)
  | .rational r => if r.zeroTest then some [] else some [(r, [])]
  | .add A B => do
    let P ← i4ExactFiniteMonomials resolve A
    let Q ← i4ExactFiniteMonomials resolve B
    return P ++ Q
  | .sub A B => do
    let P ← i4ExactFiniteMonomials resolve A
    let Q ← i4ExactFiniteMonomials resolve B
    return P ++ i4ExactMonomialNeg Q
  | .mul A B => do
    let P ← i4ExactFiniteMonomials resolve A
    match P with
    | [] => some []
    | _ =>
      let Q ← i4ExactFiniteMonomials resolve B
      return i4ExactMonomialMul P Q
  | .pow A n => (i4ExactFiniteMonomials resolve A).map fun P => i4ExactMonomialPow P n
  | A => resolve A

theorem i4_exact_finite_monomials_sound {y : ℝ} {g : ℕ → ℝ}
    {resolve : I4ExactFiniteValue → Option (List I4ExactMonomial)}
    (hr : ∀ A P, resolve A = some P → A.value y = i4ExactMonomialValue y g P)
    {A : I4ExactFiniteValue} {P : List I4ExactMonomial}
    (h : i4ExactFiniteMonomials resolve A = some P) :
    A.value y = i4ExactMonomialValue y g P := by
  induction A generalizing P with
  | rational r =>
    simp only [i4ExactFiniteMonomials] at h
    by_cases hz : r.zeroTest = true
    · rw [ite_eq_left hz] at h
      rw [← Option.some.inj h]
      simp only [i4ExactMonomialValue, I4ExactFiniteValue.value, List.map_nil, List.sum_nil,
        i4_exact_rational_value_zero _ _ hz]
    · rw [ite_eq_right hz] at h
      rw [← Option.some.inj h]
      simp [i4ExactMonomialValue, I4ExactFiniteValue.value]
  | piSquared | zetaThree | logarithm | dilogarithm | trilogarithm =>
    exact hr _ _ h
  | add A B ihA ihB =>
    obtain ⟨U, hU, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨V, hV, h⟩ := Option.bind_eq_some_iff.mp h
    rw [← Option.some.inj h, monomial_value_append, ← ihA hU, ← ihB hV]
    rfl
  | sub A B ihA ihB =>
    obtain ⟨U, hU, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨V, hV, h⟩ := Option.bind_eq_some_iff.mp h
    rw [← Option.some.inj h, monomial_value_append, i4_exact_monomial_value_neg, ← ihA hU, ← ihB hV]
    exact sub_eq_add_neg _ _
  | mul A B ihA ihB =>
    obtain ⟨U, hU, h⟩ := Option.bind_eq_some_iff.mp h
    cases U with
    | nil =>
      have h' : some [] = some P := h
      rw [← Option.some.inj h']
      simp only [I4ExactFiniteValue.value, ihA hU, i4ExactMonomialValue, List.map_nil,
        List.sum_nil, zero_mul]
    | cons u U =>
      obtain ⟨V, hV, h⟩ := Option.bind_eq_some_iff.mp h
      rw [← Option.some.inj h, i4_exact_monomial_value_mul, ← ihA hU, ← ihB hV]
      rfl
  | pow A n ih =>
    obtain ⟨U, hU, h⟩ := Option.map_eq_some_iff.mp h
    rw [← h, i4_exact_monomial_value_pow, ← ih hU]
    rfl

end QED.ThreeLoopE

end
