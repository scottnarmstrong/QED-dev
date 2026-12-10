/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4OuterExactFactorCollect

/-!
# Set (e), master I₄: factored monomial expansion of finite expressions

Products concatenate the coefficient factors and scalar letters.
Sorting the scalar letters and clearing coefficient denominators
are postponed until the entire monomial is available.
-/

@[expose] public section

namespace QED.ThreeLoopE

/-- Distribute multiplication with coefficient factors left separate. -/
def i4ExactFactorMonomialMul (u v : List I4ExactFactorMonomial) :
    List I4ExactFactorMonomial :=
  u.flatMap fun p => v.map fun q => (p.1 ++ q.1, p.2 ++ q.2)

/-- Negate a sum by prepending the coefficient factor minus one. -/
def i4ExactFactorMonomialNeg (u : List I4ExactFactorMonomial) :
    List I4ExactFactorMonomial :=
  u.map fun q => (.constant (-1) :: q.1, q.2)

/-- Expand a power without multiplying coefficient factors. -/
def i4ExactFactorMonomialPow (u : List I4ExactFactorMonomial) :
    ℕ → List I4ExactFactorMonomial
  | 0 => [([], [])]
  | n + 1 => i4ExactFactorMonomialMul (i4ExactFactorMonomialPow u n) u

private theorem i4_exact_factor_value_append (y : ℝ) (g : ℕ → ℝ)
    (u v : List I4ExactFactorMonomial) :
    i4ExactFactorMonomialValue y g (u ++ v) =
      i4ExactFactorMonomialValue y g u + i4ExactFactorMonomialValue y g v := by
  simp only [i4ExactFactorMonomialValue, List.map_append, List.sum_append]

private theorem i4_exact_factor_value_mul (y : ℝ) (g : ℕ → ℝ)
    (u v : List I4ExactFactorMonomial) :
    i4ExactFactorMonomialValue y g (i4ExactFactorMonomialMul u v) =
      i4ExactFactorMonomialValue y g u * i4ExactFactorMonomialValue y g v := by
  induction u with
  | nil => simp [i4ExactFactorMonomialMul, i4ExactFactorMonomialValue]
  | cons p u ih =>
    rw [i4ExactFactorMonomialMul, List.flatMap_cons, i4_exact_factor_value_append,
      show u.flatMap _ = i4ExactFactorMonomialMul u v from rfl, ih]
    have h :
        i4ExactFactorMonomialValue y g (v.map fun q => (p.1 ++ q.1, p.2 ++ q.2)) =
          ((p.1.map (I4ExactRational.value · y)).prod * (p.2.map g).prod) *
            i4ExactFactorMonomialValue y g v := by
      simp only [i4ExactFactorMonomialValue, List.map_map, Function.comp_def,
        List.map_append, List.prod_append, ← List.sum_map_mul_left]
      congr 2
      funext q
      ring
    rw [h]
    simp only [i4ExactFactorMonomialValue, List.map_cons, List.sum_cons, add_mul]

private theorem i4_exact_factor_value_neg (y : ℝ) (g : ℕ → ℝ)
    (u : List I4ExactFactorMonomial) :
    i4ExactFactorMonomialValue y g (i4ExactFactorMonomialNeg u) =
      -i4ExactFactorMonomialValue y g u := by
  simp only [i4ExactFactorMonomialValue, i4ExactFactorMonomialNeg, List.map_map,
    Function.comp_def, List.map_cons, List.prod_cons, i4_exact_rational_value_constant,
    Rat.cast_neg, Rat.cast_one, neg_mul, one_mul]
  induction u with
  | nil => simp
  | cons q u ih => simp only [List.map_cons, List.sum_cons, ih, neg_add]

private theorem i4_exact_factor_value_pow (y : ℝ) (g : ℕ → ℝ)
    (u : List I4ExactFactorMonomial) (n : ℕ) :
    i4ExactFactorMonomialValue y g (i4ExactFactorMonomialPow u n) =
      i4ExactFactorMonomialValue y g u ^ n := by
  induction n with
  | zero => simp [i4ExactFactorMonomialPow, i4ExactFactorMonomialValue]
  | succ n ih => rw [i4ExactFactorMonomialPow, i4_exact_factor_value_mul, ih, pow_succ]

/-- Expand a finite expression without multiplying rational coefficient factors. -/
def i4ExactFiniteFactorMonomials
    (resolve : I4ExactFiniteValue → Option (List I4ExactMonomial)) :
    I4ExactFiniteValue → Option (List I4ExactFactorMonomial)
  | .rational r => if r.zeroTest then some [] else some [([r], [])]
  | .add A B => do
    let P ← i4ExactFiniteFactorMonomials resolve A
    let Q ← i4ExactFiniteFactorMonomials resolve B
    return P ++ Q
  | .sub A B => do
    let P ← i4ExactFiniteFactorMonomials resolve A
    let Q ← i4ExactFiniteFactorMonomials resolve B
    return P ++ i4ExactFactorMonomialNeg Q
  | .mul A B => do
    let P ← i4ExactFiniteFactorMonomials resolve A
    match P with
    | [] => some []
    | _ =>
      let Q ← i4ExactFiniteFactorMonomials resolve B
      return i4ExactFactorMonomialMul P Q
  | .pow A n => (i4ExactFiniteFactorMonomials resolve A).map fun P => i4ExactFactorMonomialPow P n
  | A => (resolve A).map (List.map fun q => ([q.1], q.2))

private theorem i4_exact_factor_leaf_value (y : ℝ) (g : ℕ → ℝ) (u : List I4ExactMonomial) :
    i4ExactFactorMonomialValue y g (u.map fun q => ([q.1], q.2)) =
      i4ExactMonomialValue y g u := by
  simp only [i4ExactFactorMonomialValue, i4ExactMonomialValue, List.map_map, Function.comp_def,
    List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]

theorem i4_exact_finite_factor_monomials_sound {y : ℝ} {g : ℕ → ℝ}
    {resolve : I4ExactFiniteValue → Option (List I4ExactMonomial)}
    (hr : ∀ A P, resolve A = some P → A.value y = i4ExactMonomialValue y g P)
    {A : I4ExactFiniteValue} {P : List I4ExactFactorMonomial}
    (h : i4ExactFiniteFactorMonomials resolve A = some P) :
    A.value y = i4ExactFactorMonomialValue y g P := by
  induction A generalizing P with
  | rational r =>
    simp only [i4ExactFiniteFactorMonomials] at h
    by_cases hz : r.zeroTest = true
    · rw [ite_eq_left hz] at h
      rw [← Option.some.inj h]
      simp only [i4ExactFactorMonomialValue, I4ExactFiniteValue.value, List.map_nil, List.sum_nil,
        i4_exact_rational_value_zero _ _ hz]
    · rw [ite_eq_right hz] at h
      rw [← Option.some.inj h]
      simp [i4ExactFactorMonomialValue, I4ExactFiniteValue.value]
  | piSquared | zetaThree | logarithm | dilogarithm | trilogarithm =>
    obtain ⟨U, hU, hP⟩ := Option.map_eq_some_iff.mp h
    rw [← hP, i4_exact_factor_leaf_value]
    exact hr _ _ hU
  | add A B ihA ihB =>
    obtain ⟨U, hU, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨V, hV, h⟩ := Option.bind_eq_some_iff.mp h
    rw [← Option.some.inj h, i4_exact_factor_value_append, ← ihA hU, ← ihB hV]
    rfl
  | sub A B ihA ihB =>
    obtain ⟨U, hU, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨V, hV, h⟩ := Option.bind_eq_some_iff.mp h
    rw [← Option.some.inj h, i4_exact_factor_value_append, i4_exact_factor_value_neg,
      ← ihA hU, ← ihB hV]
    exact sub_eq_add_neg _ _
  | mul A B ihA ihB =>
    obtain ⟨U, hU, h⟩ := Option.bind_eq_some_iff.mp h
    cases U with
    | nil =>
      have h' : some [] = some P := h
      rw [← Option.some.inj h']
      simp only [I4ExactFiniteValue.value, ihA hU, i4ExactFactorMonomialValue, List.map_nil,
        List.sum_nil, zero_mul]
    | cons u U =>
      obtain ⟨V, hV, h⟩ := Option.bind_eq_some_iff.mp h
      rw [← Option.some.inj h, i4_exact_factor_value_mul, ← ihA hU, ← ihB hV]
      rfl
  | pow A n ih =>
    obtain ⟨U, hU, h⟩ := Option.map_eq_some_iff.mp h
    rw [← h, i4_exact_factor_value_pow, ← ih hU]
    rfl

private theorem i4_exact_factor_insert_prod (g : ℕ → ℝ) (i : ℕ) (u : List ℕ) :
    ((i4ExactInsertFactor i u).map g).prod = g i * (u.map g).prod := by
  induction u with
  | nil => simp [i4ExactInsertFactor]
  | cons j u ih =>
    rw [i4ExactInsertFactor]
    split
    · rfl
    · simp only [List.map_cons, List.prod_cons, ih]
      ring

private theorem i4_exact_factor_sort_prod (g : ℕ → ℝ) (u : List ℕ) :
    ((i4ExactSortFactors u).map g).prod = (u.map g).prod := by
  induction u with
  | nil => rfl
  | cons i u ih =>
    rw [i4ExactSortFactors, i4_exact_factor_insert_prod, ih, List.map_cons, List.prod_cons]

/-- Sort each monomial's scalar factors for grouping and comparison. -/
def i4ExactSortFactorMonomials (u : List I4ExactFactorMonomial) : List I4ExactFactorMonomial :=
  u.map fun q => (q.1, i4ExactSortFactors q.2)

theorem i4_exact_sorted_factor_monomials_value (y : ℝ) (g : ℕ → ℝ)
    (u : List I4ExactFactorMonomial) :
    i4ExactFactorMonomialValue y g (i4ExactSortFactorMonomials u) =
      i4ExactFactorMonomialValue y g u := by
  simp only [i4ExactSortFactorMonomials, i4ExactFactorMonomialValue, List.map_map,
    Function.comp_def, i4_exact_factor_sort_prod]

end QED.ThreeLoopE

end
