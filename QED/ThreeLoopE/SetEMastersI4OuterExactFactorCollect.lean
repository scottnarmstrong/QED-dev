/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4OuterExactCollect

/-!
# Set (e), master I₄: clearing factored rational coefficients

A rational coefficient presented as a product can be cleared
one factor at a time. If a partial product needs a later
cancellation, the original combined quotient remains available.
-/

@[expose] public section

namespace QED.ThreeLoopE

/-- Rational coefficient products, with the factors left separate. -/
abbrev I4ExactFactorMonomial := List I4ExactRational × List ℕ

/-- Real evaluation of a factored coefficient. -/
noncomputable def i4ExactFactorMonomialValue (y : ℝ) (g : ℕ → ℝ)
    (u : List I4ExactFactorMonomial) : ℝ :=
  (u.map fun q => (q.1.map (I4ExactRational.value · y)).prod * (q.2.map g).prod).sum

/-- Clear factors successively as long as each intermediate value is polynomial. -/
def i4ExactClearFactorSteps : I4ExactPolynomial → List I4ExactRational →
    Option I4ExactPolynomial
  | d, [] => some d
  | d, q :: u => (q.clearDenominator d).bind fun p => i4ExactClearFactorSteps p u

private theorem i4_exact_clear_factor_steps_sound {y : ℝ} (hy : 0 < y)
    (u : List I4ExactRational) {d p : I4ExactPolynomial}
    (h : i4ExactClearFactorSteps d u = some p) :
    I4ExactPolynomial.value y d * (u.map (I4ExactRational.value · y)).prod =
      I4ExactPolynomial.value y p := by
  induction u generalizing d with
  | nil =>
    rw [← Option.some.inj h]
    simp
  | cons q u ih =>
    obtain ⟨Q, hQ, h⟩ := Option.bind_eq_some_iff.mp h
    simp only [List.map_cons, List.prod_cons, ← mul_assoc,
      i4_exact_rational_clear_denominator_sound hy hQ]
    exact ih h

/-- Multiply rational factors when a quotient requires cancellation between factors. -/
def i4ExactRationalProduct : List I4ExactRational → I4ExactRational
  | [] => .constant 1
  | [q] => q
  | q :: p :: u => q.mul (i4ExactRationalProduct (p :: u))

private theorem i4_exact_rational_product_value (y : ℝ) (u : List I4ExactRational) :
    (i4ExactRationalProduct u).value y = (u.map (I4ExactRational.value · y)).prod := by
  induction u with
  | nil => simp [i4ExactRationalProduct, i4_exact_rational_value_constant]
  | cons q u ih =>
    cases u with
    | nil => simp [i4ExactRationalProduct]
    | cons p u =>
      rw [i4ExactRationalProduct, i4_exact_rational_value_mul, ih]
      rfl

/-- Clear the coefficient against the common denominator, trying the separated factors first. -/
def i4ExactClearFactors (d : I4ExactPolynomial) (u : List I4ExactRational) :
    Option I4ExactPolynomial :=
  (i4ExactClearFactorSteps d u).orElse fun _ => (i4ExactRationalProduct u).clearDenominator d

theorem i4_exact_clear_factors_sound {y : ℝ} (hy : 0 < y) {u : List I4ExactRational}
    {d p : I4ExactPolynomial} (h : i4ExactClearFactors d u = some p) :
    I4ExactPolynomial.value y d * (u.map (I4ExactRational.value · y)).prod =
      I4ExactPolynomial.value y p := by
  unfold i4ExactClearFactors at h
  generalize he : i4ExactClearFactorSteps d u = op at h
  cases op with
  | none =>
    rw [← i4_exact_rational_product_value]
    exact i4_exact_rational_clear_denominator_sound hy h
  | some q =>
    rw [← Option.some.inj h]
    exact i4_exact_clear_factor_steps_sound hy u he

/-- Clear and collect factored coefficients by their transcendental monomial. -/
def i4ExactFactorPolynomialCollect (d : I4ExactPolynomial) :
    List I4ExactFactorMonomial → Option (List I4ExactPolynomialTerm)
  | [] => some []
  | q :: u => do
    let p ← i4ExactClearFactors d q.1
    let v ← i4ExactFactorPolynomialCollect d u
    return i4ExactInsert (p, q.2) v

private theorem i4_exact_factor_insert_value (y : ℝ) (g : ℕ → ℝ)
    (q : I4ExactPolynomialTerm) (u : List I4ExactPolynomialTerm) :
    i4ExactPolynomialSumValue y g (i4ExactInsert q u) =
      I4ExactPolynomial.value y q.1 * (q.2.map g).prod + i4ExactPolynomialSumValue y g u := by
  induction u with
  | nil => simp [i4ExactInsert, i4ExactPolynomialSumValue]
  | cons p u ih =>
    by_cases h : q.2 = p.2
    · rw [i4ExactInsert, ite_eq_left h]
      simp only [i4ExactPolynomialSumValue, List.map_cons, List.sum_cons, h,
        i4_exact_poly_value_add, add_mul, add_assoc]
    · simp only [i4ExactInsert, ite_eq_right h, i4ExactPolynomialSumValue,
        List.map_cons, List.sum_cons] at ih ⊢
      rw [ih, add_left_comm]

theorem i4_exact_factor_polynomial_collect_sound {y : ℝ} (hy : 0 < y) (g : ℕ → ℝ)
    {d : I4ExactPolynomial} {u : List I4ExactFactorMonomial}
    {v : List I4ExactPolynomialTerm} (h : i4ExactFactorPolynomialCollect d u = some v) :
    I4ExactPolynomial.value y d * i4ExactFactorMonomialValue y g u =
      i4ExactPolynomialSumValue y g v := by
  induction u generalizing v with
  | nil =>
    obtain rfl := Option.some.inj h
    simp [i4ExactFactorMonomialValue, i4ExactPolynomialSumValue]
  | cons q u ih =>
    obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨W, hW, h⟩ := Option.bind_eq_some_iff.mp h
    rw [← Option.some.inj h, i4_exact_factor_insert_value, ← ih hW,
      ← i4_exact_clear_factors_sound hy hp]
    simp only [i4ExactFactorMonomialValue, List.map_cons, List.sum_cons, mul_add, mul_assoc]

end QED.ThreeLoopE

end
