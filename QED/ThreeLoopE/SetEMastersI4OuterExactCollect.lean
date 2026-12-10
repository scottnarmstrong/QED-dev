/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4OuterExactMonomial

/-!
# Set (e), master I₄: polynomial coefficient collection

After multiplying by a common denominator each rational coefficient
is a polynomial. Coefficients of identical monomials can then be
added and checked for exact cancellation.
-/

@[expose] public section

namespace QED.ThreeLoopE

abbrev I4ExactPolynomialTerm := I4ExactPolynomial × List ℕ

/-- Value of a sum of monomials with polynomial coefficients. -/
noncomputable def i4ExactPolynomialSumValue (y : ℝ) (g : ℕ → ℝ)
    (u : List I4ExactPolynomialTerm) : ℝ :=
  (u.map fun q => I4ExactPolynomial.value y q.1 * (q.2.map g).prod).sum

/-- Insert one monomial, adding to an existing coefficient when the factors match. -/
def i4ExactInsert (a : I4ExactPolynomialTerm) : List I4ExactPolynomialTerm →
    List I4ExactPolynomialTerm
  | [] => [a]
  | b :: w =>
    if a.2 = b.2 then (I4ExactPolynomial.add a.1 b.1, a.2) :: w
    else b :: i4ExactInsert a w

private theorem i4_exact_insert_sound (y : ℝ) (g : ℕ → ℝ) (a : I4ExactPolynomialTerm)
    (w : List I4ExactPolynomialTerm) :
    i4ExactPolynomialSumValue y g (i4ExactInsert a w) =
      I4ExactPolynomial.value y a.1 * (a.2.map g).prod + i4ExactPolynomialSumValue y g w := by
  induction w with
  | nil => simp [i4ExactInsert, i4ExactPolynomialSumValue]
  | cons b w ih =>
    by_cases h : a.2 = b.2
    · rw [i4ExactInsert, ite_eq_left h]
      simp only [i4ExactPolynomialSumValue,
        List.map_cons, List.sum_cons, i4_exact_poly_value_add, h]
      ring
    · simp only [i4ExactInsert, ite_eq_right h, i4ExactPolynomialSumValue,
        List.map_cons, List.sum_cons] at ih ⊢
      rw [ih]
      ring

/-- Clear denominators and collect monomials with the same factors. -/
def i4ExactPolynomialCollect (d : I4ExactPolynomial) :
    List I4ExactMonomial → Option (List I4ExactPolynomialTerm)
  | [] => some []
  | a :: w => do
    let A ← a.1.clearDenominator d
    let W ← i4ExactPolynomialCollect d w
    return i4ExactInsert (A, a.2) W

theorem i4_exact_polynomial_collect_sound {y : ℝ} (hy : 0 < y)
    (g : ℕ → ℝ) {d : I4ExactPolynomial} {u : List I4ExactMonomial}
    {v : List I4ExactPolynomialTerm} (h : i4ExactPolynomialCollect d u = some v) :
    I4ExactPolynomial.value y d * i4ExactMonomialValue y g u =
      i4ExactPolynomialSumValue y g v := by
  induction u generalizing v with
  | nil =>
    rw [← Option.some.inj h]
    simp [i4ExactMonomialValue, i4ExactPolynomialSumValue]
  | cons a w ih =>
    obtain ⟨A, hA, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨W, hW, h⟩ := Option.bind_eq_some_iff.mp h
    rw [← Option.some.inj h, i4_exact_insert_sound, ← ih hW,
      ← i4_exact_rational_clear_denominator_sound hy hA]
    simp only [i4ExactMonomialValue, List.map_cons, List.sum_cons, mul_add, mul_assoc]

/-- Test that each polynomial coefficient of a collected sum is zero. -/
def i4ExactPolynomialSumZero (u : List I4ExactPolynomialTerm) : Bool :=
  u.all fun q => (I4ExactPolynomial.trim q.1).isEmpty

theorem i4_exact_polynomial_sum_zero_sound (y : ℝ) (g : ℕ → ℝ)
    {u : List I4ExactPolynomialTerm} (h : i4ExactPolynomialSumZero u = true) :
    i4ExactPolynomialSumValue y g u = 0 := by
  induction u with
  | nil => rfl
  | cons q u ih =>
    have H : (I4ExactPolynomial.trim q.1).isEmpty = true ∧ i4ExactPolynomialSumZero u = true := by
      simpa only [i4ExactPolynomialSumZero, List.all_cons, Bool.and_eq_true] using h
    have Hq : I4ExactPolynomial.value y q.1 = 0 := by
      rw [← i4_exact_poly_value_trim, List.isEmpty_iff.mp H.1, I4ExactPolynomial.value]
    simp only [i4ExactPolynomialSumValue, List.map_cons, List.sum_cons, Hq, zero_mul, zero_add]
    exact ih H.2

/-- Test whether the difference of two checked finite expressions vanishes. -/
def i4ExactFiniteEqual
    (resolve : I4ExactFiniteValue → Option (List I4ExactMonomial)) (d : I4ExactPolynomial)
    (F G : I4ExactFiniteValue) : Bool :=
  (((i4ExactFiniteMonomials resolve (.sub F G)).bind (i4ExactPolynomialCollect d)).map
    i4ExactPolynomialSumZero).getD false

theorem i4_exact_finite_equal_sound {y : ℝ} (hy : 0 < y) {g : ℕ → ℝ}
    {resolve : I4ExactFiniteValue → Option (List I4ExactMonomial)}
    (hr : ∀ A P, resolve A = some P → A.value y = i4ExactMonomialValue y g P)
    {d : I4ExactPolynomial} (hd : I4ExactPolynomial.value y d ≠ 0) {F G : I4ExactFiniteValue}
    (h : i4ExactFiniteEqual resolve d F G = true) : F.value y = G.value y := by
  unfold i4ExactFiniteEqual at h
  have ho := (Option.getD_eq_iff.mp h).resolve_right (by simp)
  obtain ⟨W, hW, hZ⟩ := Option.map_eq_some_iff.mp ho
  obtain ⟨U, hU, hC⟩ := Option.bind_eq_some_iff.mp hW
  have H := i4_exact_polynomial_collect_sound hy g hC
  rw [← i4_exact_finite_monomials_sound hr hU, i4_exact_polynomial_sum_zero_sound y g hZ] at H
  exact sub_eq_zero.mp ((mul_eq_zero.mp H).resolve_left hd)

end QED.ThreeLoopE

end
