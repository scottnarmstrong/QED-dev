/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4OuterExactFactor
public import QED.ThreeLoopE.SetEMastersI4OuterRayFactor

/-!
# Set (e), master I₄: rational representatives of mapped-ray terms

Homogenization represents a polynomial of the unit coordinate in
the positive coordinate. The polylogarithm arguments use integer
powers of the four factors of the mapped ray.
-/

@[expose] public section

namespace QED.ThreeLoopE

private theorem i4_exact_ray_nat_pow_value (r : I4ExactRational) (y : ℝ) (n : ℕ) :
    (i4ExactNatPow r n).value y = r.value y ^ n := by
  induction n with
  | zero => simp [i4ExactNatPow, i4_exact_rational_value_constant]
  | succ n ih => rw [i4ExactNatPow, i4_exact_rational_value_mul, ih, pow_succ]

private theorem i4_exact_ray_int_pow_value (r : I4ExactRational) (y : ℝ) (n : ℤ) :
    (i4ExactIntPow r n).value y = r.value y ^ n := by
  cases n
  · exact i4_exact_ray_nat_pow_value r y _
  · rw [i4ExactIntPow, i4_exact_rational_value_inv, i4_exact_ray_nat_pow_value, zpow_negSucc]

/-- The factor 1+y raised to a natural power in the positive coordinate. -/
def i4ExactUnitDenominator : ℕ → I4ExactPolynomial
  | 0 => [1]
  | n + 1 => I4ExactPolynomial.mul (i4ExactUnitDenominator n) [1, 1]

private theorem i4_exact_unit_denominator_value (y : ℝ) (n : ℕ) :
    I4ExactPolynomial.value y (i4ExactUnitDenominator n) = (1 + y) ^ n := by
  induction n with
  | zero => simp [i4ExactUnitDenominator, I4ExactPolynomial.value]
  | succ n ih =>
    rw [i4ExactUnitDenominator, i4_exact_poly_value_mul, ih, pow_succ]
    simp [I4ExactPolynomial.value]

/-- Numerator of a polynomial in the unit coordinate with the denominator cleared. -/
def i4ExactUnitNumerator : I4ExactPolynomial → I4ExactPolynomial
  | [] => []
  | c :: p => I4ExactPolynomial.add (I4ExactPolynomial.scale c
      (i4ExactUnitDenominator (p.length + 1))) (0 :: i4ExactUnitNumerator p)

private theorem i4_exact_unit_numerator_value {y : ℝ} (hy : 0 < y) (p : I4ExactPolynomial) :
    I4ExactPolynomial.value y (i4ExactUnitNumerator p) =
      (1 + y) ^ p.length * I4ExactPolynomial.value (y / (1 + y)) p := by
  have hn : 1 + y ≠ 0 := by positivity
  induction p with
  | nil => simp [i4ExactUnitNumerator, I4ExactPolynomial.value]
  | cons c p ih =>
    simp only [i4ExactUnitNumerator, i4_exact_poly_value_add, i4_exact_poly_value_scale,
      i4_exact_unit_denominator_value, I4ExactPolynomial.value, List.length_cons,
      Rat.cast_zero, zero_add, ih, pow_succ]
    field_simp [hn]

/-- Rational representation of a polynomial in the unit coordinate. -/
def i4ExactUnitPolynomial (p : I4ExactPolynomial) : I4ExactRational :=
  ⟨i4ExactUnitNumerator p, i4ExactUnitDenominator p.length⟩

theorem i4_exact_unit_polynomial_value {y : ℝ} (hy : 0 < y) (p : I4ExactPolynomial) :
    (i4ExactUnitPolynomial p).value y = I4ExactPolynomial.value (y / (1 + y)) p := by
  simp only [i4ExactUnitPolynomial, I4ExactRational.value, i4_exact_unit_numerator_value hy,
    i4_exact_unit_denominator_value]
  exact mul_div_cancel_left₀ _ (by positivity)

/-- The four factors of a mapped ray monomial, given by rational representatives. -/
def i4ExactRayMonomial (q : ℚ) (a b c d : ℤ) : I4ExactRational :=
  ((i4ExactIntPow I4ExactRational.unitCoordinate a).mul
    (((I4ExactRational.constant q).mul
      (i4ExactIntPow ⟨[1], [1, 1]⟩ b)).mul
      (i4ExactIntPow ⟨[1, 2], [1, 1]⟩ c))).mul
    (i4ExactIntPow ⟨[1, 3, 3], [1, 2, 1]⟩ d)

theorem i4_exact_ray_monomial_value {y : ℝ} (hy : 0 < y) (q : ℚ) (a b c d : ℤ) :
    (i4ExactRayMonomial q a b c d).value y =
      (⟨q, a, b, c, d⟩ : I4RayMonomial).value (y / (1 + y)) := by
  have hn : 1 + y ≠ 0 := by positivity
  have h₁ : (⟨[1], [1, 1]⟩ : I4ExactRational).value y = 1 - y / (1 + y) := by
    simp [I4ExactRational.value, I4ExactPolynomial.value]
    field_simp [hn]
    ring
  have h₂ : (⟨[1, 2], [1, 1]⟩ : I4ExactRational).value y = 1 + y / (1 + y) := by
    simp [I4ExactRational.value, I4ExactPolynomial.value]
    field_simp [hn]
    ring
  have h₃ : (⟨[1, 3, 3], [1, 2, 1]⟩ : I4ExactRational).value y =
      1 + y / (1 + y) + (y / (1 + y)) ^ 2 := by
    have H : 1 + y * (2 + y) = (1 + y) ^ 2 := by ring
    simp [I4ExactRational.value, I4ExactPolynomial.value, H]
    field_simp [hn]
    ring
  simp only [i4ExactRayMonomial, i4_exact_rational_value_mul, i4_exact_ray_int_pow_value,
    i4_exact_rational_value_constant, i4_exact_rational_value_unit_coordinate, h₁, h₂, h₃,
    I4RayMonomial.value, I4RayMonomial.unit]
  ring

end QED.ThreeLoopE

end
