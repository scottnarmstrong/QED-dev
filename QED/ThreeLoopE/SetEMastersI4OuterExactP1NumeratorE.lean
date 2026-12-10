/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4OuterExactRayArgumentsA
public import QED.ThreeLoopE.SetEMastersI4OuterExactRayArgumentsB
public import QED.ThreeLoopE.SetEMastersI4P1ClosedMappedRay
public import QED.ThreeLoopE.SetEMastersI4OuterExactRaySum

/-!
# Set (e), master I₄: checked expressions for the linear-ray numerator
-/

@[expose] public section

open Set Real QED.Polylog QED.Polylog.HPL

namespace QED.ThreeLoopE

/-- The finite expression for block 17 of the mapped numerator. -/
def i4ExactP1Numerator16 : I4ExactFiniteValue := i4ExactFiniteListSum [
  .mul (.rational (i4ExactUnitPolynomial [0, -8])) (.pow (.logarithm i4ExactP1RayArgument30) 3),
  .mul (.rational (i4ExactUnitPolynomial [0, -12, 12])) (.mul (.pow (.logarithm
      i4ExactP1RayArgument30) 2) (.logarithm i4ExactP1RayArgument09)),
  .mul (.rational (i4ExactUnitPolynomial [0, -12, 12])) (.trilogarithm i4ExactP1RayArgument32),
  .mul (.rational (i4ExactUnitPolynomial [0, 12, -12])) (.mul (.dilogarithm
      i4ExactP1RayArgument32) (.logarithm i4ExactP1RayArgument30)),
  .mul (.rational (i4ExactUnitPolynomial [0, -7, 5])) (.pow (.logarithm i4ExactP1RayArgument09)
      3),
  .mul (.rational (i4ExactUnitPolynomial [0, -3, 1])) (.mul (.piSquared) (.logarithm
      i4ExactP1RayArgument09)),
  .mul (.rational (i4ExactUnitPolynomial [0, 12, -12])) (.trilogarithm i4ExactP1RayArgument04),
  .mul (.rational (i4ExactUnitPolynomial [0, 12, -12])) (.mul (.dilogarithm
      i4ExactP1RayArgument04) (.logarithm i4ExactP1RayArgument30)),
]

/-- Contribution of the ordered-argument correction block 1. -/
noncomputable def i4P1RayNumerator16 (x : ℝ) : ℝ :=
  (-8 * x) * ((log (x / (x + 1))) ^ 3)
    + (12 * x ^ 2 - 12 * x) * (((log (x / (x + 1))) ^ 2) * (log (-(x - 1) / (x + 1))))
    + (12 * x ^ 2 - 12 * x) * (i4Trilog (x / (x - 1)))
    + (-12 * x ^ 2 + 12 * x) * ((i4RealDilog (x / (x - 1))) * (log (x / (x + 1))))
    + (5 * x ^ 2 - 7 * x) * ((log (-(x - 1) / (x + 1))) ^ 3)
    + (x ^ 2 - 3 * x) * ((π ^ 2) * (log (-(x - 1) / (x + 1))))
    + (-12 * x ^ 2 + 12 * x) * (i4Trilog ((x - 1) / x))
    + (-12 * x ^ 2 + 12 * x) * ((i4RealDilog ((x - 1) / x)) * (log (x / (x + 1))))

theorem i4_exact_p1_numerator_16 {y : ℝ} (hy : 0 < y) :
    i4ExactP1Numerator16.value y = i4P1RayNumerator16 (y / (1 + y)) := by
  simp only [i4ExactP1Numerator16, i4P1RayNumerator16, i4ExactFiniteListSum,
    I4ExactFiniteValue.value, i4_exact_unit_polynomial_value hy, I4ExactPolynomial.value,
    i4_exact_p1_ray_argument_04 hy, i4_exact_p1_ray_argument_09 hy, i4_exact_p1_ray_argument_30
    hy, i4_exact_p1_ray_argument_32 hy]
  norm_num [i4_exact_finite_value_constant]
  all_goals ring

/-- The finite expression for block 18 of the mapped numerator. -/
def i4ExactP1Numerator17 : I4ExactFiniteValue := i4ExactFiniteListSum [
  .mul (.rational (i4ExactUnitPolynomial [0, 21, -15])) (.mul (.pow (.logarithm
      i4ExactP1RayArgument09) 2) (.logarithm i4ExactP1RayArgument30)),
  .mul (.rational (i4ExactUnitPolynomial [0, -12, 12])) (.mul (.dilogarithm
      i4ExactP1RayArgument04) (.logarithm i4ExactP1RayArgument09)),
  .mul (.rational (i4ExactUnitPolynomial [0, -12, 12])) (.mul (.dilogarithm
      i4ExactP1RayArgument32) (.logarithm i4ExactP1RayArgument09)),
  .mul (.rational (i4ExactUnitPolynomial [0, 3, -1])) (.mul (.piSquared) (.logarithm
      i4ExactP1RayArgument30)),
  .mul (.rational (i4ExactUnitPolynomial [0, 18, -6])) (.trilogarithm i4ExactP1RayArgument28),
  .mul (.rational (i4ExactUnitPolynomial [0, -18, 6])) (.mul (.dilogarithm
      i4ExactP1RayArgument28) (.logarithm i4ExactP1RayArgument30)),
  .mul (.rational (i4ExactUnitPolynomial [0, -18, 6])) (.trilogarithm i4ExactP1RayArgument03),
  .mul (.rational (i4ExactUnitPolynomial [0, -18, 6])) (.mul (.dilogarithm
      i4ExactP1RayArgument03) (.logarithm i4ExactP1RayArgument30)),
]

/-- Contribution of the ordered-argument correction block 2. -/
noncomputable def i4P1RayNumerator17 (x : ℝ) : ℝ :=
  (-15 * x ^ 2 + 21 * x) * (((log (-(x - 1) / (x + 1))) ^ 2) * (log (x / (x + 1))))
    + (12 * x ^ 2 - 12 * x) * ((i4RealDilog ((x - 1) / x)) * (log (-(x - 1) / (x + 1))))
    + (12 * x ^ 2 - 12 * x) * ((i4RealDilog (x / (x - 1))) * (log (-(x - 1) / (x + 1))))
    + (-x ^ 2 + 3 * x) * ((π ^ 2) * (log (x / (x + 1))))
    + (-6 * x ^ 2 + 18 * x) * (i4Trilog (x ^ 2 / ((x - 1) * (x + 1))))
    + (6 * x ^ 2 - 18 * x) * ((i4RealDilog (x ^ 2 / ((x - 1) * (x + 1)))) * (log (x / (x + 1))))
    + (6 * x ^ 2 - 18 * x) * (i4Trilog ((x - 1) * (x + 1) / x ^ 2))
    + (6 * x ^ 2 - 18 * x) * ((i4RealDilog ((x - 1) * (x + 1) / x ^ 2)) * (log (x / (x + 1))))

theorem i4_exact_p1_numerator_17 {y : ℝ} (hy : 0 < y) :
    i4ExactP1Numerator17.value y = i4P1RayNumerator17 (y / (1 + y)) := by
  simp only [i4ExactP1Numerator17, i4P1RayNumerator17, i4ExactFiniteListSum,
    I4ExactFiniteValue.value, i4_exact_unit_polynomial_value hy, I4ExactPolynomial.value,
    i4_exact_p1_ray_argument_03 hy, i4_exact_p1_ray_argument_04 hy, i4_exact_p1_ray_argument_09
    hy, i4_exact_p1_ray_argument_28 hy, i4_exact_p1_ray_argument_30 hy,
    i4_exact_p1_ray_argument_32 hy]
  norm_num [i4_exact_finite_value_constant]
  all_goals ring

end QED.ThreeLoopE

end
