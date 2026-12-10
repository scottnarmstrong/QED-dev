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

/-- The finite expression for block 13 of the mapped numerator. -/
def i4ExactP1Numerator12 : I4ExactFiniteValue := i4ExactFiniteListSum [
  .mul (.rational (i4ExactUnitPolynomial [0, 6, 6])) (.trilogarithm i4ExactP1RayArgument08),
  .mul (.rational (i4ExactUnitPolynomial [0, -30])) (.trilogarithm i4ExactP1RayArgument13),
  .mul (.rational (i4ExactUnitPolynomial [0, 30, -30])) (.trilogarithm i4ExactP1RayArgument31),
  .mul (.rational (i4ExactUnitPolynomial [0, 144, -144])) (.trilogarithm
      i4ExactP1RayArgument22),
  .mul (.rational (i4ExactUnitPolynomial [0, 0, -30])) (.trilogarithm i4ExactP1RayArgument16),
  .mul (.rational (i4ExactUnitPolynomial [0, 30, 30])) (.trilogarithm i4ExactP1RayArgument01),
  .mul (.rational (i4ExactUnitPolynomial [0, -6, 6])) (.trilogarithm i4ExactP1RayArgument14),
  .mul (.rational (i4ExactUnitPolynomial [0, -108, 132])) (.trilogarithm
      i4ExactP1RayArgument19),
]

theorem i4_exact_p1_numerator_12 {y : ℝ} (hy : 0 < y) :
    i4ExactP1Numerator12.value y = i4P1RayNumerator12 (y / (1 + y)) := by
  simp only [i4ExactP1Numerator12, i4P1RayNumerator12, i4ExactFiniteListSum,
    I4ExactFiniteValue.value, i4_exact_unit_polynomial_value hy, I4ExactPolynomial.value,
    i4_exact_p1_ray_argument_01 hy, i4_exact_p1_ray_argument_08 hy, i4_exact_p1_ray_argument_13
    hy, i4_exact_p1_ray_argument_14 hy, i4_exact_p1_ray_argument_16 hy,
    i4_exact_p1_ray_argument_19 hy, i4_exact_p1_ray_argument_22 hy, i4_exact_p1_ray_argument_31
    hy]
  norm_num [i4_exact_finite_value_constant]
  all_goals ring

/-- The finite expression for block 14 of the mapped numerator. -/
def i4ExactP1Numerator13 : I4ExactFiniteValue := i4ExactFiniteListSum [
  .mul (.rational (i4ExactUnitPolynomial [0, 30])) (.trilogarithm i4ExactP1RayArgument07),
  .mul (.rational (i4ExactUnitPolynomial [0, 36, -36])) (.trilogarithm i4ExactP1RayArgument04),
  .mul (.rational (i4ExactUnitPolynomial [0, -12, -12])) (.trilogarithm i4ExactP1RayArgument18),
  .mul (.rational (i4ExactUnitPolynomial [0, -6, 18])) (.trilogarithm i4ExactP1RayArgument03),
  .mul (.rational (i4ExactUnitPolynomial [0, -132, 108])) (.trilogarithm
      i4ExactP1RayArgument30),
  .mul (.rational (i4ExactUnitPolynomial [0, 30, -30])) (.trilogarithm i4ExactP1RayArgument05),
  .mul (.rational (i4ExactUnitPolynomial [0, 0, -24])) (.trilogarithm i4ExactP1RayArgument28),
  .mul (.rational (i4ExactUnitPolynomial [0, 0, 30])) (.trilogarithm i4ExactP1RayArgument17),
]

theorem i4_exact_p1_numerator_13 {y : ℝ} (hy : 0 < y) :
    i4ExactP1Numerator13.value y = i4P1RayNumerator13 (y / (1 + y)) := by
  simp only [i4ExactP1Numerator13, i4P1RayNumerator13, i4ExactFiniteListSum,
    I4ExactFiniteValue.value, i4_exact_unit_polynomial_value hy, I4ExactPolynomial.value,
    i4_exact_p1_ray_argument_03 hy, i4_exact_p1_ray_argument_04 hy, i4_exact_p1_ray_argument_05
    hy, i4_exact_p1_ray_argument_07 hy, i4_exact_p1_ray_argument_17 hy,
    i4_exact_p1_ray_argument_18 hy, i4_exact_p1_ray_argument_28 hy, i4_exact_p1_ray_argument_30
    hy]
  norm_num [i4_exact_finite_value_constant]
  all_goals ring

/-- The finite expression for block 15 of the mapped numerator. -/
def i4ExactP1Numerator14 : I4ExactFiniteValue := i4ExactFiniteListSum [
  .mul (.rational (i4ExactUnitPolynomial [0, -54, 54])) (.trilogarithm i4ExactP1RayArgument26),
  .mul (.rational (i4ExactUnitPolynomial [0, -30, -30])) (.trilogarithm i4ExactP1RayArgument20),
  .mul (.rational (i4ExactUnitPolynomial [0, 30, 30])) (.trilogarithm i4ExactP1RayArgument29),
  .mul (.rational (i4ExactUnitPolynomial [0, 30, -30])) (.trilogarithm i4ExactP1RayArgument10),
  .mul (.rational (i4ExactUnitPolynomial [0, -24, 48])) (.trilogarithm i4ExactP1RayArgument32),
  .mul (.rational (i4ExactUnitPolynomial [0, -6, 6])) (.trilogarithm i4ExactP1RayArgument15),
  .mul (.rational (i4ExactUnitPolynomial [0, -30, -30])) (.trilogarithm i4ExactP1RayArgument24),
  .mul (.rational (i4ExactUnitPolynomial [0, 9, -9])) (.piSquared),
]

theorem i4_exact_p1_numerator_14 {y : ℝ} (hy : 0 < y) :
    i4ExactP1Numerator14.value y = i4P1RayNumerator14 (y / (1 + y)) := by
  simp only [i4ExactP1Numerator14, i4P1RayNumerator14, i4ExactFiniteListSum,
    I4ExactFiniteValue.value, i4_exact_unit_polynomial_value hy, I4ExactPolynomial.value,
    i4_exact_p1_ray_argument_10 hy, i4_exact_p1_ray_argument_15 hy, i4_exact_p1_ray_argument_20
    hy, i4_exact_p1_ray_argument_24 hy, i4_exact_p1_ray_argument_26 hy,
    i4_exact_p1_ray_argument_29 hy, i4_exact_p1_ray_argument_32 hy]
  norm_num [i4_exact_finite_value_constant]
  all_goals ring

/-- The finite expression for block 16 of the mapped numerator. -/
def i4ExactP1Numerator15 : I4ExactFiniteValue := i4ExactFiniteListSum [
  .mul (.rational (i4ExactUnitPolynomial [0, 6, -6])) (.mul (.piSquared) (.logarithm
      i4ExactP1RayArgument09)),
  .mul (.rational (i4ExactUnitPolynomial [0, -3, 2])) (.mul (.piSquared) (.logarithm
      i4ExactP1RayArgument19)),
  .mul (.rational (i4ExactUnitPolynomial [0, -4, 17])) (.mul (.piSquared) (.logarithm
      i4ExactP1RayArgument30)),
  .mul (.rational (i4ExactUnitPolynomial [0, 84, -84])) (.zetaThree),
]

theorem i4_exact_p1_numerator_15 {y : ℝ} (hy : 0 < y) :
    i4ExactP1Numerator15.value y = i4P1RayNumerator15 (y / (1 + y)) := by
  simp only [i4ExactP1Numerator15, i4P1RayNumerator15, i4ExactFiniteListSum,
    I4ExactFiniteValue.value, i4_exact_unit_polynomial_value hy, I4ExactPolynomial.value,
    i4_exact_p1_ray_argument_09 hy, i4_exact_p1_ray_argument_19 hy, i4_exact_p1_ray_argument_30
    hy]
  norm_num [i4_exact_finite_value_constant]
  all_goals ring

end QED.ThreeLoopE

end
