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

/-- The finite expression for block 5 of the mapped numerator. -/
def i4ExactP1Numerator04 : I4ExactFiniteValue := i4ExactFiniteListSum [
  .mul (.rational (i4ExactUnitPolynomial [0, -36, 45, -9])) (.dilogarithm
      i4ExactP1RayArgument04),
  .mul (.rational (i4ExactUnitPolynomial [0, -36, 36])) (.mul (.dilogarithm
      i4ExactP1RayArgument04) (.logarithm i4ExactP1RayArgument09)),
  .mul (.rational (i4ExactUnitPolynomial [0, 12])) (.mul (.dilogarithm i4ExactP1RayArgument04)
      (.logarithm i4ExactP1RayArgument19)),
  .mul (.rational (i4ExactUnitPolynomial [0, 30, -30])) (.mul (.dilogarithm
      i4ExactP1RayArgument04) (.logarithm i4ExactP1RayArgument30)),
  .mul (.rational (i4ExactUnitPolynomial [9, -45, 36])) (.dilogarithm i4ExactP1RayArgument18),
  .mul (.rational (i4ExactUnitPolynomial [0, -48, 48])) (.mul (.dilogarithm
      i4ExactP1RayArgument18) (.logarithm i4ExactP1RayArgument09)),
  .mul (.rational (i4ExactUnitPolynomial [0, -18, -6])) (.mul (.dilogarithm
      i4ExactP1RayArgument18) (.logarithm i4ExactP1RayArgument19)),
  .mul (.rational (i4ExactUnitPolynomial [0, 0, -12])) (.mul (.dilogarithm
      i4ExactP1RayArgument18) (.logarithm i4ExactP1RayArgument30)),
]

theorem i4_exact_p1_numerator_04 {y : ℝ} (hy : 0 < y) :
    i4ExactP1Numerator04.value y = i4P1RayNumerator04 (y / (1 + y)) := by
  simp only [i4ExactP1Numerator04, i4P1RayNumerator04, i4ExactFiniteListSum,
    I4ExactFiniteValue.value, i4_exact_unit_polynomial_value hy, I4ExactPolynomial.value,
    i4_exact_p1_ray_argument_04 hy, i4_exact_p1_ray_argument_09 hy, i4_exact_p1_ray_argument_18
    hy, i4_exact_p1_ray_argument_19 hy, i4_exact_p1_ray_argument_30 hy]
  norm_num [i4_exact_finite_value_constant]
  all_goals ring

/-- The finite expression for block 6 of the mapped numerator. -/
def i4ExactP1Numerator05 : I4ExactFiniteValue := i4ExactFiniteListSum [
  .mul (.rational (i4ExactUnitPolynomial [0, 24, -24])) (.mul (.dilogarithm
      i4ExactP1RayArgument03) (.logarithm i4ExactP1RayArgument09)),
  .mul (.rational (i4ExactUnitPolynomial [0, 30, -30])) (.mul (.dilogarithm
      i4ExactP1RayArgument03) (.logarithm i4ExactP1RayArgument19)),
  .mul (.rational (i4ExactUnitPolynomial [0, 24, -12])) (.mul (.dilogarithm
      i4ExactP1RayArgument03) (.logarithm i4ExactP1RayArgument30)),
  .mul (.rational (i4ExactUnitPolynomial [-9, 9])) (.dilogarithm i4ExactP1RayArgument30),
  .mul (.rational (i4ExactUnitPolynomial [0, -12, 30])) (.mul (.dilogarithm
      i4ExactP1RayArgument30) (.logarithm i4ExactP1RayArgument19)),
  .mul (.rational (i4ExactUnitPolynomial [0, 54, -126])) (.mul (.dilogarithm
      i4ExactP1RayArgument30) (.logarithm i4ExactP1RayArgument30)),
  .mul (.rational (i4ExactUnitPolynomial [-9, -9, 9, 9])) (.dilogarithm i4ExactP1RayArgument05),
  .mul (.rational (i4ExactUnitPolynomial [0, 12])) (.mul (.dilogarithm i4ExactP1RayArgument05)
      (.logarithm i4ExactP1RayArgument19)),
]

theorem i4_exact_p1_numerator_05 {y : ℝ} (hy : 0 < y) :
    i4ExactP1Numerator05.value y = i4P1RayNumerator05 (y / (1 + y)) := by
  simp only [i4ExactP1Numerator05, i4P1RayNumerator05, i4ExactFiniteListSum,
    I4ExactFiniteValue.value, i4_exact_unit_polynomial_value hy, I4ExactPolynomial.value,
    i4_exact_p1_ray_argument_03 hy, i4_exact_p1_ray_argument_05 hy, i4_exact_p1_ray_argument_09
    hy, i4_exact_p1_ray_argument_19 hy, i4_exact_p1_ray_argument_30 hy]
  norm_num [i4_exact_finite_value_constant]
  all_goals ring

/-- The finite expression for block 7 of the mapped numerator. -/
def i4ExactP1Numerator06 : I4ExactFiniteValue := i4ExactFiniteListSum [
  .mul (.rational (i4ExactUnitPolynomial [0, 0, -12])) (.mul (.dilogarithm
      i4ExactP1RayArgument05) (.logarithm i4ExactP1RayArgument30)),
  .mul (.rational (i4ExactUnitPolynomial [0, -30, 30])) (.mul (.dilogarithm
      i4ExactP1RayArgument05) (.logarithm i4ExactP1RayArgument05)),
  .mul (.rational (i4ExactUnitPolynomial [9, -9])) (.dilogarithm i4ExactP1RayArgument28),
  .mul (.rational (i4ExactUnitPolynomial [0, 0, 24])) (.mul (.dilogarithm
      i4ExactP1RayArgument28) (.logarithm i4ExactP1RayArgument30)),
  .mul (.rational (i4ExactUnitPolynomial [0, 18])) (.mul (.dilogarithm i4ExactP1RayArgument17)
      (.logarithm i4ExactP1RayArgument19)),
  .mul (.rational (i4ExactUnitPolynomial [0, 0, -48])) (.mul (.dilogarithm
      i4ExactP1RayArgument17) (.logarithm i4ExactP1RayArgument30)),
  .mul (.rational (i4ExactUnitPolynomial [0, 0, 30])) (.mul (.dilogarithm
      i4ExactP1RayArgument27) (.logarithm i4ExactP1RayArgument19)),
  .mul (.rational (i4ExactUnitPolynomial [0, 0, 30])) (.mul (.dilogarithm
      i4ExactP1RayArgument27) (.logarithm i4ExactP1RayArgument30)),
]

theorem i4_exact_p1_numerator_06 {y : ℝ} (hy : 0 < y) :
    i4ExactP1Numerator06.value y = i4P1RayNumerator06 (y / (1 + y)) := by
  simp only [i4ExactP1Numerator06, i4P1RayNumerator06, i4ExactFiniteListSum,
    I4ExactFiniteValue.value, i4_exact_unit_polynomial_value hy, I4ExactPolynomial.value,
    i4_exact_p1_ray_argument_05 hy, i4_exact_p1_ray_argument_17 hy, i4_exact_p1_ray_argument_19
    hy, i4_exact_p1_ray_argument_27 hy, i4_exact_p1_ray_argument_28 hy,
    i4_exact_p1_ray_argument_30 hy]
  norm_num [i4_exact_finite_value_constant]
  all_goals ring

/-- The finite expression for block 8 of the mapped numerator. -/
def i4ExactP1Numerator07 : I4ExactFiniteValue := i4ExactFiniteListSum [
  .mul (.rational (i4ExactUnitPolynomial [0, -24, 24])) (.mul (.dilogarithm
      i4ExactP1RayArgument26) (.logarithm i4ExactP1RayArgument19)),
  .mul (.rational (i4ExactUnitPolynomial [0, 84, -84])) (.mul (.dilogarithm
      i4ExactP1RayArgument26) (.logarithm i4ExactP1RayArgument30)),
  .mul (.rational (i4ExactUnitPolynomial [0, 30])) (.mul (.dilogarithm i4ExactP1RayArgument20)
      (.logarithm i4ExactP1RayArgument19)),
  .mul (.rational (i4ExactUnitPolynomial [0, -30, -30])) (.mul (.dilogarithm
      i4ExactP1RayArgument20) (.logarithm i4ExactP1RayArgument05)),
  .mul (.rational (i4ExactUnitPolynomial [0, 0, -30])) (.mul (.dilogarithm
      i4ExactP1RayArgument29) (.logarithm i4ExactP1RayArgument30)),
  .mul (.rational (i4ExactUnitPolynomial [0, 30, 30])) (.mul (.dilogarithm
      i4ExactP1RayArgument29) (.logarithm i4ExactP1RayArgument05)),
  .mul (.rational (i4ExactUnitPolynomial [-9, -9, 9, 9])) (.dilogarithm i4ExactP1RayArgument10),
  .mul (.rational (i4ExactUnitPolynomial [0, -18])) (.mul (.dilogarithm i4ExactP1RayArgument10)
      (.logarithm i4ExactP1RayArgument19)),
]

theorem i4_exact_p1_numerator_07 {y : ℝ} (hy : 0 < y) :
    i4ExactP1Numerator07.value y = i4P1RayNumerator07 (y / (1 + y)) := by
  simp only [i4ExactP1Numerator07, i4P1RayNumerator07, i4ExactFiniteListSum,
    I4ExactFiniteValue.value, i4_exact_unit_polynomial_value hy, I4ExactPolynomial.value,
    i4_exact_p1_ray_argument_05 hy, i4_exact_p1_ray_argument_10 hy, i4_exact_p1_ray_argument_19
    hy, i4_exact_p1_ray_argument_20 hy, i4_exact_p1_ray_argument_26 hy,
    i4_exact_p1_ray_argument_29 hy, i4_exact_p1_ray_argument_30 hy]
  norm_num [i4_exact_finite_value_constant]
  all_goals ring

end QED.ThreeLoopE

end
