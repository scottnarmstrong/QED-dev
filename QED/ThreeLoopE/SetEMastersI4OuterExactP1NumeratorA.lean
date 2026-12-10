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

/-- The finite expression for block 1 of the mapped numerator. -/
def i4ExactP1Numerator00 : I4ExactFiniteValue := i4ExactFiniteListSum [
  .mul (.rational (i4ExactUnitPolynomial [0, 6, -6])) (.mul (.dilogarithm
      i4ExactP1RayArgument21) (.logarithm i4ExactP1RayArgument19)),
  .mul (.rational (i4ExactUnitPolynomial [0, 6, -6])) (.mul (.dilogarithm
      i4ExactP1RayArgument21) (.logarithm i4ExactP1RayArgument30)),
  .mul (.rational (i4ExactUnitPolynomial [0, -30, 6])) (.mul (.dilogarithm
      i4ExactP1RayArgument23) (.logarithm i4ExactP1RayArgument19)),
  .mul (.rational (i4ExactUnitPolynomial [0, -30, 6])) (.mul (.dilogarithm
      i4ExactP1RayArgument23) (.logarithm i4ExactP1RayArgument30)),
  .mul (.rational (i4ExactUnitPolynomial [0, 6])) (.mul (.dilogarithm i4ExactP1RayArgument00)
      (.logarithm i4ExactP1RayArgument19)),
  .mul (.rational (i4ExactUnitPolynomial [0, 0, -6])) (.mul (.dilogarithm
      i4ExactP1RayArgument00) (.logarithm i4ExactP1RayArgument30)),
  .mul (.rational (i4ExactUnitPolynomial [0, 24, -24])) (.mul (.dilogarithm
      i4ExactP1RayArgument08) (.logarithm i4ExactP1RayArgument09)),
  .mul (.rational (i4ExactUnitPolynomial [0, 36, -24])) (.mul (.dilogarithm
      i4ExactP1RayArgument08) (.logarithm i4ExactP1RayArgument19)),
]

theorem i4_exact_p1_numerator_00 {y : ℝ} (hy : 0 < y) :
    i4ExactP1Numerator00.value y = i4P1RayNumerator00 (y / (1 + y)) := by
  simp only [i4ExactP1Numerator00, i4P1RayNumerator00, i4ExactFiniteListSum,
    I4ExactFiniteValue.value, i4_exact_unit_polynomial_value hy, I4ExactPolynomial.value,
    i4_exact_p1_ray_argument_00 hy, i4_exact_p1_ray_argument_08 hy, i4_exact_p1_ray_argument_09
    hy, i4_exact_p1_ray_argument_19 hy, i4_exact_p1_ray_argument_21 hy,
    i4_exact_p1_ray_argument_23 hy, i4_exact_p1_ray_argument_30 hy]
  norm_num [i4_exact_finite_value_constant]
  all_goals ring

/-- The finite expression for block 2 of the mapped numerator. -/
def i4ExactP1Numerator01 : I4ExactFiniteValue := i4ExactFiniteListSum [
  .mul (.rational (i4ExactUnitPolynomial [0, 30, -30])) (.mul (.dilogarithm
      i4ExactP1RayArgument08) (.logarithm i4ExactP1RayArgument30)),
  .mul (.rational (i4ExactUnitPolynomial [0, 48])) (.mul (.dilogarithm i4ExactP1RayArgument13)
      (.logarithm i4ExactP1RayArgument19)),
  .mul (.rational (i4ExactUnitPolynomial [0, 0, -18])) (.mul (.dilogarithm
      i4ExactP1RayArgument13) (.logarithm i4ExactP1RayArgument30)),
  .mul (.rational (i4ExactUnitPolynomial [0, 0, 9, -9])) (.dilogarithm i4ExactP1RayArgument11),
  .mul (.rational (i4ExactUnitPolynomial [0, 60, -72])) (.mul (.dilogarithm
      i4ExactP1RayArgument22) (.logarithm i4ExactP1RayArgument19)),
  .mul (.rational (i4ExactUnitPolynomial [0, -60, 48])) (.mul (.dilogarithm
      i4ExactP1RayArgument22) (.logarithm i4ExactP1RayArgument30)),
  .mul (.rational (i4ExactUnitPolynomial [0, -18, 30])) (.mul (.dilogarithm
      i4ExactP1RayArgument16) (.logarithm i4ExactP1RayArgument19)),
  .mul (.rational (i4ExactUnitPolynomial [0, 0, 78])) (.mul (.dilogarithm
      i4ExactP1RayArgument16) (.logarithm i4ExactP1RayArgument30)),
]

theorem i4_exact_p1_numerator_01 {y : ℝ} (hy : 0 < y) :
    i4ExactP1Numerator01.value y = i4P1RayNumerator01 (y / (1 + y)) := by
  simp only [i4ExactP1Numerator01, i4P1RayNumerator01, i4ExactFiniteListSum,
    I4ExactFiniteValue.value, i4_exact_unit_polynomial_value hy, I4ExactPolynomial.value,
    i4_exact_p1_ray_argument_08 hy, i4_exact_p1_ray_argument_11 hy, i4_exact_p1_ray_argument_13
    hy, i4_exact_p1_ray_argument_16 hy, i4_exact_p1_ray_argument_19 hy,
    i4_exact_p1_ray_argument_22 hy, i4_exact_p1_ray_argument_30 hy]
  norm_num [i4_exact_finite_value_constant]
  all_goals ring

/-- The finite expression for block 3 of the mapped numerator. -/
def i4ExactP1Numerator02 : I4ExactFiniteValue := i4ExactFiniteListSum [
  .mul (.rational (i4ExactUnitPolynomial [0, -30])) (.mul (.dilogarithm i4ExactP1RayArgument01)
      (.logarithm i4ExactP1RayArgument19)),
  .mul (.rational (i4ExactUnitPolynomial [0, 30, 30])) (.mul (.dilogarithm
      i4ExactP1RayArgument01) (.logarithm i4ExactP1RayArgument05)),
  .mul (.rational (i4ExactUnitPolynomial [0, -30])) (.mul (.dilogarithm i4ExactP1RayArgument06)
      (.logarithm i4ExactP1RayArgument19)),
  .mul (.rational (i4ExactUnitPolynomial [0, -30])) (.mul (.dilogarithm i4ExactP1RayArgument06)
      (.logarithm i4ExactP1RayArgument30)),
  .mul (.rational (i4ExactUnitPolynomial [9, 45, -18])) (.dilogarithm i4ExactP1RayArgument14),
  .mul (.rational (i4ExactUnitPolynomial [0, 72, -6])) (.mul (.dilogarithm
      i4ExactP1RayArgument14) (.logarithm i4ExactP1RayArgument19)),
  .mul (.rational (i4ExactUnitPolynomial [0, 30, 30])) (.mul (.dilogarithm
      i4ExactP1RayArgument14) (.logarithm i4ExactP1RayArgument30)),
  .mul (.rational (i4ExactUnitPolynomial [0, 30, -30])) (.mul (.dilogarithm
      i4ExactP1RayArgument25) (.logarithm i4ExactP1RayArgument19)),
]

theorem i4_exact_p1_numerator_02 {y : ℝ} (hy : 0 < y) :
    i4ExactP1Numerator02.value y = i4P1RayNumerator02 (y / (1 + y)) := by
  simp only [i4ExactP1Numerator02, i4P1RayNumerator02, i4ExactFiniteListSum,
    I4ExactFiniteValue.value, i4_exact_unit_polynomial_value hy, I4ExactPolynomial.value,
    i4_exact_p1_ray_argument_01 hy, i4_exact_p1_ray_argument_05 hy, i4_exact_p1_ray_argument_06
    hy, i4_exact_p1_ray_argument_14 hy, i4_exact_p1_ray_argument_19 hy,
    i4_exact_p1_ray_argument_25 hy, i4_exact_p1_ray_argument_30 hy]
  norm_num [i4_exact_finite_value_constant]
  all_goals ring

/-- The finite expression for block 4 of the mapped numerator. -/
def i4ExactP1Numerator03 : I4ExactFiniteValue := i4ExactFiniteListSum [
  .mul (.rational (i4ExactUnitPolynomial [0, 30, -30])) (.mul (.dilogarithm
      i4ExactP1RayArgument25) (.logarithm i4ExactP1RayArgument30)),
  .mul (.rational (i4ExactUnitPolynomial [0, 0, -9, 9])) (.dilogarithm i4ExactP1RayArgument19),
  .mul (.rational (i4ExactUnitPolynomial [0, 126, -54])) (.mul (.dilogarithm
      i4ExactP1RayArgument19) (.logarithm i4ExactP1RayArgument19)),
  .mul (.rational (i4ExactUnitPolynomial [0, -30, 12])) (.mul (.dilogarithm
      i4ExactP1RayArgument19) (.logarithm i4ExactP1RayArgument30)),
  .mul (.rational (i4ExactUnitPolynomial [0, -78])) (.mul (.dilogarithm i4ExactP1RayArgument07)
      (.logarithm i4ExactP1RayArgument19)),
  .mul (.rational (i4ExactUnitPolynomial [0, -30, 18])) (.mul (.dilogarithm
      i4ExactP1RayArgument07) (.logarithm i4ExactP1RayArgument30)),
  .mul (.rational (i4ExactUnitPolynomial [0, -6, 30])) (.mul (.dilogarithm
      i4ExactP1RayArgument02) (.logarithm i4ExactP1RayArgument19)),
  .mul (.rational (i4ExactUnitPolynomial [0, -6, 30])) (.mul (.dilogarithm
      i4ExactP1RayArgument02) (.logarithm i4ExactP1RayArgument30)),
]

theorem i4_exact_p1_numerator_03 {y : ℝ} (hy : 0 < y) :
    i4ExactP1Numerator03.value y = i4P1RayNumerator03 (y / (1 + y)) := by
  simp only [i4ExactP1Numerator03, i4P1RayNumerator03, i4ExactFiniteListSum,
    I4ExactFiniteValue.value, i4_exact_unit_polynomial_value hy, I4ExactPolynomial.value,
    i4_exact_p1_ray_argument_02 hy, i4_exact_p1_ray_argument_07 hy, i4_exact_p1_ray_argument_19
    hy, i4_exact_p1_ray_argument_25 hy, i4_exact_p1_ray_argument_30 hy]
  norm_num [i4_exact_finite_value_constant]
  all_goals ring

end QED.ThreeLoopE

end
