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

/-- The finite expression for block 9 of the mapped numerator. -/
def i4ExactP1Numerator08 : I4ExactFiniteValue := i4ExactFiniteListSum [
  .mul (.rational (i4ExactUnitPolynomial [0, 0, 18])) (.mul (.dilogarithm
      i4ExactP1RayArgument10) (.logarithm i4ExactP1RayArgument30)),
  .mul (.rational (i4ExactUnitPolynomial [0, -30, 30])) (.mul (.dilogarithm
      i4ExactP1RayArgument10) (.logarithm i4ExactP1RayArgument05)),
  .mul (.rational (i4ExactUnitPolynomial [0, 0, -9, 9])) (.dilogarithm i4ExactP1RayArgument12),
  .mul (.rational (i4ExactUnitPolynomial [0, 30, -42])) (.mul (.dilogarithm
      i4ExactP1RayArgument12) (.logarithm i4ExactP1RayArgument19)),
  .mul (.rational (i4ExactUnitPolynomial [0, 30, -42])) (.mul (.dilogarithm
      i4ExactP1RayArgument12) (.logarithm i4ExactP1RayArgument30)),
  .mul (.rational (i4ExactUnitPolynomial [-9, 9])) (.dilogarithm i4ExactP1RayArgument32),
  .mul (.rational (i4ExactUnitPolynomial [0, 12, -12])) (.mul (.dilogarithm
      i4ExactP1RayArgument32) (.logarithm i4ExactP1RayArgument09)),
  .mul (.rational (i4ExactUnitPolynomial [0, 42, -30])) (.mul (.dilogarithm
      i4ExactP1RayArgument32) (.logarithm i4ExactP1RayArgument19)),
]

theorem i4_exact_p1_numerator_08 {y : ℝ} (hy : 0 < y) :
    i4ExactP1Numerator08.value y = i4P1RayNumerator08 (y / (1 + y)) := by
  simp only [i4ExactP1Numerator08, i4P1RayNumerator08, i4ExactFiniteListSum,
    I4ExactFiniteValue.value, i4_exact_unit_polynomial_value hy, I4ExactPolynomial.value,
    i4_exact_p1_ray_argument_05 hy, i4_exact_p1_ray_argument_09 hy, i4_exact_p1_ray_argument_10
    hy, i4_exact_p1_ray_argument_12 hy, i4_exact_p1_ray_argument_19 hy,
    i4_exact_p1_ray_argument_30 hy, i4_exact_p1_ray_argument_32 hy]
  norm_num [i4_exact_finite_value_constant]
  all_goals ring

/-- The finite expression for block 10 of the mapped numerator. -/
def i4ExactP1Numerator09 : I4ExactFiniteValue := i4ExactFiniteListSum [
  .mul (.rational (i4ExactUnitPolynomial [0, 66, -78])) (.mul (.dilogarithm
      i4ExactP1RayArgument32) (.logarithm i4ExactP1RayArgument30)),
  .mul (.rational (i4ExactUnitPolynomial [0, 18, -45, -9])) (.dilogarithm
      i4ExactP1RayArgument15),
  .mul (.rational (i4ExactUnitPolynomial [0, -30, -30])) (.mul (.dilogarithm
      i4ExactP1RayArgument15) (.logarithm i4ExactP1RayArgument19)),
  .mul (.rational (i4ExactUnitPolynomial [0, 6, -72])) (.mul (.dilogarithm
      i4ExactP1RayArgument15) (.logarithm i4ExactP1RayArgument30)),
  .mul (.rational (i4ExactUnitPolynomial [0, 0, 30])) (.mul (.dilogarithm
      i4ExactP1RayArgument24) (.logarithm i4ExactP1RayArgument30)),
  .mul (.rational (i4ExactUnitPolynomial [0, -30, -30])) (.mul (.dilogarithm
      i4ExactP1RayArgument24) (.logarithm i4ExactP1RayArgument05)),
  .mul (.rational (i4ExactUnitPolynomial [0, 36, -36])) (.mul (.pow (.logarithm
      i4ExactP1RayArgument09) 2) (.logarithm i4ExactP1RayArgument19)),
  .mul (.rational (i4ExactUnitPolynomial [0, 10, -10])) (.pow (.logarithm
      i4ExactP1RayArgument09) 3),
]

theorem i4_exact_p1_numerator_09 {y : ℝ} (hy : 0 < y) :
    i4ExactP1Numerator09.value y = i4P1RayNumerator09 (y / (1 + y)) := by
  simp only [i4ExactP1Numerator09, i4P1RayNumerator09, i4ExactFiniteListSum,
    I4ExactFiniteValue.value, i4_exact_unit_polynomial_value hy, I4ExactPolynomial.value,
    i4_exact_p1_ray_argument_05 hy, i4_exact_p1_ray_argument_09 hy, i4_exact_p1_ray_argument_15
    hy, i4_exact_p1_ray_argument_19 hy, i4_exact_p1_ray_argument_24 hy,
    i4_exact_p1_ray_argument_30 hy, i4_exact_p1_ray_argument_32 hy]
  norm_num [i4_exact_finite_value_constant]
  all_goals ring

/-- The finite expression for block 11 of the mapped numerator. -/
def i4ExactP1Numerator10 : I4ExactFiniteValue := i4ExactFiniteListSum [
  .mul (.rational (i4ExactUnitPolynomial [0, 0, -9, 9])) (.mul (.logarithm
      i4ExactP1RayArgument19) (.logarithm i4ExactP1RayArgument09)),
  .mul (.rational (i4ExactUnitPolynomial [0, 12, 12])) (.mul (.pow (.logarithm
      i4ExactP1RayArgument19) 2) (.logarithm i4ExactP1RayArgument09)),
  .mul (.rational (i4ExactUnitPolynomial [0, 0, -60])) (.mul (.pow (.logarithm
      i4ExactP1RayArgument19) 2) (.logarithm i4ExactP1RayArgument05)),
  .mul (.rational (i4ExactUnitPolynomial [0, 26, 54])) (.pow (.logarithm i4ExactP1RayArgument19)
      3),
  .mul (.rational (i4ExactUnitPolynomial [0, 15, 15])) (.mul (.pow (.logarithm
      i4ExactP1RayArgument05) 2) (.logarithm i4ExactP1RayArgument19)),
  .mul (.rational (i4ExactUnitPolynomial [0, -18, 6])) (.mul (.pow (.logarithm
      i4ExactP1RayArgument30) 2) (.logarithm i4ExactP1RayArgument09)),
  .mul (.rational (i4ExactUnitPolynomial [0, -204, 75])) (.mul (.pow (.logarithm
      i4ExactP1RayArgument30) 2) (.logarithm i4ExactP1RayArgument19)),
  .mul (.rational (i4ExactUnitPolynomial [0, 60])) (.mul (.pow (.logarithm
      i4ExactP1RayArgument30) 2) (.logarithm i4ExactP1RayArgument05)),
]

theorem i4_exact_p1_numerator_10 {y : ℝ} (hy : 0 < y) :
    i4ExactP1Numerator10.value y = i4P1RayNumerator10 (y / (1 + y)) := by
  simp only [i4ExactP1Numerator10, i4P1RayNumerator10, i4ExactFiniteListSum,
    I4ExactFiniteValue.value, i4_exact_unit_polynomial_value hy, I4ExactPolynomial.value,
    i4_exact_p1_ray_argument_05 hy, i4_exact_p1_ray_argument_09 hy, i4_exact_p1_ray_argument_19
    hy, i4_exact_p1_ray_argument_30 hy]
  norm_num [i4_exact_finite_value_constant]
  all_goals ring

/-- The finite expression for block 12 of the mapped numerator. -/
def i4ExactP1Numerator11 : I4ExactFiniteValue := i4ExactFiniteListSum [
  .mul (.rational (i4ExactUnitPolynomial [0, -19, -59])) (.pow (.logarithm
      i4ExactP1RayArgument30) 3),
  .mul (.rational (i4ExactUnitPolynomial [-9, 9])) (.mul (.logarithm i4ExactP1RayArgument30)
      (.logarithm i4ExactP1RayArgument09)),
  .mul (.rational (i4ExactUnitPolynomial [0, 24, -36])) (.mul (.pow (.logarithm
      i4ExactP1RayArgument09) 2) (.logarithm i4ExactP1RayArgument30)),
  .mul (.rational (i4ExactUnitPolynomial [0, -144, 144])) (.mul (.mul (.logarithm
      i4ExactP1RayArgument19) (.logarithm i4ExactP1RayArgument30)) (.logarithm
      i4ExactP1RayArgument09)),
  .mul (.rational (i4ExactUnitPolynomial [9, -9, 9, -9])) (.mul (.logarithm
      i4ExactP1RayArgument19) (.logarithm i4ExactP1RayArgument30)),
  .mul (.rational (i4ExactUnitPolynomial [0, 18, 117])) (.mul (.pow (.logarithm
      i4ExactP1RayArgument19) 2) (.logarithm i4ExactP1RayArgument30)),
  .mul (.rational (i4ExactUnitPolynomial [0, 90, -90])) (.mul (.mul (.logarithm
      i4ExactP1RayArgument19) (.logarithm i4ExactP1RayArgument30)) (.logarithm
      i4ExactP1RayArgument05)),
  .mul (.rational (i4ExactUnitPolynomial [0, -15, -15])) (.mul (.pow (.logarithm
      i4ExactP1RayArgument05) 2) (.logarithm i4ExactP1RayArgument30)),
]

theorem i4_exact_p1_numerator_11 {y : ℝ} (hy : 0 < y) :
    i4ExactP1Numerator11.value y = i4P1RayNumerator11 (y / (1 + y)) := by
  simp only [i4ExactP1Numerator11, i4P1RayNumerator11, i4ExactFiniteListSum,
    I4ExactFiniteValue.value, i4_exact_unit_polynomial_value hy, I4ExactPolynomial.value,
    i4_exact_p1_ray_argument_05 hy, i4_exact_p1_ray_argument_09 hy, i4_exact_p1_ray_argument_19
    hy, i4_exact_p1_ray_argument_30 hy]
  norm_num [i4_exact_finite_value_constant]
  all_goals ring

end QED.ThreeLoopE

end
