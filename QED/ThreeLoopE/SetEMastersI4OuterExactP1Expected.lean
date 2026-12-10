/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4OuterExactP1NumeratorA
public import QED.ThreeLoopE.SetEMastersI4OuterExactP1NumeratorB
public import QED.ThreeLoopE.SetEMastersI4OuterExactP1NumeratorC
public import QED.ThreeLoopE.SetEMastersI4OuterExactP1NumeratorD
public import QED.ThreeLoopE.SetEMastersI4OuterExactP1NumeratorE
import QED.ThreeLoopE.SetEMastersI4P1RayShuffle

/-!
# Set (e), master I₄: cancellation of the ordered logarithm arguments
-/

@[expose] public section

open Set Real QED.Polylog QED.Polylog.HPL

namespace QED.ThreeLoopE

private theorem i4_exact_p1_correction_zero {x : ℝ} (hx : x ∈ Ioo 0 1) :
    i4P1RayNumerator16 x + i4P1RayNumerator17 x = 0 := by
  simp only [i4P1RayNumerator16, i4P1RayNumerator17, i4_p1_ray_d_07 hx, i4_p1_ray_d_08 hx,
    i4_p1_ray_d_31 hx, i4_p1_ray_d_34 hx, i4_p1_ray_l_01 hx, i4_p1_ray_l_03 hx, i4_p1_ray_t_36
    hx, i4_p1_ray_t_37 hx, i4_p1_ray_t_53 hx, i4_p1_ray_t_57 hx]
  linear_combination
    (-8 * x) * i4_p1_ray_shuffle_0_0_0 hx
    + (-12 * x ^ 2 + 12 * x) * i4_p1_ray_shuffle_0_0_1 hx
    + (-12 * x ^ 2 + 36 * x) * i4_p1_ray_shuffle_0_0_N hx
    + (-15 * x ^ 2 + 21 * x) * i4_p1_ray_shuffle_0_1_1 hx
    + (-6 * x ^ 2 + 18 * x) * i4_p1_ray_shuffle_0_1_N hx
    + (24 * x) * i4_p1_ray_shuffle_0_10 hx
    + (6 * x ^ 2 + 6 * x) * i4_p1_ray_shuffle_0_11 hx
    + (6 * x ^ 2 - 18 * x) * i4_p1_ray_shuffle_0_1N hx
    + (9 * x ^ 2 - 27 * x) * i4_p1_ray_shuffle_0_N_N hx
    + (12 * x ^ 2 - 36 * x) * i4_p1_ray_shuffle_0_N0 hx
    + (6 * x ^ 2 - 18 * x) * i4_p1_ray_shuffle_0_N1 hx
    + (-6 * x ^ 2 + 18 * x) * i4_p1_ray_shuffle_0_NN hx
    + (-12 * x ^ 2 + 60 * x) * i4_p1_ray_shuffle_00_0 hx
    + (12 * x ^ 2 - 12 * x) * i4_p1_ray_shuffle_00_1 hx
    + (24 * x ^ 2 - 72 * x) * i4_p1_ray_shuffle_00_N hx
    + (24 * x) * i4_p1_ray_shuffle_01_0 hx
    + (12 * x ^ 2 - 12 * x) * i4_p1_ray_shuffle_01_1 hx
    + (12 * x ^ 2 - 36 * x) * i4_p1_ray_shuffle_01_N hx
    + (12 * x ^ 2 - 36 * x) * i4_p1_ray_shuffle_0N_0 hx
    + (-12 * x ^ 2 + 36 * x) * i4_p1_ray_shuffle_0N_N hx
    + (-5 * x ^ 2 + 7 * x) * i4_p1_ray_shuffle_1_1_1 hx
    + (3 * x ^ 2 - 9 * x) * i4_p1_ray_shuffle_1_N_N hx
    + (12 * x ^ 2 - 12 * x) * i4_p1_ray_shuffle_10_1 hx
    + (12 * x ^ 2 - 36 * x) * i4_p1_ray_shuffle_10_N hx
    + (12 * x ^ 2 - 12 * x) * i4_p1_ray_shuffle_11_1 hx
    + (6 * x ^ 2 - 18 * x) * i4_p1_ray_shuffle_11_N hx
    + (-6 * x ^ 2 + 18 * x) * i4_p1_ray_shuffle_1N_N hx
    + (-2 * x ^ 2 + 6 * x) * i4_p1_ray_shuffle_N_N_N hx
    + (-12 * x ^ 2 + 36 * x) * i4_p1_ray_shuffle_N0_N hx
    + (-6 * x ^ 2 + 18 * x) * i4_p1_ray_shuffle_N1_N hx
    + (6 * x ^ 2 - 18 * x) * i4_p1_ray_shuffle_NN_N hx

/-- The expected scalar expression for the mapped ray in the positive coordinate. -/
def i4ExactP1Expected : I4ExactFiniteValue :=
  .mul (.rational (i4ExactRayMonomial (-1 / 6) (-2) (-1) 0 0))
    (i4ExactFiniteListSum [
      i4ExactP1Numerator00, i4ExactP1Numerator01, i4ExactP1Numerator02,
      i4ExactP1Numerator03, i4ExactP1Numerator04, i4ExactP1Numerator05,
      i4ExactP1Numerator06, i4ExactP1Numerator07, i4ExactP1Numerator08,
      i4ExactP1Numerator09, i4ExactP1Numerator10, i4ExactP1Numerator11,
      i4ExactP1Numerator12, i4ExactP1Numerator13, i4ExactP1Numerator14,
      i4ExactP1Numerator15, i4ExactP1Numerator16, i4ExactP1Numerator17,
    ])

theorem i4_exact_p1_expected_value {y : ℝ} (hy : 0 < y) :
    i4ExactP1Expected.value y = i4P1ClosedMappedRay (y / (1 + y)) := by
  have hx : y / (1 + y) ∈ Ioo (0 : ℝ) 1 :=
    ⟨by positivity, (div_lt_iff₀ (by positivity)).2 (by linarith)⟩
  simp only [i4ExactP1Expected, I4ExactFiniteValue.value, i4_exact_finite_list_sum_value,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    i4_exact_ray_monomial_value hy, i4P1ClosedMappedRay,
    i4_exact_p1_numerator_00 hy, i4_exact_p1_numerator_01 hy, i4_exact_p1_numerator_02 hy,
      i4_exact_p1_numerator_03 hy,
    i4_exact_p1_numerator_04 hy, i4_exact_p1_numerator_05 hy, i4_exact_p1_numerator_06 hy,
      i4_exact_p1_numerator_07 hy,
    i4_exact_p1_numerator_08 hy, i4_exact_p1_numerator_09 hy, i4_exact_p1_numerator_10 hy,
      i4_exact_p1_numerator_11 hy,
    i4_exact_p1_numerator_12 hy, i4_exact_p1_numerator_13 hy, i4_exact_p1_numerator_14 hy,
      i4_exact_p1_numerator_15 hy,
    i4_exact_p1_numerator_16 hy, i4_exact_p1_numerator_17 hy]
  generalize y / (1 + y) = x at hx ⊢
  have hC := i4_exact_p1_correction_zero hx
  have hJ : (⟨↑(-1 / 6 : ℚ), -2, -1, 0, 0⟩ : I4RayMonomial).value x =
      (6 * x ^ 2 * (x - 1))⁻¹ := by
    norm_num only [I4RayMonomial.value, I4RayMonomial.unit, Rat.cast_div, Rat.cast_neg,
      Rat.cast_one, Rat.cast_ofNat, zpow_neg, zpow_natCast, zpow_ofNat, zpow_zero, zpow_one]
    field_simp [hx.1.ne', sub_ne_zero.mpr hx.2.ne, sub_ne_zero.mpr hx.2.ne.symm]
    ring
  rw [hJ, div_eq_mul_inv]
  linear_combination (6 * x ^ 2 * (x - 1))⁻¹ * hC

end QED.ThreeLoopE

end
