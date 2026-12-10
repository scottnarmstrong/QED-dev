/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4OuterExactRayArgument

/-!
# Set (e), master I₄: rational representatives of the linear-ray arguments
-/

@[expose] public section

open Set Real QED.Polylog QED.Polylog.HPL

namespace QED.ThreeLoopE

/-- Rational representative of the mapped argument x * (x + 1) / (x ^ 2 + x + 1). -/
def i4ExactP1RayArgument24 : I4ExactRational := i4ExactRayMonomial 1 1 0 1 (-1)

theorem i4_exact_p1_ray_argument_24 {y : ℝ} (hy : 0 < y) :
    i4ExactP1RayArgument24.value y = let x := y / (1 + y); x * (x + 1) / (x ^ 2 + x + 1) := by
  rw [i4ExactP1RayArgument24, i4_exact_ray_monomial_value hy]
  have hx : y / (1 + y) ∈ Ioo (0 : ℝ) 1 :=
    ⟨by positivity, (div_lt_iff₀ (by positivity)).2 (by linarith)⟩
  generalize y / (1 + y) = x at hx ⊢
  norm_num only [I4RayMonomial.value, I4RayMonomial.unit, Rat.cast_one,
    Rat.cast_neg, zpow_neg, zpow_natCast, zpow_ofNat, zpow_zero, zpow_one]
  all_goals field_simp [hx.1.ne', sub_ne_zero.mpr hx.2.ne,
    sub_ne_zero.mpr hx.2.ne.symm]
  all_goals ring

/-- Rational representative of the mapped argument 1 / (x ^ 2). -/
def i4ExactP1RayArgument25 : I4ExactRational := i4ExactRayMonomial 1 (-2) 0 0 0

theorem i4_exact_p1_ray_argument_25 {y : ℝ} (hy : 0 < y) :
    i4ExactP1RayArgument25.value y = let x := y / (1 + y); 1 / (x ^ 2) := by
  rw [i4ExactP1RayArgument25, i4_exact_ray_monomial_value hy]
  have hx : y / (1 + y) ∈ Ioo (0 : ℝ) 1 :=
    ⟨by positivity, (div_lt_iff₀ (by positivity)).2 (by linarith)⟩
  generalize y / (1 + y) = x at hx ⊢
  norm_num only [I4RayMonomial.value, I4RayMonomial.unit, Rat.cast_one,
    Rat.cast_neg, zpow_neg, zpow_natCast, zpow_ofNat, zpow_zero, zpow_one]
  all_goals field_simp [hx.1.ne', sub_ne_zero.mpr hx.2.ne,
    sub_ne_zero.mpr hx.2.ne.symm]

/-- Rational representative of the mapped argument x ^ 2. -/
def i4ExactP1RayArgument26 : I4ExactRational := i4ExactRayMonomial 1 2 0 0 0

theorem i4_exact_p1_ray_argument_26 {y : ℝ} (hy : 0 < y) :
    i4ExactP1RayArgument26.value y = let x := y / (1 + y); x ^ 2 := by
  rw [i4ExactP1RayArgument26, i4_exact_ray_monomial_value hy]
  have hx : y / (1 + y) ∈ Ioo (0 : ℝ) 1 :=
    ⟨by positivity, (div_lt_iff₀ (by positivity)).2 (by linarith)⟩
  generalize y / (1 + y) = x at hx ⊢
  norm_num only [I4RayMonomial.value, I4RayMonomial.unit, Rat.cast_one,
    Rat.cast_neg, zpow_neg, zpow_natCast, zpow_ofNat, zpow_zero, zpow_one]
  all_goals field_simp [hx.1.ne', sub_ne_zero.mpr hx.2.ne,
    sub_ne_zero.mpr hx.2.ne.symm]

/-- Rational representative of the mapped argument x ^ 2 + x + 1. -/
def i4ExactP1RayArgument27 : I4ExactRational := i4ExactRayMonomial 1 0 0 0 1

theorem i4_exact_p1_ray_argument_27 {y : ℝ} (hy : 0 < y) :
    i4ExactP1RayArgument27.value y = let x := y / (1 + y); x ^ 2 + x + 1 := by
  rw [i4ExactP1RayArgument27, i4_exact_ray_monomial_value hy]
  have hx : y / (1 + y) ∈ Ioo (0 : ℝ) 1 :=
    ⟨by positivity, (div_lt_iff₀ (by positivity)).2 (by linarith)⟩
  generalize y / (1 + y) = x at hx ⊢
  norm_num only [I4RayMonomial.value, I4RayMonomial.unit, Rat.cast_one,
    Rat.cast_neg, zpow_neg, zpow_natCast, zpow_ofNat, zpow_zero, zpow_one]
  all_goals field_simp [hx.1.ne', sub_ne_zero.mpr hx.2.ne,
    sub_ne_zero.mpr hx.2.ne.symm]
  all_goals ring

/-- Rational representative of the mapped argument x ^ 2 / ((x - 1) * (x + 1)). -/
def i4ExactP1RayArgument28 : I4ExactRational := i4ExactRayMonomial (-1) 2 (-1) (-1) 0

theorem i4_exact_p1_ray_argument_28 {y : ℝ} (hy : 0 < y) :
    i4ExactP1RayArgument28.value y = let x := y / (1 + y); x ^ 2 / ((x - 1) * (x + 1)) := by
  rw [i4ExactP1RayArgument28, i4_exact_ray_monomial_value hy]
  have hx : y / (1 + y) ∈ Ioo (0 : ℝ) 1 :=
    ⟨by positivity, (div_lt_iff₀ (by positivity)).2 (by linarith)⟩
  generalize y / (1 + y) = x at hx ⊢
  norm_num only [I4RayMonomial.value, I4RayMonomial.unit, Rat.cast_one,
    Rat.cast_neg, zpow_neg, zpow_natCast, zpow_ofNat, zpow_zero, zpow_one]
  all_goals field_simp [hx.1.ne', sub_ne_zero.mpr hx.2.ne,
    sub_ne_zero.mpr hx.2.ne.symm]
  all_goals ring

/-- Rational representative of the mapped argument x ^ 2 / (x ^ 2 + x + 1). -/
def i4ExactP1RayArgument29 : I4ExactRational := i4ExactRayMonomial 1 2 0 0 (-1)

theorem i4_exact_p1_ray_argument_29 {y : ℝ} (hy : 0 < y) :
    i4ExactP1RayArgument29.value y = let x := y / (1 + y); x ^ 2 / (x ^ 2 + x + 1) := by
  rw [i4ExactP1RayArgument29, i4_exact_ray_monomial_value hy]
  have hx : y / (1 + y) ∈ Ioo (0 : ℝ) 1 :=
    ⟨by positivity, (div_lt_iff₀ (by positivity)).2 (by linarith)⟩
  generalize y / (1 + y) = x at hx ⊢
  norm_num only [I4RayMonomial.value, I4RayMonomial.unit, Rat.cast_one,
    Rat.cast_neg, zpow_neg, zpow_natCast, zpow_ofNat, zpow_zero, zpow_one]
  all_goals field_simp [hx.1.ne', sub_ne_zero.mpr hx.2.ne,
    sub_ne_zero.mpr hx.2.ne.symm]
  all_goals ring

/-- Rational representative of the mapped argument x / (x + 1). -/
def i4ExactP1RayArgument30 : I4ExactRational := i4ExactRayMonomial 1 1 0 (-1) 0

theorem i4_exact_p1_ray_argument_30 {y : ℝ} (hy : 0 < y) :
    i4ExactP1RayArgument30.value y = let x := y / (1 + y); x / (x + 1) := by
  rw [i4ExactP1RayArgument30, i4_exact_ray_monomial_value hy]
  have hx : y / (1 + y) ∈ Ioo (0 : ℝ) 1 :=
    ⟨by positivity, (div_lt_iff₀ (by positivity)).2 (by linarith)⟩
  generalize y / (1 + y) = x at hx ⊢
  norm_num only [I4RayMonomial.value, I4RayMonomial.unit, Rat.cast_one,
    Rat.cast_neg, zpow_neg, zpow_natCast, zpow_ofNat, zpow_zero, zpow_one]
  all_goals field_simp [hx.1.ne', sub_ne_zero.mpr hx.2.ne,
    sub_ne_zero.mpr hx.2.ne.symm]
  all_goals ring

/-- Rational representative of the mapped argument x / (x + 1) ^ 2. -/
def i4ExactP1RayArgument31 : I4ExactRational := i4ExactRayMonomial 1 1 0 (-2) 0

theorem i4_exact_p1_ray_argument_31 {y : ℝ} (hy : 0 < y) :
    i4ExactP1RayArgument31.value y = let x := y / (1 + y); x / (x + 1) ^ 2 := by
  rw [i4ExactP1RayArgument31, i4_exact_ray_monomial_value hy]
  have hx : y / (1 + y) ∈ Ioo (0 : ℝ) 1 :=
    ⟨by positivity, (div_lt_iff₀ (by positivity)).2 (by linarith)⟩
  generalize y / (1 + y) = x at hx ⊢
  norm_num only [I4RayMonomial.value, I4RayMonomial.unit, Rat.cast_one,
    Rat.cast_neg, zpow_neg, zpow_natCast, zpow_ofNat, zpow_zero, zpow_one]
  all_goals field_simp [hx.1.ne', sub_ne_zero.mpr hx.2.ne,
    sub_ne_zero.mpr hx.2.ne.symm]
  all_goals ring

/-- Rational representative of the mapped argument x / (x - 1). -/
def i4ExactP1RayArgument32 : I4ExactRational := i4ExactRayMonomial (-1) 1 (-1) 0 0

theorem i4_exact_p1_ray_argument_32 {y : ℝ} (hy : 0 < y) :
    i4ExactP1RayArgument32.value y = let x := y / (1 + y); x / (x - 1) := by
  rw [i4ExactP1RayArgument32, i4_exact_ray_monomial_value hy]
  have hx : y / (1 + y) ∈ Ioo (0 : ℝ) 1 :=
    ⟨by positivity, (div_lt_iff₀ (by positivity)).2 (by linarith)⟩
  generalize y / (1 + y) = x at hx ⊢
  norm_num only [I4RayMonomial.value, I4RayMonomial.unit, Rat.cast_one,
    Rat.cast_neg, zpow_neg, zpow_natCast, zpow_ofNat, zpow_zero, zpow_one]
  all_goals field_simp [hx.1.ne', sub_ne_zero.mpr hx.2.ne,
    sub_ne_zero.mpr hx.2.ne.symm]
  all_goals ring

end QED.ThreeLoopE

end
