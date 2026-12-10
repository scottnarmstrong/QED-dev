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

/-- Rational representative of the mapped argument (x + 1) ^ 2 / x. -/
def i4ExactP1RayArgument00 : I4ExactRational := i4ExactRayMonomial 1 (-1) 0 2 0

theorem i4_exact_p1_ray_argument_00 {y : ℝ} (hy : 0 < y) :
    i4ExactP1RayArgument00.value y = let x := y / (1 + y); (x + 1) ^ 2 / x := by
  rw [i4ExactP1RayArgument00, i4_exact_ray_monomial_value hy]
  have hx : y / (1 + y) ∈ Ioo (0 : ℝ) 1 :=
    ⟨by positivity, (div_lt_iff₀ (by positivity)).2 (by linarith)⟩
  generalize y / (1 + y) = x at hx ⊢
  norm_num only [I4RayMonomial.value, I4RayMonomial.unit, Rat.cast_one,
    Rat.cast_neg, zpow_neg, zpow_natCast, zpow_ofNat, zpow_zero, zpow_one]
  all_goals field_simp [hx.1.ne', sub_ne_zero.mpr hx.2.ne,
    sub_ne_zero.mpr hx.2.ne.symm]
  all_goals ring

/-- Rational representative of the mapped argument (x + 1) / (x ^ 2 + x + 1). -/
def i4ExactP1RayArgument01 : I4ExactRational := i4ExactRayMonomial 1 0 0 1 (-1)

theorem i4_exact_p1_ray_argument_01 {y : ℝ} (hy : 0 < y) :
    i4ExactP1RayArgument01.value y = let x := y / (1 + y); (x + 1) / (x ^ 2 + x + 1) := by
  rw [i4ExactP1RayArgument01, i4_exact_ray_monomial_value hy]
  have hx : y / (1 + y) ∈ Ioo (0 : ℝ) 1 :=
    ⟨by positivity, (div_lt_iff₀ (by positivity)).2 (by linarith)⟩
  generalize y / (1 + y) = x at hx ⊢
  norm_num only [I4RayMonomial.value, I4RayMonomial.unit, Rat.cast_one,
    Rat.cast_neg, zpow_neg, zpow_natCast, zpow_ofNat, zpow_zero, zpow_one]
  all_goals field_simp [hx.1.ne', sub_ne_zero.mpr hx.2.ne,
    sub_ne_zero.mpr hx.2.ne.symm]
  all_goals ring

/-- Rational representative of the mapped argument (x + 1) / x. -/
def i4ExactP1RayArgument02 : I4ExactRational := i4ExactRayMonomial 1 (-1) 0 1 0

theorem i4_exact_p1_ray_argument_02 {y : ℝ} (hy : 0 < y) :
    i4ExactP1RayArgument02.value y = let x := y / (1 + y); (x + 1) / x := by
  rw [i4ExactP1RayArgument02, i4_exact_ray_monomial_value hy]
  have hx : y / (1 + y) ∈ Ioo (0 : ℝ) 1 :=
    ⟨by positivity, (div_lt_iff₀ (by positivity)).2 (by linarith)⟩
  generalize y / (1 + y) = x at hx ⊢
  norm_num only [I4RayMonomial.value, I4RayMonomial.unit, Rat.cast_one,
    Rat.cast_neg, zpow_neg, zpow_natCast, zpow_ofNat, zpow_zero, zpow_one]
  all_goals field_simp [hx.1.ne', sub_ne_zero.mpr hx.2.ne,
    sub_ne_zero.mpr hx.2.ne.symm]
  all_goals ring

/-- Rational representative of the mapped argument (x - 1) * (x + 1) / x ^ 2. -/
def i4ExactP1RayArgument03 : I4ExactRational := i4ExactRayMonomial (-1) (-2) 1 1 0

theorem i4_exact_p1_ray_argument_03 {y : ℝ} (hy : 0 < y) :
    i4ExactP1RayArgument03.value y = let x := y / (1 + y); (x - 1) * (x + 1) / x ^ 2 := by
  rw [i4ExactP1RayArgument03, i4_exact_ray_monomial_value hy]
  have hx : y / (1 + y) ∈ Ioo (0 : ℝ) 1 :=
    ⟨by positivity, (div_lt_iff₀ (by positivity)).2 (by linarith)⟩
  generalize y / (1 + y) = x at hx ⊢
  norm_num only [I4RayMonomial.value, I4RayMonomial.unit, Rat.cast_one,
    Rat.cast_neg, zpow_neg, zpow_natCast, zpow_ofNat, zpow_zero, zpow_one]
  all_goals field_simp [hx.1.ne', sub_ne_zero.mpr hx.2.ne,
    sub_ne_zero.mpr hx.2.ne.symm]
  all_goals ring

/-- Rational representative of the mapped argument (x - 1) / x. -/
def i4ExactP1RayArgument04 : I4ExactRational := i4ExactRayMonomial (-1) (-1) 1 0 0

theorem i4_exact_p1_ray_argument_04 {y : ℝ} (hy : 0 < y) :
    i4ExactP1RayArgument04.value y = let x := y / (1 + y); (x - 1) / x := by
  rw [i4ExactP1RayArgument04, i4_exact_ray_monomial_value hy]
  have hx : y / (1 + y) ∈ Ioo (0 : ℝ) 1 :=
    ⟨by positivity, (div_lt_iff₀ (by positivity)).2 (by linarith)⟩
  generalize y / (1 + y) = x at hx ⊢
  norm_num only [I4RayMonomial.value, I4RayMonomial.unit, Rat.cast_one,
    Rat.cast_neg, zpow_neg, zpow_natCast, zpow_ofNat, zpow_zero, zpow_one]
  all_goals field_simp [hx.1.ne', sub_ne_zero.mpr hx.2.ne,
    sub_ne_zero.mpr hx.2.ne.symm]
  all_goals ring

/-- Rational representative of the mapped argument (x ^ 2 + x + 1) / (x + 1) ^ 2. -/
def i4ExactP1RayArgument05 : I4ExactRational := i4ExactRayMonomial 1 0 0 (-2) 1

theorem i4_exact_p1_ray_argument_05 {y : ℝ} (hy : 0 < y) :
    i4ExactP1RayArgument05.value y = let x := y / (1 + y); (x ^ 2 + x + 1) / (x + 1) ^ 2 := by
  rw [i4ExactP1RayArgument05, i4_exact_ray_monomial_value hy]
  have hx : y / (1 + y) ∈ Ioo (0 : ℝ) 1 :=
    ⟨by positivity, (div_lt_iff₀ (by positivity)).2 (by linarith)⟩
  generalize y / (1 + y) = x at hx ⊢
  norm_num only [I4RayMonomial.value, I4RayMonomial.unit, Rat.cast_one,
    Rat.cast_neg, zpow_neg, zpow_natCast, zpow_ofNat, zpow_zero, zpow_one]
  all_goals field_simp [hx.1.ne', sub_ne_zero.mpr hx.2.ne,
    sub_ne_zero.mpr hx.2.ne.symm]
  all_goals ring

/-- Rational representative of the mapped argument (x ^ 2 + x + 1) / x ^ 2. -/
def i4ExactP1RayArgument06 : I4ExactRational := i4ExactRayMonomial 1 (-2) 0 0 1

theorem i4_exact_p1_ray_argument_06 {y : ℝ} (hy : 0 < y) :
    i4ExactP1RayArgument06.value y = let x := y / (1 + y); (x ^ 2 + x + 1) / x ^ 2 := by
  rw [i4ExactP1RayArgument06, i4_exact_ray_monomial_value hy]
  have hx : y / (1 + y) ∈ Ioo (0 : ℝ) 1 :=
    ⟨by positivity, (div_lt_iff₀ (by positivity)).2 (by linarith)⟩
  generalize y / (1 + y) = x at hx ⊢
  norm_num only [I4RayMonomial.value, I4RayMonomial.unit, Rat.cast_one,
    Rat.cast_neg, zpow_neg, zpow_natCast, zpow_ofNat, zpow_zero, zpow_one]
  all_goals field_simp [hx.1.ne', sub_ne_zero.mpr hx.2.ne,
    sub_ne_zero.mpr hx.2.ne.symm]
  all_goals ring

/-- Rational representative of the mapped argument -(x + 1) / x ^ 2. -/
def i4ExactP1RayArgument07 : I4ExactRational := i4ExactRayMonomial (-1) (-2) 0 1 0

theorem i4_exact_p1_ray_argument_07 {y : ℝ} (hy : 0 < y) :
    i4ExactP1RayArgument07.value y = let x := y / (1 + y); -(x + 1) / x ^ 2 := by
  rw [i4ExactP1RayArgument07, i4_exact_ray_monomial_value hy]
  have hx : y / (1 + y) ∈ Ioo (0 : ℝ) 1 :=
    ⟨by positivity, (div_lt_iff₀ (by positivity)).2 (by linarith)⟩
  generalize y / (1 + y) = x at hx ⊢
  norm_num only [I4RayMonomial.value, I4RayMonomial.unit, Rat.cast_one,
    Rat.cast_neg, zpow_neg, zpow_natCast, zpow_ofNat, zpow_zero, zpow_one]
  all_goals field_simp [hx.1.ne', sub_ne_zero.mpr hx.2.ne,
    sub_ne_zero.mpr hx.2.ne.symm]
  all_goals ring

/-- Rational representative of the mapped argument -(x - 1) * (x + 1). -/
def i4ExactP1RayArgument08 : I4ExactRational := i4ExactRayMonomial 1 0 1 1 0

theorem i4_exact_p1_ray_argument_08 {y : ℝ} (hy : 0 < y) :
    i4ExactP1RayArgument08.value y = let x := y / (1 + y); -(x - 1) * (x + 1) := by
  rw [i4ExactP1RayArgument08, i4_exact_ray_monomial_value hy]
  have hx : y / (1 + y) ∈ Ioo (0 : ℝ) 1 :=
    ⟨by positivity, (div_lt_iff₀ (by positivity)).2 (by linarith)⟩
  generalize y / (1 + y) = x at hx ⊢
  norm_num only [I4RayMonomial.value, I4RayMonomial.unit, Rat.cast_one,
    Rat.cast_neg, zpow_neg, zpow_natCast, zpow_ofNat, zpow_zero, zpow_one]
  all_goals field_simp [hx.1.ne', sub_ne_zero.mpr hx.2.ne,
    sub_ne_zero.mpr hx.2.ne.symm]
  all_goals ring

/-- Rational representative of the mapped argument -(x - 1) / (x + 1). -/
def i4ExactP1RayArgument09 : I4ExactRational := i4ExactRayMonomial 1 0 1 (-1) 0

theorem i4_exact_p1_ray_argument_09 {y : ℝ} (hy : 0 < y) :
    i4ExactP1RayArgument09.value y = let x := y / (1 + y); -(x - 1) / (x + 1) := by
  rw [i4ExactP1RayArgument09, i4_exact_ray_monomial_value hy]
  have hx : y / (1 + y) ∈ Ioo (0 : ℝ) 1 :=
    ⟨by positivity, (div_lt_iff₀ (by positivity)).2 (by linarith)⟩
  generalize y / (1 + y) = x at hx ⊢
  norm_num only [I4RayMonomial.value, I4RayMonomial.unit, Rat.cast_one,
    Rat.cast_neg, zpow_neg, zpow_natCast, zpow_ofNat, zpow_zero, zpow_one]
  all_goals field_simp [hx.1.ne', sub_ne_zero.mpr hx.2.ne,
    sub_ne_zero.mpr hx.2.ne.symm]
  all_goals ring

/-- Rational representative of the mapped argument -(x ^ 2 + x + 1) / x. -/
def i4ExactP1RayArgument10 : I4ExactRational := i4ExactRayMonomial (-1) (-1) 0 0 1

theorem i4_exact_p1_ray_argument_10 {y : ℝ} (hy : 0 < y) :
    i4ExactP1RayArgument10.value y = let x := y / (1 + y); -(x ^ 2 + x + 1) / x := by
  rw [i4ExactP1RayArgument10, i4_exact_ray_monomial_value hy]
  have hx : y / (1 + y) ∈ Ioo (0 : ℝ) 1 :=
    ⟨by positivity, (div_lt_iff₀ (by positivity)).2 (by linarith)⟩
  generalize y / (1 + y) = x at hx ⊢
  norm_num only [I4RayMonomial.value, I4RayMonomial.unit, Rat.cast_one,
    Rat.cast_neg, zpow_neg, zpow_natCast, zpow_ofNat, zpow_zero, zpow_one]
  all_goals field_simp [hx.1.ne', sub_ne_zero.mpr hx.2.ne,
    sub_ne_zero.mpr hx.2.ne.symm]
  all_goals ring

/-- Rational representative of the mapped argument -1 / ((x - 1) * (x + 1)). -/
def i4ExactP1RayArgument11 : I4ExactRational := i4ExactRayMonomial 1 0 (-1) (-1) 0

theorem i4_exact_p1_ray_argument_11 {y : ℝ} (hy : 0 < y) :
    i4ExactP1RayArgument11.value y = let x := y / (1 + y); -1 / ((x - 1) * (x + 1)) := by
  rw [i4ExactP1RayArgument11, i4_exact_ray_monomial_value hy]
  have hx : y / (1 + y) ∈ Ioo (0 : ℝ) 1 :=
    ⟨by positivity, (div_lt_iff₀ (by positivity)).2 (by linarith)⟩
  generalize y / (1 + y) = x at hx ⊢
  norm_num only [I4RayMonomial.value, I4RayMonomial.unit, Rat.cast_one,
    Rat.cast_neg, zpow_neg, zpow_natCast, zpow_ofNat, zpow_zero, zpow_one]
  all_goals field_simp [hx.1.ne', sub_ne_zero.mpr hx.2.ne,
    sub_ne_zero.mpr hx.2.ne.symm]
  all_goals ring

/-- Rational representative of the mapped argument -1 / (x - 1). -/
def i4ExactP1RayArgument12 : I4ExactRational := i4ExactRayMonomial 1 0 (-1) 0 0

theorem i4_exact_p1_ray_argument_12 {y : ℝ} (hy : 0 < y) :
    i4ExactP1RayArgument12.value y = let x := y / (1 + y); -1 / (x - 1) := by
  rw [i4ExactP1RayArgument12, i4_exact_ray_monomial_value hy]
  have hx : y / (1 + y) ∈ Ioo (0 : ℝ) 1 :=
    ⟨by positivity, (div_lt_iff₀ (by positivity)).2 (by linarith)⟩
  generalize y / (1 + y) = x at hx ⊢
  norm_num only [I4RayMonomial.value, I4RayMonomial.unit, Rat.cast_one,
    Rat.cast_neg, zpow_neg, zpow_natCast, zpow_ofNat, zpow_zero, zpow_one]
  all_goals field_simp [hx.1.ne', sub_ne_zero.mpr hx.2.ne,
    sub_ne_zero.mpr hx.2.ne.symm]
  all_goals ring

/-- Rational representative of the mapped argument -1 / (x * (x + 1)). -/
def i4ExactP1RayArgument13 : I4ExactRational := i4ExactRayMonomial (-1) (-1) 0 (-1) 0

theorem i4_exact_p1_ray_argument_13 {y : ℝ} (hy : 0 < y) :
    i4ExactP1RayArgument13.value y = let x := y / (1 + y); -1 / (x * (x + 1)) := by
  rw [i4ExactP1RayArgument13, i4_exact_ray_monomial_value hy]
  have hx : y / (1 + y) ∈ Ioo (0 : ℝ) 1 :=
    ⟨by positivity, (div_lt_iff₀ (by positivity)).2 (by linarith)⟩
  generalize y / (1 + y) = x at hx ⊢
  norm_num only [I4RayMonomial.value, I4RayMonomial.unit, Rat.cast_one,
    Rat.cast_neg, zpow_neg, zpow_natCast, zpow_ofNat, zpow_zero, zpow_one]
  all_goals field_simp [hx.1.ne', sub_ne_zero.mpr hx.2.ne,
    sub_ne_zero.mpr hx.2.ne.symm]
  all_goals ring

/-- Rational representative of the mapped argument -1 / x. -/
def i4ExactP1RayArgument14 : I4ExactRational := i4ExactRayMonomial (-1) (-1) 0 0 0

theorem i4_exact_p1_ray_argument_14 {y : ℝ} (hy : 0 < y) :
    i4ExactP1RayArgument14.value y = let x := y / (1 + y); -1 / x := by
  rw [i4ExactP1RayArgument14, i4_exact_ray_monomial_value hy]
  have hx : y / (1 + y) ∈ Ioo (0 : ℝ) 1 :=
    ⟨by positivity, (div_lt_iff₀ (by positivity)).2 (by linarith)⟩
  generalize y / (1 + y) = x at hx ⊢
  norm_num only [I4RayMonomial.value, I4RayMonomial.unit, Rat.cast_one,
    Rat.cast_neg, zpow_neg, zpow_natCast, zpow_ofNat, zpow_zero, zpow_one]
  all_goals field_simp [hx.1.ne', sub_ne_zero.mpr hx.2.ne,
    sub_ne_zero.mpr hx.2.ne.symm]

/-- Rational representative of the mapped argument -x. -/
def i4ExactP1RayArgument15 : I4ExactRational := i4ExactRayMonomial (-1) 1 0 0 0

theorem i4_exact_p1_ray_argument_15 {y : ℝ} (hy : 0 < y) :
    i4ExactP1RayArgument15.value y = let x := y / (1 + y); -x := by
  rw [i4ExactP1RayArgument15, i4_exact_ray_monomial_value hy]
  have hx : y / (1 + y) ∈ Ioo (0 : ℝ) 1 :=
    ⟨by positivity, (div_lt_iff₀ (by positivity)).2 (by linarith)⟩
  generalize y / (1 + y) = x at hx ⊢
  norm_num only [I4RayMonomial.value, I4RayMonomial.unit, Rat.cast_one,
    Rat.cast_neg, zpow_neg, zpow_natCast, zpow_ofNat, zpow_zero, zpow_one]
  all_goals field_simp [hx.1.ne', sub_ne_zero.mpr hx.2.ne,
    sub_ne_zero.mpr hx.2.ne.symm]

/-- Rational representative of the mapped argument -x * (x + 1). -/
def i4ExactP1RayArgument16 : I4ExactRational := i4ExactRayMonomial (-1) 1 0 1 0

theorem i4_exact_p1_ray_argument_16 {y : ℝ} (hy : 0 < y) :
    i4ExactP1RayArgument16.value y = let x := y / (1 + y); -x * (x + 1) := by
  rw [i4ExactP1RayArgument16, i4_exact_ray_monomial_value hy]
  have hx : y / (1 + y) ∈ Ioo (0 : ℝ) 1 :=
    ⟨by positivity, (div_lt_iff₀ (by positivity)).2 (by linarith)⟩
  generalize y / (1 + y) = x at hx ⊢
  norm_num only [I4RayMonomial.value, I4RayMonomial.unit, Rat.cast_one,
    Rat.cast_neg, zpow_neg, zpow_natCast, zpow_ofNat, zpow_zero, zpow_one]
  all_goals field_simp [hx.1.ne', sub_ne_zero.mpr hx.2.ne,
    sub_ne_zero.mpr hx.2.ne.symm]
  all_goals ring

/-- Rational representative of the mapped argument -x ^ 2 / (x + 1). -/
def i4ExactP1RayArgument17 : I4ExactRational := i4ExactRayMonomial (-1) 2 0 (-1) 0

theorem i4_exact_p1_ray_argument_17 {y : ℝ} (hy : 0 < y) :
    i4ExactP1RayArgument17.value y = let x := y / (1 + y); -x ^ 2 / (x + 1) := by
  rw [i4ExactP1RayArgument17, i4_exact_ray_monomial_value hy]
  have hx : y / (1 + y) ∈ Ioo (0 : ℝ) 1 :=
    ⟨by positivity, (div_lt_iff₀ (by positivity)).2 (by linarith)⟩
  generalize y / (1 + y) = x at hx ⊢
  norm_num only [I4RayMonomial.value, I4RayMonomial.unit, Rat.cast_one,
    Rat.cast_neg, zpow_neg, zpow_natCast, zpow_ofNat, zpow_zero, zpow_one]
  all_goals field_simp [hx.1.ne', sub_ne_zero.mpr hx.2.ne,
    sub_ne_zero.mpr hx.2.ne.symm]
  all_goals ring

/-- Rational representative of the mapped argument 1 - x. -/
def i4ExactP1RayArgument18 : I4ExactRational := i4ExactRayMonomial 1 0 1 0 0

theorem i4_exact_p1_ray_argument_18 {y : ℝ} (hy : 0 < y) :
    i4ExactP1RayArgument18.value y = let x := y / (1 + y); 1 - x := by
  rw [i4ExactP1RayArgument18, i4_exact_ray_monomial_value hy]
  have hx : y / (1 + y) ∈ Ioo (0 : ℝ) 1 :=
    ⟨by positivity, (div_lt_iff₀ (by positivity)).2 (by linarith)⟩
  generalize y / (1 + y) = x at hx ⊢
  norm_num only [I4RayMonomial.value, I4RayMonomial.unit, Rat.cast_one,
    Rat.cast_neg, zpow_neg, zpow_natCast, zpow_ofNat, zpow_zero, zpow_one]
  all_goals field_simp [hx.1.ne', sub_ne_zero.mpr hx.2.ne,
    sub_ne_zero.mpr hx.2.ne.symm]

/-- Rational representative of the mapped argument 1 / (x + 1). -/
def i4ExactP1RayArgument19 : I4ExactRational := i4ExactRayMonomial 1 0 0 (-1) 0

theorem i4_exact_p1_ray_argument_19 {y : ℝ} (hy : 0 < y) :
    i4ExactP1RayArgument19.value y = let x := y / (1 + y); 1 / (x + 1) := by
  rw [i4ExactP1RayArgument19, i4_exact_ray_monomial_value hy]
  have hx : y / (1 + y) ∈ Ioo (0 : ℝ) 1 :=
    ⟨by positivity, (div_lt_iff₀ (by positivity)).2 (by linarith)⟩
  generalize y / (1 + y) = x at hx ⊢
  norm_num only [I4RayMonomial.value, I4RayMonomial.unit, Rat.cast_one,
    Rat.cast_neg, zpow_neg, zpow_natCast, zpow_ofNat, zpow_zero, zpow_one]
  all_goals field_simp [hx.1.ne', sub_ne_zero.mpr hx.2.ne,
    sub_ne_zero.mpr hx.2.ne.symm]
  all_goals ring

/-- Rational representative of the mapped argument 1 / (x ^ 2 + x + 1). -/
def i4ExactP1RayArgument20 : I4ExactRational := i4ExactRayMonomial 1 0 0 0 (-1)

theorem i4_exact_p1_ray_argument_20 {y : ℝ} (hy : 0 < y) :
    i4ExactP1RayArgument20.value y = let x := y / (1 + y); 1 / (x ^ 2 + x + 1) := by
  rw [i4ExactP1RayArgument20, i4_exact_ray_monomial_value hy]
  have hx : y / (1 + y) ∈ Ioo (0 : ℝ) 1 :=
    ⟨by positivity, (div_lt_iff₀ (by positivity)).2 (by linarith)⟩
  generalize y / (1 + y) = x at hx ⊢
  norm_num only [I4RayMonomial.value, I4RayMonomial.unit, Rat.cast_one,
    Rat.cast_neg, zpow_neg, zpow_natCast, zpow_ofNat, zpow_zero, zpow_one]
  all_goals field_simp [hx.1.ne', sub_ne_zero.mpr hx.2.ne,
    sub_ne_zero.mpr hx.2.ne.symm]
  all_goals ring

/-- Rational representative of the mapped argument 1 / (x). -/
def i4ExactP1RayArgument21 : I4ExactRational := i4ExactRayMonomial 1 (-1) 0 0 0

theorem i4_exact_p1_ray_argument_21 {y : ℝ} (hy : 0 < y) :
    i4ExactP1RayArgument21.value y = let x := y / (1 + y); 1 / (x) := by
  rw [i4ExactP1RayArgument21, i4_exact_ray_monomial_value hy]
  have hx : y / (1 + y) ∈ Ioo (0 : ℝ) 1 :=
    ⟨by positivity, (div_lt_iff₀ (by positivity)).2 (by linarith)⟩
  generalize y / (1 + y) = x at hx ⊢
  norm_num only [I4RayMonomial.value, I4RayMonomial.unit, Rat.cast_one,
    Rat.cast_neg, zpow_neg, zpow_natCast, zpow_ofNat, zpow_zero, zpow_one]
  all_goals field_simp [hx.1.ne', sub_ne_zero.mpr hx.2.ne,
    sub_ne_zero.mpr hx.2.ne.symm]

/-- Rational representative of the mapped argument x. -/
def i4ExactP1RayArgument22 : I4ExactRational := i4ExactRayMonomial 1 1 0 0 0

theorem i4_exact_p1_ray_argument_22 {y : ℝ} (hy : 0 < y) :
    i4ExactP1RayArgument22.value y = let x := y / (1 + y); x := by
  rw [i4ExactP1RayArgument22, i4_exact_ray_monomial_value hy]
  have hx : y / (1 + y) ∈ Ioo (0 : ℝ) 1 :=
    ⟨by positivity, (div_lt_iff₀ (by positivity)).2 (by linarith)⟩
  generalize y / (1 + y) = x at hx ⊢
  norm_num only [I4RayMonomial.value, I4RayMonomial.unit, Rat.cast_one,
    Rat.cast_neg, zpow_neg, zpow_natCast, zpow_ofNat, zpow_zero, zpow_one]
  all_goals field_simp [hx.1.ne', sub_ne_zero.mpr hx.2.ne,
    sub_ne_zero.mpr hx.2.ne.symm]

/-- Rational representative of the mapped argument x + 1. -/
def i4ExactP1RayArgument23 : I4ExactRational := i4ExactRayMonomial 1 0 0 1 0

theorem i4_exact_p1_ray_argument_23 {y : ℝ} (hy : 0 < y) :
    i4ExactP1RayArgument23.value y = let x := y / (1 + y); x + 1 := by
  rw [i4ExactP1RayArgument23, i4_exact_ray_monomial_value hy]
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
