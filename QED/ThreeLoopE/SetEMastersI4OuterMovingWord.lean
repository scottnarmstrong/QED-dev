/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4OuterVariationCompact
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Normed.Group.Bounded

/-!
# Set (e), master I₄: the integrated moving-root variation

The deletion formula solves the differentiated reciprocal word equation.
Its square-root bound at the initial endpoint identifies it with the
integral of that differentiated equation.
-/

@[expose] public section

open Set Real Filter Topology MeasureTheory
open QED.Polylog.HPL

namespace QED.ThreeLoopE

variable {α : Type*} [DecidableEq α]

/-- An iterated reciprocal word whose roots depend on a parameter. -/
noncomputable def i4OuterMovingWord (r : ℝ → α → ℝ) (s : α) (w : List α) (u t : ℝ) : ℝ :=
  i4OuterWord (fun a x => (x - r u a)⁻¹) s w t

/-- Deletion expression for the parameter derivative of a moving word. -/
noncomputable def i4OuterMovingVariation (r v : ℝ → α → ℝ) (s : α)
    (w : List α) (u t : ℝ) : ℝ :=
  i4OuterWordVariation (r u) (v u) s (fun w => i4OuterMovingWord r s w u) w t

/-- The parameter derivative of the integrand in the reciprocal word recurrence. -/
noncomputable def i4OuterMovingIntegrandDeriv (r v : ℝ → α → ℝ) (s a : α)
    (w : List α) (u t : ℝ) : ℝ :=
  v u a * ((t - r u a)⁻¹) ^ 2 * i4OuterMovingWord r s w u t +
    (t - r u a)⁻¹ * i4OuterMovingVariation r v s w u t

variable {r v : ℝ → α → ℝ} {s : α} {u : ℝ}

omit [DecidableEq α] in
private theorem i4_outer_moving_kernel_continuous (hno : ∀ a, r u a ∉ Ioo 0 1) (a : α) :
    ContinuousOn (fun t => (t - r u a)⁻¹) (Ioo 0 1) := by
  refine (continuousOn_id.sub continuousOn_const).inv₀ ?_
  intro t ht
  change t - r u a ≠ 0
  exact sub_ne_zero.mpr (fun he => hno a (he ▸ ht))

theorem i4_outer_moving_word_hasDerivAt_arg (hinj : Function.Injective (r u))
    (hz : r u s = 0) (hno : ∀ a, r u a ∉ Ioo 0 1) {t : ℝ} (ht : t ∈ Ioo 0 1)
    (a : α) (w : List α) :
    HasDerivAt (i4OuterMovingWord r s (a :: w) u)
      ((t - r u a)⁻¹ * i4OuterMovingWord r s w u t) t := by
  refine i4_hasDerivAt_outer_word_cons (K := fun a t => (t - r u a)⁻¹) (z := s)
    (fun t => by rw [hz, sub_zero]) (i4_outer_moving_kernel_continuous hno) ?_ a w ht
  intro e he b hb
  obtain ⟨C, hC, h⟩ := i4_outer_compact_kernel_bound (r := r) (s := s)
    (U := {u}) isCompact_singleton (fun _ => continuousOn_singleton _ _)
    (fun y hy => (mem_singleton_iff.mp hy).symm ▸ hinj)
    he (fun y hy => (mem_singleton_iff.mp hy).symm ▸ hz)
    (fun y hy => (mem_singleton_iff.mp hy).symm ▸ hno) hb
  exact ⟨C, hC, h u (mem_singleton u)⟩

theorem i4_outer_moving_word_continuous_arg (hinj : Function.Injective (r u))
    (hz : r u s = 0) (hno : ∀ a, r u a ∉ Ioo 0 1) (w : List α) :
    ContinuousOn (i4OuterMovingWord r s w u) (Ioo 0 1) := by
  cases w with
  | nil => exact continuousOn_const
  | cons a w =>
    intro t ht
    exact (i4_outer_moving_word_hasDerivAt_arg hinj hz hno ht a w).continuousAt.continuousWithinAt

theorem i4_outer_moving_variation_hasDerivAt_arg (hinj : Function.Injective (r u))
    (hz : r u s = 0) (hno : ∀ a, r u a ∉ Ioo 0 1) {t : ℝ} (ht : t ∈ Ioo 0 1)
    (a : α) (w : List α) :
    HasDerivAt (i4OuterMovingVariation r v s (a :: w) u)
      (i4OuterMovingIntegrandDeriv r v s a w u t) t :=
  i4_outer_word_variation_deriv (r := r u) (v := v u) (F := fun w => i4OuterMovingWord r s w u)
    hinj s (fun a h => hno a (h ▸ ht)) (hasDerivAt_const t 1)
    (i4_outer_moving_word_hasDerivAt_arg hinj hz hno ht) a w

private theorem i4_outer_moving_variation_continuous_arg (hinj : Function.Injective (r u))
    (hz : r u s = 0) (hno : ∀ a, r u a ∉ Ioo 0 1) (w : List α) :
    ContinuousOn (i4OuterMovingVariation r v s w u) (Ioo 0 1) := by
  cases w with
  | nil => exact continuousOn_const
  | cons a w =>
    intro t ht
    exact (i4_outer_moving_variation_hasDerivAt_arg (v := v) hinj hz hno ht a w).continuousAt
      |>.continuousWithinAt

theorem i4_outer_moving_integrand_deriv_continuous_arg (hinj : Function.Injective (r u))
    (hz : r u s = 0) (hno : ∀ a, r u a ∉ Ioo 0 1) (a : α) (w : List α) :
    ContinuousOn (i4OuterMovingIntegrandDeriv r v s a w u) (Ioo 0 1) := by
  have hk := i4_outer_moving_kernel_continuous hno a
  exact (((hk.pow 2).const_mul (v u a)).mul (i4_outer_moving_word_continuous_arg hinj hz hno w)).add
    (hk.mul (i4_outer_moving_variation_continuous_arg hinj hz hno w))

section Compact

variable {U : Set ℝ} (hU : IsCompact U)
variable (hr : ∀ a, ContinuousOn (fun u => r u a) U) (hv : ∀ a, ContinuousOn (fun u => v u a) U)
variable (hinj : ∀ u ∈ U, Function.Injective (r u))
variable (hz : ∀ u ∈ U, r u s = 0) (hvz : ∀ u ∈ U, v u s = 0)
variable (hno : ∀ u ∈ U, ∀ e, r u e ∉ Ioo 0 1) {b : ℝ} (hb : b < 1)

include hU hr hv hinj hz hvz hno hb

theorem i4_outer_moving_variation_bound_compact (w : List α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ U, ∀ t ∈ Ioc (0 : ℝ) b,
      |i4OuterMovingVariation r v s w u t| ≤ C * t ^ (1 / 2 : ℝ) := by
  have hK (e : α) (he : e ≠ s) := i4_outer_compact_kernel_bound hU hr hinj he hz hno hb
  have hzero (u : ℝ) (hu : u ∈ U) (t : ℝ) : (t - r u s)⁻¹ = t⁻¹ := by rw [hz u hu, sub_zero]
  exact i4_outer_word_variation_bound_uniform (F := fun u w => i4OuterMovingWord r s w u)
    (i4_outer_compact_gap_bound hU hr hv hinj)
    (i4_outer_compact_firstcoeff_bound hU hr hv hinj hz hvz hno hb)
    (fun _ hw => i4_outer_word_bound_uniform hb hzero hK hw)
    (i4_outer_word_bound_uniform_inv hb hzero hK) w

theorem i4_outer_moving_integrand_deriv_bound_compact (a : α) (w : List α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ U, ∀ t ∈ Ioc (0 : ℝ) b,
      |i4OuterMovingIntegrandDeriv r v s a w u t| ≤ C * t ^ (-(1 / 2) : ℝ) := by
  obtain ⟨M, hM, h₁⟩ := i4_outer_moving_variation_bound_compact hU hr hv hinj hz hvz hno hb w
  by_cases ha : a = s
  · subst a
    refine ⟨M, hM, fun u hu t ht => ?_⟩
    rw [i4OuterMovingIntegrandDeriv, hvz u hu, zero_mul, zero_mul, zero_add, hz u hu, sub_zero,
      abs_mul, abs_of_nonneg (inv_nonneg.mpr ht.1.le)]
    calc
      _ ≤ t⁻¹ * (M * t ^ (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left (h₁ u hu t ht) (inv_nonneg.mpr ht.1.le)
      _ = M * t ^ (-(1 / 2) : ℝ) := by
        rw [show -(1 / 2 : ℝ) = 1 / 2 - 1 by norm_num, rpow_sub_one ht.1.ne']
        ring
  · have hK (e : α) (he : e ≠ s) := i4_outer_compact_kernel_bound hU hr hinj he hz hno hb
    have hzero (u : ℝ) (hu : u ∈ U) (t : ℝ) : (t - r u s)⁻¹ = t⁻¹ :=
      by rw [hz u hu, sub_zero]
    obtain ⟨K, hK₀, h₂⟩ := hK a ha
    obtain ⟨B, hB, h₃⟩ := i4_outer_word_bound_uniform_inv hb hzero hK w
    obtain ⟨D, hD⟩ := hU.exists_bound_of_continuousOn (hv a)
    let L := max D 0
    have hL : 0 ≤ L := le_max_right _ _
    have h₄ (u : ℝ) (hu : u ∈ U) : |v u a| ≤ L := by
      have hh : |v u a| ≤ D := by simpa only [Real.norm_eq_abs] using hD u hu
      exact hh.trans (le_max_left _ _)
    refine ⟨L * K ^ 2 * B + K * M, by positivity, fun u hu t ht => ?_⟩
    rw [i4OuterMovingIntegrandDeriv, add_mul]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_mul, abs_pow, mul_assoc (L * K ^ 2)]
      exact mul_le_mul (mul_le_mul (h₄ u hu) (pow_le_pow_left₀ (abs_nonneg _) (h₂ u hu t ht) 2)
        (pow_nonneg (abs_nonneg _) _) hL) (h₃ u hu t ht) (abs_nonneg _)
        (mul_nonneg hL (pow_nonneg hK₀ _))
    · rw [abs_mul, mul_assoc K]
      apply mul_le_mul (h₂ u hu t ht) _ (abs_nonneg _) hK₀
      exact (h₁ u hu t ht).trans (mul_le_mul_of_nonneg_left
        (rpow_le_rpow_of_exponent_ge ht.1 (ht.2.trans hb.le) (by norm_num)) hM)

end Compact

theorem i4_outer_integral_moving_integrand_deriv (hinj : Function.Injective (r u))
    (hz : r u s = 0) (hvz : v u s = 0) (hno : ∀ a, r u a ∉ Ioo 0 1)
    {t : ℝ} (ht : t ∈ Ioo 0 1) (a : α) (w : List α) :
    (∫ x in Ioo (0 : ℝ) t, i4OuterMovingIntegrandDeriv r v s a w u x) =
      i4OuterMovingVariation r v s (a :: w) u t := by
  let U : Set ℝ := {u}
  have hU : IsCompact U := isCompact_singleton
  have hr a : ContinuousOn (fun y => r y a) U := continuousOn_singleton _ _
  have hv a : ContinuousOn (fun y => v y a) U := continuousOn_singleton _ _
  have he (y : ℝ) (hy : y ∈ U) : y = u := mem_singleton_iff.mp hy
  have hi (y : ℝ) (hy : y ∈ U) : Function.Injective (r y) := (he y hy).symm ▸ hinj
  have h₀ (y : ℝ) (hy : y ∈ U) : r y s = 0 := (he y hy).symm ▸ hz
  have h₁ (y : ℝ) (hy : y ∈ U) : v y s = 0 := (he y hy).symm ▸ hvz
  have h₂ (y : ℝ) (hy : y ∈ U) : ∀ a, r y a ∉ Ioo 0 1 := (he y hy).symm ▸ hno
  obtain ⟨C, _, hC⟩ := i4_outer_moving_variation_bound_compact hU hr hv hi h₀ h₁ h₂ ht.2 (a :: w)
  obtain ⟨D, _, hD⟩ := i4_outer_moving_integrand_deriv_bound_compact hU hr hv hi h₀ h₁ h₂ ht.2 a w
  have hu : u ∈ U := mem_singleton u
  have hL : Tendsto (i4OuterMovingVariation r v s (a :: w) u) (𝓝[>] 0) (𝓝 0) :=
    tendsto_zero_of_abs_le_rpow (by norm_num) ht.1 (hC u hu)
  have hR : Tendsto (i4OuterMovingVariation r v s (a :: w) u) (𝓝[<] t)
      (𝓝 (i4OuterMovingVariation r v s (a :: w) u t)) :=
    (i4_outer_moving_variation_hasDerivAt_arg hinj hz hno ht a w).continuousAt.continuousWithinAt
  have hInt := intervalIntegrable_of_le_rpow ht.1.le ht.2
    (i4_outer_moving_integrand_deriv_continuous_arg (v := v) hinj hz hno a w) (hD u hu)
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.1.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto ht.1
      (fun x hx => i4_outer_moving_variation_hasDerivAt_arg hinj hz hno
        (Ioo_subset_Ioo le_rfl ht.2.le hx) a w) hInt hL hR, sub_zero]

end QED.ThreeLoopE

end
