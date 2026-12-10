/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4OuterMovingWord
import QED.Polylog.ParamHPL
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-!
# Set (e), master I₄: differentiation in the root parameter

A compact neighborhood in the parameter interval gives uniform
domination. Differentiating the reciprocal recurrence then identifies
the derivative with the deletion expression.
-/

@[expose] public section

open Set Real Filter Topology MeasureTheory
open QED.Polylog.HPL QED.Polylog.ParamHPL

namespace QED.ThreeLoopE

variable {α : Type*} [DecidableEq α]

omit [DecidableEq α] in
private theorem i4_outer_gap_sum_all_base (l : α → α → ℝ) (s : α)
    (F : List α → ℝ → ℝ) {w : List α} (hw : I4OuterWordZeros s w) (t : ℝ) :
    i4OuterWordGapSum l s s F w t = 0 := by
  induction w generalizing F with
  | nil => rfl
  | cons a w ih =>
    obtain ⟨ha, hp⟩ := i4_outer_word_zeros_cons.mp hw
    subst a
    have e : w.headD s = s := by
      cases w with
      | nil => rfl
      | cons a w => exact (i4_outer_word_zeros_cons.mp hp).1
    simp only [i4OuterWordGapSum, e, sub_self, zero_mul, zero_add, ih _ hp]

private theorem i4_outer_moving_variation_all_base {r v : ℝ → α → ℝ} {s : α} {u : ℝ}
    (hvz : v u s = 0) {w : List α} (hw : I4OuterWordZeros s w) (t : ℝ) :
    i4OuterMovingVariation r v s w u t = 0 := by
  cases w with
  | nil => rfl
  | cons a w =>
    obtain ⟨ha, hp⟩ := i4_outer_word_zeros_cons.mp hw
    subst a
    have e : w.headD s = s := by
      cases w with
      | nil => rfl
      | cons a w => exact (i4_outer_word_zeros_cons.mp hp).1
    simp only [i4OuterMovingVariation, i4OuterWordVariation, e, i4_outer_gap_sum_all_base _ _ _ hp]
    simp [hvz, i4OuterGapVariation]

private theorem i4_outer_moving_integrand_continuous {r : ℝ → α → ℝ}
    {s : α} {u : ℝ} (hinj : Function.Injective (r u)) (hz : r u s = 0)
    (hno : ∀ a, r u a ∉ Ioo 0 1) (a : α) (w : List α) :
    ContinuousOn (fun t => (t - r u a)⁻¹ * i4OuterMovingWord r s w u t) (Ioo 0 1) := by
  have hc : ContinuousOn (fun t => (t - r u a)⁻¹) (Ioo 0 1) := by
    refine (continuousOn_id.sub continuousOn_const).inv₀ ?_
    intro t ht
    change t - r u a ≠ 0
    exact sub_ne_zero.mpr (fun he => hno a (he ▸ ht))
  exact hc.mul (i4_outer_moving_word_continuous_arg hinj hz hno w)

private theorem i4_outer_moving_integrand_intervalIntegrable {r : ℝ → α → ℝ}
    {s : α} {u : ℝ} (hinj : Function.Injective (r u)) (hz : r u s = 0)
    (hno : ∀ a, r u a ∉ Ioo 0 1) (a : α) (w : List α)
    (hw : ¬ I4OuterWordZeros s (a :: w)) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    IntervalIntegrable (fun x => (x - r u a)⁻¹ * i4OuterMovingWord r s w u x) volume 0 t := by
  let U : Set ℝ := {u}
  have hu : u ∈ U := mem_singleton u
  have hz' (y : ℝ) (hy : y ∈ U) : r y s = 0 := (mem_singleton_iff.mp hy).symm ▸ hz
  have hK (e : α) (he : e ≠ s) := i4_outer_compact_kernel_bound (r := r)
    (U := U) isCompact_singleton (fun _ => continuousOn_singleton _ _)
    (fun y hy => (mem_singleton_iff.mp hy).symm ▸ hinj)
    he hz' (fun y hy => (mem_singleton_iff.mp hy).symm ▸ hno) ht.2
  have hzK (y : ℝ) (hy : y ∈ U) (x : ℝ) : (x - r y s)⁻¹ = x⁻¹ := by rw [hz' y hy, sub_zero]
  have hc := i4_outer_moving_integrand_continuous hinj hz hno a w
  by_cases ha : a = s
  · subst a
    have hW : ¬ I4OuterWordZeros s w := fun hw' => hw (i4_outer_word_zeros_cons.mpr ⟨rfl, hw'⟩)
    obtain ⟨C, hC, h⟩ := i4_outer_word_bound_uniform ht.2 hzK hK hW
    refine intervalIntegrable_of_le_rpow ht.1.le ht.2 hc (K := C) ?_
    intro x hx
    rw [hz, sub_zero, abs_mul, abs_of_nonneg (inv_nonneg.mpr hx.1.le)]
    calc
      _ ≤ x⁻¹ * (C * x ^ (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left (h u hu x hx) (inv_nonneg.mpr hx.1.le)
      _ = C * x ^ (-(1 / 2) : ℝ) := by
        rw [show -(1 / 2 : ℝ) = 1 / 2 - 1 by norm_num, rpow_sub_one hx.1.ne']
        ring
  · obtain ⟨K, hK₀, h₁⟩ := hK a ha
    obtain ⟨C, _, h₂⟩ := i4_outer_word_bound_uniform_inv ht.2 hzK hK w
    refine intervalIntegrable_of_le_rpow ht.1.le ht.2 hc (K := K * C) ?_
    intro x hx
    rw [abs_mul, mul_assoc]
    exact mul_le_mul (h₁ u hu x hx) (h₂ u hu x hx) (abs_nonneg _) hK₀

theorem i4_outer_moving_word_hasDerivAt_param {r v : ℝ → α → ℝ} {s : α}
    {p q : ℝ}
    (hr : ∀ y ∈ Ioo p q, ∀ a, HasDerivAt (fun u => r u a) (v y a) y)
    (hv : ∀ a, ContinuousOn (fun u => v u a) (Ioo p q))
    (hinj : ∀ y ∈ Ioo p q, Function.Injective (r y))
    (hz : ∀ y ∈ Ioo p q, r y s = 0) (hvz : ∀ y ∈ Ioo p q, v y s = 0)
    (hno : ∀ y ∈ Ioo p q, ∀ e, r y e ∉ Ioo 0 1)
    (w : List α) {y t : ℝ} (hy : y ∈ Ioo p q) (ht : t ∈ Ioo 0 1) :
    HasDerivAt (fun z => i4OuterMovingWord r s w z t) (i4OuterMovingVariation r v s w y t) y := by
  induction w generalizing y t with
  | nil => exact hasDerivAt_const y 1
  | cons a w ih =>
    by_cases hw : I4OuterWordZeros s (a :: w)
    · rw [i4_outer_moving_variation_all_base (hvz y hy) hw t]
      exact (hasDerivAt_const y (log t ^ (a :: w).length / ((a :: w).length.factorial : ℝ)))
        |>.congr_of_eventuallyEq (Eventually.of_forall fun _ => i4_outer_word_of_zeros hw t)
    let δ := min (y - p) (q - y) / 2
    have hδ : 0 < δ := div_pos (lt_min (sub_pos.mpr hy.1) (sub_pos.mpr hy.2)) (by norm_num)
    let U := Icc (y - δ) (y + δ)
    have hU : U ⊆ Ioo p q := by
      have h₀ : δ ≤ (y - p) / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
      have h₁ : δ ≤ (q - y) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
      intro u (hu : y - δ ≤ u ∧ u ≤ y + δ)
      exact ⟨by linarith [hu.1, hy.1], by linarith [hu.2, hy.2]⟩
    obtain ⟨C, _, hC⟩ := i4_outer_moving_integrand_deriv_bound_compact (r := r) (v := v)
      (U := U) isCompact_Icc
      (fun a z hz => (hr z (hU hz) a).continuousAt.continuousWithinAt)
      (fun a => (hv a).mono hU) (fun z hz => hinj z (hU hz)) (fun z hu => hz z (hU hu))
      (fun z hu => hvz z (hU hu)) (fun z hu => hno z (hU hu)) ht.2 a w
    let G : ℝ → ℝ → ℝ := fun x z => (x - r z a)⁻¹ * i4OuterMovingWord r s w z x
    let D : ℝ → ℝ → ℝ := fun x z => i4OuterMovingIntegrandDeriv r v s a w z x
    have hmeas (z : ℝ) (hz' : z ∈ Ioo p q) :
        AEStronglyMeasurable (fun x => G x z) (volume.restrict (Ioo 0 t)) :=
      ((i4_outer_moving_integrand_continuous (hinj z hz') (hz z hz') (hno z hz') a w).mono
        (Ioo_subset_Ioo le_rfl ht.2.le)).aestronglyMeasurable measurableSet_Ioo
    have hint : IntegrableOn (fun x => G x y) (Ioo 0 t) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1.le).1
        (i4_outer_moving_integrand_intervalIntegrable (hinj y hy) (hz y hy) (hno y hy) a w hw ht)
    have hmeasD : AEStronglyMeasurable (fun x => D x y) (volume.restrict (Ioo 0 t)) :=
      ((i4_outer_moving_integrand_deriv_continuous_arg (v := v) (hinj y hy) (hz y hy) (hno y hy)
        a w).mono (Ioo_subset_Ioo le_rfl ht.2.le)).aestronglyMeasurable measurableSet_Ioo
    have hB : IntegrableOn (fun x : ℝ => C * x ^ (-(1 / 2) : ℝ)) (Ioo 0 t) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1.le).1
        ((intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1/2))).const_mul C)
    have hdom (x : ℝ) (hx : x ∈ Ioo 0 t) (z : ℝ) (_ : z ∈ Ioo p q) (hd : |z - y| < δ) :
        |D x z| ≤ C * x ^ (-(1 / 2) : ℝ) := by
      have hd' := abs_lt.mp hd
      exact hC z ⟨by linarith [hd'.1], by linarith [hd'.2]⟩ x ⟨hx.1, hx.2.le⟩
    have hderiv (x : ℝ) (hx : x ∈ Ioo 0 t) (z : ℝ) (hz' : z ∈ Ioo p q) :
        HasDerivAt (G x) (D x z) z := by
      have hx' := Ioo_subset_Ioo le_rfl ht.2.le hx
      have hx0 : x - r z a ≠ 0 := sub_ne_zero.mpr (fun h => hno z hz' a (h ▸ hx'))
      have hInv : HasDerivAt (fun u => (x - r u a)⁻¹) (v z a * ((x - r z a)⁻¹) ^ 2) z := by
        refine (((hr z hz' a).const_sub x).inv hx0).congr_deriv ?_
        simp [div_eq_mul_inv, inv_pow]
      exact hInv.mul (ih hz' hx')
    have h := (hasDerivAt_setIntegral_param measurableSet_Ioo hy hmeas hint
      hmeasD hδ hB hdom hderiv).2
    have hEq := i4_outer_integral_moving_integrand_deriv (hinj y hy) (hz y hy) (hvz y hy)
      (hno y hy) ht a w
    refine (h.congr_deriv hEq).congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
    simp only [i4OuterMovingWord, i4OuterWord, ite_eq_right hw,
      intervalIntegral.integral_of_le ht.1.le,
      integral_Ioc_eq_integral_Ioo, G]

end QED.ThreeLoopE

end
