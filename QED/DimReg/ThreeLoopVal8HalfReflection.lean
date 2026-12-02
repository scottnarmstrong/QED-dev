/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Reflection in one coordinate of an open unit cube

The reflection (x\mapsto 1-x) identifies the upper and lower halves.
Rescaling the lower half gives an integral over the full interval
with the reflected symmetric density evaluated at (x/2).
-/

@[expose] public section

open MeasureTheory Set

namespace QED.DimReg

private theorem i12Integral_halfScale_fiber {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) :
    (∫ x in Ioo (0 : ℝ) 1, g (x / 2)) = (2 : ℝ) • ∫ x in Ioo (0 : ℝ) (1 / 2), g x := by
  rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  simp only [div_eq_mul_inv, mul_comm _ ((2 : ℝ)⁻¹)]
  rw [intervalIntegral.integral_comp_mul_left g (by norm_num : (2 : ℝ)⁻¹ ≠ 0)]
  norm_num

private theorem i12Integral_halfReflect_fiber {g : ℝ → ℂ}
    (hi : IntegrableOn g (Ioo (0 : ℝ) 1)) (h : ∀ x : ℝ, g (1 - x) = g x) :
    (∫ x in Ioo (0 : ℝ) 1, g x) = (2 : ℝ) • ∫ x in Ioo (0 : ℝ) (1 / 2), g x := by
  have hi₀ : IntegrableOn g (Ioo (0 : ℝ) (1 / 2)) :=
    hi.mono_set (Ioo_subset_Ioo_right (by norm_num))
  have hi₁ : IntegrableOn g (Ioo (1 / 2 : ℝ) 1) :=
    hi.mono_set (Ioo_subset_Ioo_left (by norm_num))
  have h₀ := (intervalIntegrable_iff_integrableOn_Ioo_of_le
    (by norm_num : (0 : ℝ) ≤ 1 / 2)).mpr hi₀
  have h₁ := (intervalIntegrable_iff_integrableOn_Ioo_of_le
    (by norm_num : (1 / 2 : ℝ) ≤ 1)).mpr hi₁
  rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ← intervalIntegral.integral_add_adjacent_intervals h₀ h₁]
  have hs := intervalIntegral.integral_comp_sub_left g (a := (1 / 2 : ℝ)) (b := 1) 1
  simp only [h, sub_self, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hs
  rw [hs, two_smul]

/-- Reflection symmetry in the first variable allows replacement by half its value
without a factor in the integral. The scaled density is absolutely integrable. -/
theorem integral_prod_i12HalfReflection {α : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ]
    {f : ℝ × α → ℂ} (hm : Measurable f)
    (hi : Integrable f ((volume.restrict (Ioo (0 : ℝ) 1)).prod μ))
    (hSym : ∀ (x : ℝ) (a : α), f (1 - x,a) = f (x,a)) :
    Integrable (fun z => f (z.1 / 2,z.2)) ((volume.restrict (Ioo (0 : ℝ) 1)).prod μ) ∧
      (∫ z, f z ∂((volume.restrict (Ioo (0 : ℝ) 1)).prod μ)) =
        ∫ z, f (z.1 / 2,z.2) ∂((volume.restrict (Ioo (0 : ℝ) 1)).prod μ) := by
  let ν := volume.restrict (Ioo (0 : ℝ) 1)
  let νh := volume.restrict (Ioo (0 : ℝ) (1 / 2))
  let g (z : ℝ × α) := f (z.1 / 2,z.2)
  have hg : Measurable g := hm.comp ((measurable_fst.div_const _).prodMk measurable_snd)
  have hh : Integrable f (νh.prod μ) := hi.mono_measure
    (Measure.prod_mono (Measure.restrict_mono (Ioo_subset_Ioo_right (by norm_num)) le_rfl) le_rfl)
  have htest := (integrable_prod_iff' hh.aestronglyMeasurable).mp hh
  have hI : Integrable g (ν.prod μ) := by
    refine (integrable_prod_iff' hg.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · filter_upwards [htest.1] with a ha
      have haI := (intervalIntegrable_iff_integrableOn_Ioo_of_le
        (by norm_num : (0 : ℝ) ≤ 1 / 2)).mpr ha
      have h := haI.comp_mul_left (c := (1 / 2 : ℝ))
      rw [show (0 : ℝ) / (1 / 2) = 0 by norm_num, div_self (by norm_num : (1 / 2 : ℝ) ≠ 0)] at h
      have h' := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp h
      change IntegrableOn (fun x : ℝ => f (x / 2,a)) (Ioo 0 1)
      simpa only [g, div_eq_mul_inv, one_div, one_mul, mul_comm ((2 : ℝ)⁻¹)] using h'
    · apply (htest.2.const_mul 2 : Integrable _ μ).congr
      filter_upwards with a
      exact (i12Integral_halfScale_fiber (fun x => ‖f (x,a)‖)).symm
  refine ⟨hI, ?_⟩
  rw [integral_prod_symm _ hi, integral_prod_symm _ hI]
  refine integral_congr_ae ?_
  filter_upwards [hi.prod_left_ae] with a ha
  exact (i12Integral_halfReflect_fiber ha (fun x => hSym x a)).trans
    (i12Integral_halfScale_fiber (fun x => f (x,a))).symm

end QED.DimReg
