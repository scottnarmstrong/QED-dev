/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI12Def
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Set (d), master `I₁₂`: using the symmetric parameter `c=ρh(ρ)`

A function of `c=y(1-y)` has equal integrals in the two halves of the unit
interval. Rescaling the first half by `ρ=2y` gives the same integral with
`c=ρh(ρ)`. The identity also applies to the norm, giving an integrability
transfer when the other coordinates are integrated.
-/

public section

open Set Filter MeasureTheory

namespace QED.ThreeLoopD

/-- Symmetry of the quadratic parameter on a single fibre. -/
theorem i12HS_symmetrize_c_fibre {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hi : IntegrableOn (fun y => f (y * (1 - y))) (Ioo 0 1)) :
    IntegrableOn (fun ρ => f (ρ * i12H ρ)) (Ioo 0 1) ∧
    (∫ y in Ioo (0 : ℝ) 1, f (y * (1 - y))) = ∫ ρ in Ioo (0 : ℝ) 1, f (ρ * i12H ρ) := by
  let F : ℝ → E := fun y => f (y * (1 - y))
  have hs : ∀ y : ℝ, F (1 - y) = F y := fun y => by dsimp [F]; congr 1; ring
  have he : ∀ x : ℝ, F ((1 / 2) * x) = f (x * i12H x) := fun x => by
    dsimp [F, i12H]
    congr 1
    ring
  have hi' : IntervalIntegrable F volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 hi
  have hh : (1 / 2 : ℝ) ∈ uIcc (0 : ℝ) 1 := by rw [uIcc_of_le zero_le_one]; norm_num
  have hl := hi'.mono_set (uIcc_subset_uIcc_left hh)
  have hr := hi'.mono_set (uIcc_subset_uIcc_right hh)
  have hsc : IntervalIntegrable (fun x : ℝ => F ((1 / 2) * x)) volume 0 1 := by
    have H := hl.comp_mul_left (c := 1 / 2)
    norm_num at H
    exact H
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1
    (by simpa only [he] using hsc), ?_⟩
  have hsymm : (∫ y in (0 : ℝ)..(1 / 2), F y) = ∫ y in (1 / 2 : ℝ)..1, F y := by
    have h := intervalIntegral.integral_comp_sub_left F 1 (a := 0) (b := 1 / 2)
    simpa only [hs, sub_zero, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num] using h
  have hscale : (∫ x in (0 : ℝ)..1, F ((1 / 2) * x)) = (2 : ℝ) • ∫ y in (0 : ℝ)..(1 / 2), F y := by
    rw [intervalIntegral.integral_comp_mul_left F (by norm_num : (1 / 2 : ℝ) ≠ 0)]
    norm_num
  have H : (∫ y in (0 : ℝ)..1, F y) = ∫ x in (0 : ℝ)..1, F ((1 / 2) * x) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hl hr, ← hsymm, hscale, two_smul]
  simpa only [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo, F, he]
    using H

/-- Symmetry of the quadratic parameter, with the other two coordinates integrated. -/
theorem i12HS_symmetrize_c {D : Set (ℝ × ℝ)} {f : ℝ × ℝ × ℝ → ℂ}
    (hf : Measurable f)
    (hi : IntegrableOn (fun p => f (p.1 * (1 - p.1), p.2)) (Ioo 0 1 ×ˢ D)) :
    IntegrableOn (fun p => f (p.1 * i12H p.1, p.2)) (Ioo 0 1 ×ˢ D) ∧
    (∫ p in Ioo (0 : ℝ) 1 ×ˢ D, f (p.1 * (1 - p.1), p.2)) =
      ∫ p in Ioo (0 : ℝ) 1 ×ˢ D, f (p.1 * i12H p.1, p.2) := by
  let μ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  let ν : Measure (ℝ × ℝ) := volume.restrict D
  let F : ℝ × ℝ × ℝ → ℂ := fun p => f (p.1 * (1 - p.1), p.2)
  let G : ℝ × ℝ × ℝ → ℂ := fun p => f (p.1 * i12H p.1, p.2)
  have hm : μ.prod ν = volume.restrict (Ioo (0 : ℝ) 1 ×ˢ D) := by
    dsimp [μ, ν]
    rw [Measure.prod_restrict]
    rfl
  have hF : Integrable F (μ.prod ν) := hm.symm ▸ hi
  have hGm : Measurable G := by
    apply hf.comp
    unfold i12H
    fun_prop
  have hG : Integrable G (μ.prod ν) := by
    refine (integrable_prod_iff' hGm.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · filter_upwards [hF.prod_left_ae] with q hq
      exact (i12HS_symmetrize_c_fibre (f := fun c => f (c, q)) hq).1
    · refine hF.integral_norm_prod_right.congr ?_
      filter_upwards [hF.prod_left_ae] with q hq
      exact (i12HS_symmetrize_c_fibre (f := fun c => ‖f (c, q)‖) hq.norm).2
  refine ⟨?_, ?_⟩
  · change Integrable G (volume.restrict (Ioo (0 : ℝ) 1 ×ˢ D))
    rwa [← hm]
  · change (∫ p, F p ∂volume.restrict (Ioo (0 : ℝ) 1 ×ˢ D)) =
      ∫ p, G p ∂volume.restrict (Ioo (0 : ℝ) 1 ×ˢ D)
    rw [← hm, integral_prod_symm F hF, integral_prod_symm G hG]
    apply integral_congr_ae
    filter_upwards [hF.prod_left_ae] with q hq
    exact (i12HS_symmetrize_c_fibre (f := fun c => f (c, q)) hq).2

end QED.ThreeLoopD
