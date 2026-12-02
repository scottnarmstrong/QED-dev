/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.BetaPrimeNested

/-!
# Positive scaling in one fiber of a product integral

The scale can depend measurably on the other parameters. Positivity
is required almost everywhere in the measure on those parameters.
-/

@[expose] public section

open MeasureTheory Set

namespace QED.DimReg

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ]

/-- Pullback including the Jacobian for a positive scaling of the last coordinate. -/
noncomputable def scalePositiveFiber (c : α → ℝ) (f : α × ℝ → ℂ) (z : α × ℝ) : ℂ :=
  c z.1 • f (z.1, c z.1 * z.2)

/-- Positive scaling preserves the product integral and absolute integrability. -/
theorem integral_prod_scalePositiveFiber {c : α → ℝ} (hc : Measurable c)
    (hpos : ∀ᵐ a ∂μ, 0 < c a) {f : α × ℝ → ℂ} (hm : Measurable f)
    (hf : Integrable f (μ.prod (volume.restrict (Ioi (0 : ℝ))))) :
    Integrable (scalePositiveFiber c f) (μ.prod (volume.restrict (Ioi (0 : ℝ)))) ∧
    (∫ z, f z ∂(μ.prod (volume.restrict (Ioi (0 : ℝ))))) =
      ∫ z, scalePositiveFiber c f z ∂(μ.prod (volume.restrict (Ioi (0 : ℝ)))) := by
  let g := scalePositiveFiber c f
  have hg : Measurable g := by
    unfold g scalePositiveFiber
    have hc' : Measurable (fun z : α × ℝ => c z.1) := hc.comp measurable_fst
    exact hc'.smul (hm.comp (measurable_fst.prodMk (hc'.mul measurable_snd)))
  have he (a : α) (ha : 0 < c a) :
      (∫ t in Ioi (0 : ℝ), ‖g (a, t)‖) = ∫ t in Ioi (0 : ℝ), ‖f (a, t)‖ := by
    change (∫ t in Ioi (0 : ℝ), ‖c a • f (a, c a * t)‖) = _
    simp only [norm_smul, Real.norm_of_nonneg ha.le]
    rw [integral_const_mul]
    simpa only [mul_zero, smul_eq_mul] using integral_comp_mul_left_Ioi' (fun t => ‖f (a,t)‖) 0 ha
  have hi := (integrable_prod_iff hf.aestronglyMeasurable).mp hf
  have hi' : Integrable g (μ.prod (volume.restrict (Ioi (0 : ℝ)))) := by
    refine (integrable_prod_iff hg.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · filter_upwards [hpos, hi.1] with a ha hai
      have hh := integrableOn_Ioi_comp_mul_left_iff (fun t => f (a,t)) 0 ha
      rw [mul_zero] at hh
      exact (hh.mpr hai).smul (c a)
    · apply hi.2.congr
      filter_upwards [hpos] with a ha using (he a ha).symm
  refine ⟨hi', ?_⟩
  rw [integral_prod _ hf, integral_prod _ hi']
  apply integral_congr_ae
  filter_upwards [hpos] with a ha
  change _ = ∫ t in Ioi (0 : ℝ), c a • f (a, c a * t)
  rw [integral_smul]
  symm
  simpa only [mul_zero] using integral_comp_mul_left_Ioi' (fun t => f (a,t)) 0 ha

end QED.DimReg
