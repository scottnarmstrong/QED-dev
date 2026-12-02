/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.CubeMellin
import QED.DimReg.Basic

/-!
# Holomorphy of bounded positive-base Mellin integrals

Uniform upper and positive lower bounds for the base give local
domination in the complex exponent by the original integrable weight.
-/

public section

open Complex Filter MeasureTheory Metric Set

namespace QED.DimReg

/-- With the base in a positive compact interval, the weighted integral
of its complex power is entire in an affine exponent. -/
theorem differentiable_integral_affine_cpow {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {r : α → ℝ} (hr : Measurable r) {g : α → ℂ} (hg : Measurable g) (hi : Integrable g μ)
    {l u : ℝ} (hl : 0 < l) (hu : 0 < u) (hb : ∀ᵐ w ∂μ, l ≤ r w ∧ r w ≤ u)
    (a b : ℂ) : Differentiable ℂ (fun z => ∫ w, g w * (r w : ℂ) ^ (a * z + b) ∂μ) := by
  intro z₀
  let R : ℝ := ‖a‖ * (‖z₀‖ + 1) + ‖b‖
  let C : ℝ := l ^ (-R) + u ^ R
  have hR : 0 ≤ R := by unfold R; positivity
  refine differentiableAt_integral_of_holomorphic (z₁ := z₀) (R := 1) one_pos
    (b := fun w => ‖g w‖ * C) (hi.norm.mul_const _) (fun z _ =>
      (hg.mul ((measurable_ofReal.comp hr).pow_const _)).aestronglyMeasurable) ?_ ?_
  · filter_upwards [hb] with w hw z hz
    rw [mem_ball, dist_eq_norm] at hz
    have H : |(a * z + b).re| ≤ R := by
      refine (abs_re_le_norm _).trans ((norm_add_le _ _).trans ?_)
      rw [norm_mul]
      unfold R
      gcongr
      linarith [norm_sub_norm_le z z₀]
    have hpos : 0 < r w := hl.trans_le hw.1
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hpos]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rcases le_or_gt 1 (r w) with hrw | hrw
    · have h₁ := Real.rpow_le_rpow_of_exponent_le hrw ((abs_le.mp H).2)
      have h₂ := Real.rpow_le_rpow hpos.le hw.2 hR
      exact h₁.trans (h₂.trans (le_add_of_nonneg_left (Real.rpow_nonneg hl.le _)))
    · have h₁ := Real.rpow_le_rpow_of_exponent_ge hpos hrw.le ((abs_le.mp H).1)
      have h₂ := Real.rpow_le_rpow_of_nonpos hl hw.1 (neg_nonpos.mpr hR)
      exact h₁.trans (h₂.trans (le_add_of_nonneg_right (Real.rpow_nonneg hu.le _)))
  · filter_upwards [hb] with w hw
    have h : Differentiable ℂ (fun z : ℂ => (r w : ℂ) ^ (a * z + b)) :=
      Differentiable.const_cpow (by fun_prop) (Or.inl (ofReal_ne_zero.mpr (hl.trans_le hw.1).ne'))
    exact ((differentiable_const (c := g w)).mul h).differentiableOn

end QED.DimReg
