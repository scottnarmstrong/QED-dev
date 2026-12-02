/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI12RHighSBadFaceJet
public import QED.ThreeLoopD.SetDMastersI12RHighSBadCoeffElementary
import QED.ThreeLoopD.SetDMastersI12RHighSBadQregJet
import QED.ThreeLoopD.SetDMastersI12RHighDeriv

/-!
# Set (d), master I₁₂: outer Taylor integral for the fixed-scale face

The analytic denominator can stay inside the integral during Taylor
differentiation. The same integrable envelope, multiplied by two,
controls the resulting one-dimensional density.
-/

public section

open Set Filter MeasureTheory Complex Metric
open scoped Topology

namespace QED.ThreeLoopD

/-- The full regular face integrand at fixed ratio. -/
@[expose] noncomputable def i12HSBadFaceOuter (ε : ℂ) (r : ℝ) : ℂ :=
  i12HSBadFaceNumKernel ε r * (1 - ε)⁻¹

private theorem i12HSBadFaceOuter_bound_inv {e : ℂ} (he : ‖e‖ < 1 / 100) :
    (1 - e ≠ 0) ∧ ‖(1 - e)⁻¹‖ ≤ 2 := by
  have hb : (1 / 2 : ℝ) ≤ ‖1 - e‖ := by
    have H := norm_sub_norm_le (1 : ℂ) e
    rw [norm_one] at H
    linarith
  have ht : 0 < ‖1 - e‖ := by linarith
  refine ⟨norm_pos_iff.mp ht, ?_⟩
  rw [norm_inv, ← one_div, div_le_iff₀ ht]
  linarith

theorem i12HSBadFaceOuter_analytic {r : ℝ} (hr : 0 < r) {e : ℂ} (he : 1 - e ≠ 0) :
    AnalyticAt ℂ (fun ε => i12HSBadFaceOuter ε r) e := by
  have ha := i12HSBad_analytic_cpow_exponent hr (e := e) analyticAt_id
  have hb := analyticAt_i12HSBadPhiSub hr e
  have hc := i12HSBadFaceMomentEntire_analytic r e
  have hd : AnalyticAt ℂ (fun ε : ℂ => 1 - ε) e := by fun_prop
  unfold i12HSBadFaceOuter i12HSBadFaceNumKernel
  exact ((ha.mul hb).mul hc).mul (hd.inv he)

/-- The face coefficient can be computed by integrating the pointwise coefficient. -/
theorem i12HSBadFace_outer_jet (n : ℕ) :
    IntegrableOn (fun r => i12HSBadCoeff (fun e => i12HSBadFaceOuter e r) n) (Ioi 0) ∧
      i12HSBadCoeff i12HSBadFaceHol n =
        ∫ r in Ioi (0 : ℝ), i12HSBadCoeff (fun e => i12HSBadFaceOuter e r) n := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  have hi : Integrable (fun r => 2 * i12HSBadFaceNumBound r) μ :=
    integrableOn_i12HSBadFaceNumBound.const_mul 2
  have hm (e : ℂ) : AEStronglyMeasurable (i12HSBadFaceOuter e) μ :=
    (measurable_i12HSBadFaceNumKernel e).aestronglyMeasurable.mul_const _
  have hb : ∀ᵐ r ∂μ, ∀ e ∈ ball (0 : ℂ) (1 / 100),
      ‖i12HSBadFaceOuter e r‖ ≤ 2 * i12HSBadFaceNumBound r := by
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun r hr e he => ?_
    have he' : ‖e‖ < 1 / 100 := by simpa using he
    have hK := norm_i12HSBadFaceNumKernel_le he' (mem_Ioi.mp hr)
    rw [i12HSBadFaceOuter, norm_mul, mul_comm 2]
    exact mul_le_mul hK (i12HSBadFaceOuter_bound_inv he').2
      (norm_nonneg _) ((norm_nonneg _).trans hK)
  have hd : ∀ᵐ r ∂μ, DifferentiableOn ℂ (fun e => i12HSBadFaceOuter e r) (ball 0 (1 / 100)) := by
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun r hr e he => ?_
    have he' : ‖e‖ < 1 / 100 := by simpa using he
    exact (i12HSBadFaceOuter_analytic (mem_Ioi.mp hr)
      (i12HSBadFaceOuter_bound_inv he').1).differentiableAt.differentiableWithinAt
  have H := i12_iteratedDeriv_integral_center (z₁ := 0) n (R := 1 / 100)
    (by norm_num) hi (fun e _ => hm e) hb hd
  have hFace : i12HSBadFaceHol = fun e => ∫ r, i12HSBadFaceOuter e r ∂μ := by
    funext ε
    simp only [i12HSBadFaceHol, i12HSBadFaceNum, i12HSBadFaceOuter, integral_mul_const,
      div_eq_mul_inv, μ]
  unfold i12HSBadCoeff
  refine ⟨H.1.div_const _, ?_⟩
  rw [hFace, H.2, integral_div]

end QED.ThreeLoopD
