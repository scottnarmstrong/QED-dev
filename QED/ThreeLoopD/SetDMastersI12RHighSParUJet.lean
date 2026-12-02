/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI12RHighSParUExact
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import QED.ThreeLoopD.SetDMastersI12RHighPt
import QED.ThreeLoopD.SetDMastersI12RHighSGood

/-!
# Set (d), master `I₁₂`: Taylor coefficients of the exact `U` kernel

The bound on the logarithm in `QED/ThreeLoopD/SetDMastersI12RHighSParU.lean`
gives a beta majorant locally in the complex parameter. The resulting derivatives
of `QED.ThreeLoopD.i12HSUParam` are exactly the integrals defining `i12HSU`.
-/

public section

open Set Filter Topology MeasureTheory Metric Complex

namespace QED.ThreeLoopD

private noncomputable def i12HSUIntegrand (w : ℝ) (ε : ℂ) (v : ℝ) : ℂ :=
  (((1 + w * v : ℝ) : ℂ) ^ 2)⁻¹ * exp ((i12HSUL w v : ℂ) * ε)

private noncomputable def i12HSUMajorant (w v : ℝ) : ℝ :=
  Real.exp ((2 * Real.log (1 + w) + Real.log (1 + 2 * w)) / 4) *
    (v ^ (-(1 / 4) : ℝ) * (1 - v) ^ (-(1 / 4) : ℝ))

private theorem integrableOn_i12HSUMajorant (w : ℝ) :
    IntegrableOn (i12HSUMajorant w) (Ioo 0 1) := by
  have hB : IntegrableOn (fun v : ℝ => v ^ (-(1 / 4) : ℝ) * (1 - v) ^ (-(1 / 4) : ℝ))
      (Ioo 0 1) := by
    have H := (i12HS_beta_unit (p := -(1 / 4)) (q := -(1 / 4)) (by norm_num) (by norm_num)).1
    have hi : IntegrableOn (fun v : ℝ => ‖(v : ℂ) ^ (-(1 / 4) : ℂ) *
        ((1 - v : ℝ) : ℂ) ^ (-(1 / 4) : ℂ)‖) (Ioo 0 1) := H.norm
    refine hi.congr_fun ?_ measurableSet_Ioo
    intro v hv
    dsimp only
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hv.1,
      norm_cpow_eq_rpow_re_of_pos (sub_pos.mpr hv.2)]
    norm_num
  exact hB.const_mul _

private theorem norm_i12HSUIntegrand_le {w v : ℝ} (hw : 0 ≤ w) (hv : v ∈ Ioo (0 : ℝ) 1)
    {ε : ℂ} (hε : ‖ε‖ < 1 / 4) :
    ‖i12HSUIntegrand w ε v‖ ≤ i12HSUMajorant w v := by
  have h₁ : 1 ≤ 1 + w * v := by linarith [mul_nonneg hw hv.1.le]
  have hV : 0 < 1 - v := sub_pos.mpr hv.2
  have hC := i12HSU_C_nonneg hw
  have hL : i12HSUL w v * ε.re ≤
      (2 * Real.log (1 + w) + Real.log (1 + 2 * w) +
        |Real.log v| + |Real.log (1 - v)|) / 4 := by
    calc
      _ ≤ |i12HSUL w v * ε.re| := le_abs_self _
      _ = |i12HSUL w v| * |ε.re| := abs_mul _ _
      _ ≤ (2 * Real.log (1 + w) + Real.log (1 + 2 * w) +
          |Real.log v| + |Real.log (1 - v)|) * (1 / 4) :=
        mul_le_mul (abs_i12HSUL_le hw hv) ((abs_re_le_norm _).trans hε.le)
          (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hE := Real.exp_le_exp.mpr hL
  rw [abs_of_nonpos (Real.log_nonpos hv.1.le hv.2.le),
    abs_of_nonpos (Real.log_nonpos hV.le (by linarith [hv.1])),
    show (2 * Real.log (1 + w) + Real.log (1 + 2 * w) + -Real.log v +
      -Real.log (1 - v)) / 4 = (2 * Real.log (1 + w) + Real.log (1 + 2 * w)) / 4 +
        (Real.log v * (-(1 / 4)) + Real.log (1 - v) * (-(1 / 4))) by ring,
    Real.exp_add, Real.exp_add, ← Real.rpow_def_of_pos hv.1,
    ← Real.rpow_def_of_pos hV] at hE
  have hP : ((1 + w * v) ^ 2)⁻¹ ≤ 1 := by
    exact inv_le_one_of_one_le₀ (one_le_pow₀ h₁)
  unfold i12HSUIntegrand
  rw [norm_mul, norm_inv, norm_pow, norm_real, Real.norm_of_nonneg (zero_le_one.trans h₁),
    norm_exp]
  simp only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
  exact (mul_le_of_le_one_left (Real.exp_nonneg _) hP).trans hE

private theorem i12HSUIntegrand_measurable (w : ℝ) (ε : ℂ) :
    Measurable (i12HSUIntegrand w ε) := by
  unfold i12HSUIntegrand i12HSUL
  fun_prop

private theorem i12HSUIntegrand_diff (w v : ℝ) :
    Differentiable ℂ (fun ε => i12HSUIntegrand w ε v) := by
  unfold i12HSUIntegrand
  fun_prop

private theorem i12HSUIntegrand_dominated {w : ℝ} (hw : 0 ≤ w) :
    ∀ᵐ v ∂volume.restrict (Ioo (0 : ℝ) 1),
      ∀ ε ∈ ball (0 : ℂ) (1 / 4), ‖i12HSUIntegrand w ε v‖ ≤ i12HSUMajorant w v := by
  refine ae_restrict_of_forall_mem measurableSet_Ioo fun v hv ε hε => ?_
  exact norm_i12HSUIntegrand_le hw hv (by simpa only [mem_ball, dist_zero_right] using hε)

/-- The normalized `U` kernel is analytic at the expansion point. -/
theorem analyticAt_i12HSUParam {w : ℝ} (hw : 0 ≤ w) :
    AnalyticAt ℂ (fun ε => i12HSUParam ε w) 0 := by
  have h := i12_deriv_integral_eventuallyEq (z₁ := 0)
    (F := i12HSUIntegrand w) (by norm_num : (0 : ℝ) < 1 / 4) (integrableOn_i12HSUMajorant w)
    (fun ε _ => (i12HSUIntegrand_measurable w ε).aestronglyMeasurable)
    (i12HSUIntegrand_dominated hw)
    (Filter.Eventually.of_forall fun v => (i12HSUIntegrand_diff w v).differentiableOn)
  have hA : AnalyticAt ℂ (fun ε => ∫ v in Ioo (0 : ℝ) 1, i12HSUIntegrand w ε v) 0 :=
    DifferentiableOn.analyticAt
      (fun ε hε => (h ε hε).2.differentiableAt.differentiableWithinAt)
      (isOpen_ball.mem_nhds (mem_ball_self (by norm_num : (0 : ℝ) < 1 / 4 / 2)))
  change AnalyticAt ℂ (fun ε => ((1 + w : ℝ) : ℂ)⁻¹ *
    ∫ v in Ioo (0 : ℝ) 1, i12HSUIntegrand w ε v) 0
  exact analyticAt_const.mul hA

/-- The order-`n` derivative of `U` is `n!` times the logarithmic moment. -/
theorem iteratedDeriv_i12HSUParam {w : ℝ} (hw : 0 ≤ w) (n : ℕ) :
    iteratedDeriv n (fun ε => i12HSUParam ε w) 0 =
      (n.factorial : ℂ) * (i12HSU n w : ℂ) := by
  have h := i12_iteratedDeriv_integral_center (z₁ := 0) n
    (F := i12HSUIntegrand w) (by norm_num : (0 : ℝ) < 1 / 4) (integrableOn_i12HSUMajorant w)
    (fun ε _ => (i12HSUIntegrand_measurable w ε).aestronglyMeasurable)
    (i12HSUIntegrand_dominated hw)
    (Filter.Eventually.of_forall fun v => (i12HSUIntegrand_diff w v).differentiableOn)
  unfold i12HSUParam
  change iteratedDeriv n (fun ε => ((1 + w : ℝ) : ℂ)⁻¹ *
    ∫ v in Ioo (0 : ℝ) 1, i12HSUIntegrand w ε v) 0 = _
  rw [iteratedDeriv_const_mul_field, h.2]
  simp_rw [i12HSUIntegrand, i12_iteratedDeriv_exp_zero]
  have hfac : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have he : ∀ v : ℝ, (((1 + w * v : ℝ) : ℂ) ^ 2)⁻¹ * (i12HSUL w v : ℂ) ^ n =
      (n.factorial : ℂ) * (((((1 + w * v) ^ 2)⁻¹ *
        (i12HSUL w v ^ n / n.factorial) : ℝ) : ℂ)) := by
    intro v
    push_cast
    field_simp [hfac]
  simp_rw [he]
  rw [integral_const_mul, integral_complex_ofReal, i12HSU]
  push_cast
  ring

end QED.ThreeLoopD
