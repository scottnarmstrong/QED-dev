/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI3FAnalytic
import QED.ThreeLoopD.SetDMastersI12RFirst

/-!
# Differentiation of the dotted I₃ integral

The holomorphic integral bound gives differentiation under the integral sign.
The normalized Gamma factor has zero derivative at the origin.
-/

public section

open Complex MeasureTheory Metric Set QED.ThreeLoopD

namespace QED.ThreeLoopE

/-- The logarithm-weighted integrand obtained by differentiating at zero. -/
@[expose] noncomputable def i3eLogWeight (z : ℝ × ℝ × ℝ × ℝ × ℝ) : ℝ :=
  (2 * Real.log (z.1 * (1 - z.1) * (z.2.1 * (1 - z.2.1))) +
    Real.log z.2.2.2.2 + 4 * Real.log (1 + z.2.2.2.2) -
    3 * Real.log (i3FPoly z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)) /
    ((1 + z.2.2.2.2) * i3FPoly z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)

private theorem hasDerivAt_i3e_exp_cpow {a : ℝ} (ha : 0 < a) (b c : ℂ) :
    HasDerivAt (fun ε : ℂ => (a : ℂ) ^ (b * ε + c))
      ((a : ℂ) ^ c * ((Real.log a : ℂ) * b)) 0 := by
  have ha' : (a : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha.ne'
  simp only [cpow_def_of_ne_zero ha', ← ofReal_log ha.le]
  have h := ((hasDerivAt_id (0 : ℂ)).const_mul b).add_const c
  simpa only [id_eq, mul_zero, zero_add, mul_one] using (h.const_mul (Real.log a : ℂ)).cexp

private theorem i3eIntegrand_deriv {z : ℝ × ℝ × ℝ × ℝ × ℝ} (hz : z ∈ i3FDom) :
    deriv (fun ε => i3FIntegrand ε z) 0 = (i3eLogWeight z : ℂ) := by
  obtain ⟨hx, hs, hu, hv, ht⟩ := hz
  have ht0 : (0 : ℝ) < z.2.2.2.2 := ht
  have hc : 0 < z.1 * (1 - z.1) * (z.2.1 * (1 - z.2.1)) :=
    mul_pos (mul_pos hx.1 (sub_pos.mpr hx.2)) (mul_pos hs.1 (sub_pos.mpr hs.2))
  have hT : (0 : ℝ) < 1 + z.2.2.2.2 := by positivity
  have hN := i3FPoly_pos (u := z.2.2.1) (v := z.2.2.2.1) hx hs ht0
  have h₁ := hasDerivAt_i3e_exp_cpow hc 2 0
  have h₂ := hasDerivAt_i3e_exp_cpow ht0 1 0
  have h₃ := hasDerivAt_i3e_exp_cpow hT 4 (-1)
  have h₄ := hasDerivAt_i3e_exp_cpow hN (-3) (-1)
  have h := (((h₁.mul h₂).mul h₃).mul h₄).deriv
  unfold i3FIntegrand i3eLogWeight
  have he (ε : ℂ) : -1 - 3 * ε = -3 * ε + -1 := by ring
  simp only [sub_eq_add_neg, one_mul, add_zero] at h
  conv_lhs => arg 1; ext ε; rw [he, sub_eq_add_neg]
  refine h.trans ?_
  simp only [Pi.mul_apply, mul_zero, zero_add, cpow_zero, cpow_neg, cpow_one, one_mul, mul_one]
  push_cast
  rw [div_eq_mul_inv, mul_inv]
  ring_nf

private theorem i3eLogWeight_integral :
    IntegrableOn i3eLogWeight i3FDom ∧
      deriv i3FInt 0 = ∫ z in i3FDom, (i3eLogWeight z : ℂ) := by
  have hS : MeasurableSet i3FDom :=
    measurableSet_Ioo.prod (measurableSet_Ioo.prod (measurableSet_Ioo.prod
      (measurableSet_Ioo.prod measurableSet_Ioi)))
  have hb : ∀ᵐ z ∂volume.restrict i3FDom,
      ∀ ε ∈ ball (0 : ℂ) (1 / 20), ‖i3FIntegrand ε z‖ ≤ i3FMaj z :=
    ae_restrict_of_forall_mem hS fun z hz ε hε =>
      norm_i3FIntegrand_le (by simpa only [mem_ball, dist_zero_right] using hε) hz
  have hd : ∀ᵐ z ∂volume.restrict i3FDom,
      DifferentiableOn ℂ (fun ε => i3FIntegrand ε z) (ball 0 (1 / 20)) :=
    ae_restrict_of_forall_mem hS fun z hz ε _ =>
      (differentiableAt_i3FIntegrand hz ε).differentiableWithinAt
  obtain ⟨hi, h⟩ := i12_hasDerivAt_integral_of_holomorphic (by norm_num : (0 : ℝ) < 1 / 20)
    integrable_i3FMaj (fun ε _ => (measurable_i3FIntegrand ε).aestronglyMeasurable) hb hd
  have he := ae_restrict_of_forall_mem (μ := volume) hS fun _ hz => i3eIntegrand_deriv hz
  refine ⟨?_, ?_⟩
  · exact (hi.congr he).re
  · rw [show i3FInt = fun ε => ∫ z in i3FDom, i3FIntegrand ε z from funext i3FInt_eq, h.deriv]
    exact integral_congr_ae he

/-- The logarithmic weight is integrable over the parameter domain. -/
theorem integrableOn_i3eLogWeight : IntegrableOn i3eLogWeight i3FDom :=
  i3eLogWeight_integral.1

/-- The derivative of the parametric integral is the integral of the logarithmic weight. -/
theorem deriv_i3FInt_zero_eq_integral :
    deriv i3FInt 0 = ∫ z in i3FDom, (i3eLogWeight z : ℂ) :=
  i3eLogWeight_integral.2

/-- The normalized Gamma factor contributes only its constant term to the first derivative. -/
theorem deriv_setDI3F_zero_eq_half : deriv setDI3F 0 = deriv i3FInt 0 / 2 := by
  have hG := (differentiableAt_Gamma_of_re_pos (s := 1) (by simp)).hasDerivAt
  have h₁ := ((hasDerivAt_id (0 : ℂ)).const_mul 3).const_add 1
  have h₂ := (hasDerivAt_id (0 : ℂ)).const_add 1
  have h₃ : HasDerivAt (fun ε : ℂ => Gamma (1 + 3 * ε)) (deriv Gamma 1 * 3) 0 := by
    simpa only [id_eq, mul_zero, add_zero, mul_one, Function.comp_def] using
      (show HasDerivAt Gamma (deriv Gamma 1) ((fun x : ℂ => 1 + 3 * x) 0) by
        simpa using hG).comp 0 (by simpa only [id_eq, mul_one] using h₁)
  have h₄ : HasDerivAt (fun ε : ℂ => Gamma (1 + ε)) (deriv Gamma 1) 0 := by
    simpa only [id_eq, add_zero, mul_one, Function.comp_def] using
      (show HasDerivAt Gamma (deriv Gamma 1) ((fun x : ℂ => 1 + x) 0) by
        simpa using hG).comp 0 h₂
  have hq := h₃.div ((h₄.pow 3).const_mul 2) (by norm_num)
  have hi := (differentiableAt_i3FInt (ε₀ := 0) (by norm_num)).hasDerivAt
  have hh := (hq.mul hi).deriv
  change deriv setDI3F 0 = _ at hh
  rw [hh]
  simp only [Pi.pow_apply, Pi.div_apply, mul_zero, add_zero, Gamma_one, one_pow, mul_one]
  ring

end QED.ThreeLoopE
