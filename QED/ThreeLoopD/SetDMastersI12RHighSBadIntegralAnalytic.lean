/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import QED.ThreeLoopD.SetDMastersI9KValM
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Set (d), master I₁₂: analytic integration of the subtracted kernels

Entire measurable fibres give a measurable derivative chain by taking
a sequence of difference quotients. The dominated Cauchy estimates
then apply to the integral and all of its Taylor coefficients.
-/

public section

open Set Filter MeasureTheory Complex
open scoped Topology

namespace QED.ThreeLoopD

private theorem i12HSBad_derivative_measurable {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {D : ℕ → ℂ → α → ℂ}
    (hd : ∀ᵐ p ∂μ, ∀ n ε, HasDerivAt (fun e => D n e p) (D (n + 1) ε p) ε)
    (hm : ∀ ε, AEStronglyMeasurable (D 0 ε) μ) :
    ∀ n ε, AEStronglyMeasurable (D n ε) μ := by
  intro n
  induction n with
  | zero => exact hm
  | succ n ih =>
    intro ε
    let h : ℕ → ℂ := fun j => 1 / ((j : ℂ) + 1)
    have hL : Tendsto h atTop (𝓝[≠] (0 : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat, ?_⟩
      exact Eventually.of_forall fun j => by
        change h j ≠ 0
        unfold h
        have hn : (0 : ℂ) ≠ (j : ℂ) + 1 := by
          exact_mod_cast (show (0 : ℕ) ≠ j + 1 by omega)
        exact one_div_ne_zero hn.symm
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun j p => (h j)⁻¹ * (D n (ε + h j) p - D n ε p))
      (fun j => ((ih _).sub (ih _)).const_mul _) ?_
    filter_upwards [hd] with p hp
    simpa only [smul_eq_mul, Function.comp_def] using (hp n ε).tendsto_slope_zero.comp hL

/-- Integrating entire fibres under one uniform bound gives an analytic integral and its jets. -/
theorem i12HSBad_analytic_integral_and_derivs
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {F : ℂ → α → ℂ}
    {b : α → ℝ} {R : ℝ} (hR : 0 < R)
    (ha : ∀ᵐ p ∂μ, ∀ e, AnalyticAt ℂ (fun ε => F ε p) e)
    (hm : ∀ ε, AEStronglyMeasurable (F ε) μ)
    (hb : ∀ᵐ p ∂μ, ∀ ε : ℂ, ‖ε‖ < R → ‖F ε p‖ ≤ b p)
    (hi : Integrable b μ) :
    AnalyticAt ℂ (fun ε => ∫ p, F ε p ∂μ) 0 ∧
      ∀ n : ℕ, iteratedDeriv n (fun ε => ∫ p, F ε p ∂μ) 0 =
        ∫ p, iteratedDeriv n (fun ε => F ε p) 0 ∂μ := by
  let D : ℕ → ℂ → α → ℂ := fun n e p => iteratedDeriv n (fun ε => F ε p) e
  have hd : ∀ᵐ p ∂μ, ∀ n ε, HasDerivAt (fun e => D n e p) (D (n + 1) ε p) ε := by
    filter_upwards [ha] with p hp
    intro n e
    have hc : ContDiff ℂ (n + 1 : ℕ) (fun ε => F ε p) :=
      contDiff_iff_contDiffAt.2 (fun z => (hp z).contDiffAt)
    simpa only [D, iteratedDeriv_succ] using (hc.differentiable_iteratedDeriv' n e).hasDerivAt
  have hm₀ : ∀ ε, AEStronglyMeasurable (D 0 ε) μ := hm
  have hm' := i12HSBad_derivative_measurable hd hm₀
  refine ⟨?_, ?_⟩
  · have h := analyticOnNhd_integral_of_chain (ρ := R / 2) (by linarith) hd hb hi hm'
      0 (Metric.mem_ball_self (by linarith))
    exact h
  · intro n
    let ρ := R / (2 * ((n : ℝ) + 1))
    have hρ : 0 < ρ := by dsimp [ρ]; positivity
    have hδ : ‖(0 : ℂ)‖ < R - (n : ℝ) * ρ := by
      rw [norm_zero, sub_pos]
      dsimp [ρ]
      rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
      nlinarith
    exact iteratedDeriv_integral_of_chain hρ hd hb hi hm' n 0 hδ

end QED.ThreeLoopD
