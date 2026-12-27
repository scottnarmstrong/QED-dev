/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The Laplace transform of an integrable density

For an integrable density `D` on a measure space and a measurable function `b` that is positive
almost everywhere, the function `T ↦ ∫ exp (-(T * b a)) * D a` is
* continuous on `[0, ∞)` (`continuousOn_laplace`);
* real-analytic at every `T > 0` (`analyticOnNhd_laplace`), as the restriction of a function that
  is differentiable in the half plane `0 < re z` (`differentiableOn_laplace`);
* convergent to `0` for `T → ∞` (`tendsto_laplace`).
-/

public section

open MeasureTheory Filter Topology Set

namespace QED.FourLoop.SetThree.Num

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {b D : α → ℝ}

private theorem exp_le_one {T x : ℝ} (hT : 0 ≤ T) (hx : 0 < x) : Real.exp (-(T * x)) ≤ 1 :=
  Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hT hx.le))

private theorem aesm_exp (hb : Measurable b) (T : ℝ) :
    AEStronglyMeasurable (fun a => Real.exp (-(T * b a))) μ :=
  (by fun_prop : Measurable fun a => Real.exp (-(T * b a))).aestronglyMeasurable

theorem integrable_laplace (hb : Measurable b) (h0 : ∀ᵐ a ∂μ, 0 < b a) (hD : Integrable D μ)
    {T : ℝ} (hT : 0 ≤ T) : Integrable (fun a => Real.exp (-(T * b a)) * D a) μ := by
  refine hD.norm.mono' ((aesm_exp hb T).mul hD.1) (h0.mono fun a ha => ?_)
  rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_of_le_one_left (norm_nonneg _) (exp_le_one hT ha)

theorem continuousOn_laplace (hb : Measurable b) (h0 : ∀ᵐ a ∂μ, 0 < b a) (hD : Integrable D μ) :
    ContinuousOn (fun T : ℝ => ∫ a, Real.exp (-(T * b a)) * D a ∂μ) (Ici 0) := fun T _ => by
  refine continuousWithinAt_of_dominated (bound := fun a => ‖D a‖)
    (.of_forall fun S => (aesm_exp hb S).mul hD.1) ?_ hD.norm
    (.of_forall fun a => by fun_prop)
  filter_upwards [self_mem_nhdsWithin] with S hS
  filter_upwards [h0] with a ha
  rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_of_le_one_left (norm_nonneg _) (exp_le_one hS ha)

theorem tendsto_laplace (hb : Measurable b) (h0 : ∀ᵐ a ∂μ, 0 < b a) (hD : Integrable D μ) :
    Tendsto (fun T : ℝ => ∫ a, Real.exp (-(T * b a)) * D a ∂μ) atTop (𝓝 0) := by
  have h := tendsto_integral_filter_of_dominated_convergence (μ := μ) (l := atTop)
    (F := fun (T : ℝ) a => Real.exp (-(T * b a)) * D a) (f := fun _ => 0) (fun a => ‖D a‖)
    (.of_forall fun S => (aesm_exp hb S).mul hD.1) ?_ hD.norm ?_
  · simpa using h
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with S hS
    filter_upwards [h0] with a ha
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_of_le_one_left (norm_nonneg _) (exp_le_one hS ha)
  · filter_upwards [h0] with a ha
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.atTop_mul_const ha)).mul_const (D a)

/-- The transform extends to a function that is differentiable in the half plane `0 < re z`. -/
theorem differentiableOn_laplace (hb : Measurable b) (h0 : ∀ᵐ a ∂μ, 0 < b a)
    (hD : Integrable D μ) :
    DifferentiableOn ℂ (fun z : ℂ => ∫ a, Complex.exp (-(z * b a)) * D a ∂μ) {z | 0 < z.re} := by
  intro z hz
  have hz : 0 < z.re := hz
  have hc : AEStronglyMeasurable (fun a => (D a : ℂ)) μ :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable hD.1
  have hm (w : ℂ) : AEStronglyMeasurable (fun a => Complex.exp (-(w * b a))) μ :=
    (by fun_prop : Measurable fun a => Complex.exp (-(w * b a))).aestronglyMeasurable
  have hn (w : ℂ) (a : α) : ‖Complex.exp (-(w * b a))‖ = Real.exp (-(w.re * b a)) := by
    rw [Complex.norm_exp]; simp
  have hs : {w : ℂ | z.re / 2 < w.re} ∈ 𝓝 z :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simpa using hz)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℂ)
    (F' := fun w a => Complex.exp (-(w * b a)) * -(b a : ℂ) * D a)
    (bound := fun a => 2 / z.re * ‖D a‖) hs (.of_forall fun w => (hm w).mul hc) ?_ ?_ ?_
    (hD.norm.const_mul _) ?_).2.differentiableAt.differentiableWithinAt
  · refine hD.norm.mono' ((hm z).mul hc) (h0.mono fun a ha => ?_)
    rw [Pi.mul_apply, norm_mul, hn, Complex.norm_real]
    exact mul_le_of_le_one_left (norm_nonneg _) (exp_le_one hz.le ha)
  · exact ((hm z).mul (by fun_prop : Measurable fun a => -(b a : ℂ)).aestronglyMeasurable).mul hc
  · filter_upwards [h0] with a ha w hw
    have hw : z.re / 2 < w.re := hw
    rw [norm_mul, norm_mul, hn, Complex.norm_real, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg ha.le]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have h1 : w.re * b a * Real.exp (-(w.re * b a)) ≤ 1 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
      linarith [Real.add_one_le_exp (w.re * b a)]
    rw [le_div_iff₀ hz]
    have h2 : 0 ≤ Real.exp (-(w.re * b a)) * b a := by positivity
    nlinarith
  · refine .of_forall fun a w _ => ?_
    have h := ((hasDerivAt_id w).mul_const (b a : ℂ)).neg.cexp.mul_const (D a : ℂ)
    simpa using h

theorem analyticOnNhd_laplace (hb : Measurable b) (h0 : ∀ᵐ a ∂μ, 0 < b a) (hD : Integrable D μ) :
    AnalyticOnNhd ℝ (fun T : ℝ => ∫ a, Real.exp (-(T * b a)) * D a ∂μ) (Ioi 0) := fun T hT => by
  have h := ((differentiableOn_laplace hb h0 hD).analyticOnNhd
    (isOpen_lt continuous_const Complex.continuous_re) (T : ℂ) (by simpa using hT)).re_ofReal
  refine h.congr (.of_forall fun S => ?_)
  have e : ∫ a, Complex.exp (-((S : ℂ) * b a)) * D a ∂μ =
      ((∫ a, Real.exp (-(S * b a)) * D a ∂μ : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    push_cast
    rfl
  simp only [e, Complex.ofReal_re]

end QED.FourLoop.SetThree.Num

end
