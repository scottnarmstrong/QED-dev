/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import QED.DimReg.GaussPower
import QED.DimReg.LPLiftAnalytic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Tactic.Positivity

/-!
# Laplace integrals with a power

`laplace μ X w θ T` is the integral of `X ^ θ exp (-T X) w` with `X ≥ 0` and an integrable `w`. A
label whose mass `T` stands in one line has this form, where `X` is the parameter of this line.

* `exists_abs_laplace_le`: **the bound `C T ^ (-θ)` for all `T > 0`**;
* `hasDerivAt_laplace`: the derivative is minus the integral with `θ + 1`, so that it has the bound
  `C T ^ (-θ - 1)`;
* `analyticOnNhd_laplace`: the integral is analytic for `T > 0`;
* `exists_laplace_zero`: **the behaviour at `T → 0`**, if `X ^ a w` is integrable too: the
  difference to the integral of `w` is at most `C T ^ a`, and the derivative at most
  `C T ^ (a - 1)`.
-/

public section

open MeasureTheory Set Filter Topology

namespace QED.FourLoop.LoopA

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {X w : α → ℝ} {θ T : ℝ}

/-- The integral of `X ^ θ exp (-T X) w`. -/
@[expose] noncomputable def laplace (μ : Measure α) (X w : α → ℝ) (θ T : ℝ) : ℝ :=
  ∫ a, X a ^ θ * Real.exp (-(T * X a)) * w a ∂μ

/-- The factor in front of `w` is at most a constant times `T ^ (-θ)`. -/
theorem exists_rpow_mul_exp_le (hθ : 0 ≤ θ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ T x : ℝ, 0 < T → 0 ≤ x →
    x ^ θ * Real.exp (-(T * x)) ≤ C * T ^ (-θ) := by
  obtain ⟨C, hC, h⟩ := QED.DimReg.rpow_mul_exp_neg_le θ hθ
  refine ⟨C, hC, fun T x hT hx => ?_⟩
  have h1 := h (T * x) (by positivity)
  rw [Real.mul_rpow hT.le hx, mul_assoc] at h1
  rw [Real.rpow_neg hT.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hT _)]
  linarith

theorem integrable_laplace (hX : Measurable X) (h0 : ∀ᵐ a ∂μ, 0 ≤ X a) (hw : Integrable w μ)
    (hθ : 0 ≤ θ) (hT : 0 < T) :
    Integrable (fun a => X a ^ θ * Real.exp (-(T * X a)) * w a) μ := by
  obtain ⟨C, -, h⟩ := exists_rpow_mul_exp_le hθ
  refine hw.bdd_mul (c := C * T ^ (-θ)) (by fun_prop) ?_
  filter_upwards [h0] with a ha
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ha _) (Real.exp_pos _).le)]
  exact h T _ hT ha

/-- **The bound for all `T > 0`.** -/
theorem exists_abs_laplace_le (h0 : ∀ᵐ a ∂μ, 0 ≤ X a) (hw : Integrable w μ) (hθ : 0 ≤ θ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 0 < T → |laplace μ X w θ T| ≤ C * T ^ (-θ) := by
  obtain ⟨C, hC, h⟩ := exists_rpow_mul_exp_le hθ
  refine ⟨C * ∫ a, |w a| ∂μ, mul_nonneg hC (integral_nonneg fun a => abs_nonneg _),
    fun T hT => ?_⟩
  have h1 : ∀ᵐ a ∂μ, ‖X a ^ θ * Real.exp (-(T * X a)) * w a‖ ≤ C * T ^ (-θ) * |w a| := by
    filter_upwards [h0] with a ha
    rw [norm_mul, Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ha _) (Real.exp_pos _).le)]
    exact mul_le_mul_of_nonneg_right (h T _ hT ha) (abs_nonneg _)
  refine (norm_integral_le_of_norm_le (hw.abs.const_mul _) h1).trans_eq ?_
  rw [integral_const_mul]
  ring

/-- **The derivative** is minus the integral with one power more. -/
theorem hasDerivAt_laplace (hX : Measurable X) (h0 : ∀ᵐ a ∂μ, 0 ≤ X a) (hw : Integrable w μ)
    (hθ : 0 ≤ θ) (hT : 0 < T) :
    HasDerivAt (laplace μ X w θ) (-laplace μ X w (θ + 1) T) T := by
  obtain ⟨C, hC, h⟩ := exists_rpow_mul_exp_le (θ := θ + 1) (by linarith)
  have hT2 : 0 < T / 2 := half_pos hT
  have hs : Ioi (T / 2) ∈ 𝓝 T := Ioi_mem_nhds (by linarith)
  have h1 := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (𝕜 := ℝ)
    (F := fun T a => X a ^ θ * Real.exp (-(T * X a)) * w a)
    (F' := fun T a => -(X a ^ (θ + 1) * Real.exp (-(T * X a)) * w a)) (x₀ := T)
    (s := Ioi (T / 2)) (bound := fun a => C * (T / 2) ^ (-(θ + 1)) * |w a|) hs
    ((lt_mem_nhds hT).mono fun S hS => (integrable_laplace hX h0 hw hθ hS).aestronglyMeasurable)
    (integrable_laplace hX h0 hw hθ hT)
    (integrable_laplace hX h0 hw (by linarith) hT).neg.aestronglyMeasurable ?_
    (hw.abs.const_mul _) ?_
  · rw [show -laplace μ X w (θ + 1) T =
      ∫ a, -(X a ^ (θ + 1) * Real.exp (-(T * X a)) * w a) ∂μ by rw [integral_neg, laplace]]
    exact h1.2
  · filter_upwards [h0] with a ha S hS
    have hS' : T / 2 < S := hS
    rw [norm_neg, norm_mul,
      Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ha _) (Real.exp_pos _).le)]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ (h _ _ hT2 ha)) (abs_nonneg _)
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Real.rpow_nonneg ha _)
    exact neg_le_neg (mul_le_mul_of_nonneg_right hS'.le ha)
  · filter_upwards [h0] with a ha S _
    have h2 : HasDerivAt (fun S : ℝ => Real.exp (-(S * X a)))
        (Real.exp (-(S * X a)) * -X a) S := by
      simpa using ((hasDerivAt_id S).mul_const (X a)).neg.exp
    refine ((h2.const_mul (X a ^ θ)).mul_const (w a)).congr_deriv ?_
    rw [Real.rpow_add_one' ha (by linarith)]
    ring

theorem deriv_laplace (hX : Measurable X) (h0 : ∀ᵐ a ∂μ, 0 ≤ X a) (hw : Integrable w μ)
    (hθ : 0 ≤ θ) (hT : 0 < T) : deriv (laplace μ X w θ) T = -laplace μ X w (θ + 1) T :=
  (hasDerivAt_laplace hX h0 hw hθ hT).deriv

/-- **The bound for the derivative.** -/
theorem exists_abs_deriv_laplace_le (hX : Measurable X) (h0 : ∀ᵐ a ∂μ, 0 ≤ X a)
    (hw : Integrable w μ) (hθ : 0 ≤ θ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 0 < T →
      |deriv (laplace μ X w θ) T| ≤ C * T ^ (-(θ + 1)) := by
  obtain ⟨C, hC, h⟩ := exists_abs_laplace_le h0 hw (θ := θ + 1) (by linarith)
  refine ⟨C, hC, fun T hT => ?_⟩
  rw [deriv_laplace hX h0 hw hθ hT, abs_neg]
  exact h T hT

/-- **The integral is analytic** for `T > 0`. -/
theorem analyticOnNhd_laplace (hX : Measurable X) (h0 : ∀ᵐ a ∂μ, 0 ≤ X a) (hw : Integrable w μ)
    (hθ : 0 ≤ θ) : AnalyticOnNhd ℝ (laplace μ X w θ) (Ioi 0) := by
  obtain ⟨C, hC, h⟩ := exists_rpow_mul_exp_le hθ
  let f : ℂ → α → ℂ := fun z a => ((X a ^ θ : ℝ) : ℂ) * Complex.exp (-(z * X a)) * (w a : ℂ)
  have hf : AnalyticOnNhd ℂ (fun z => ∫ a, f z a ∂μ) {z | 0 < z.re} := by
    refine QED.DimReg.LPLift.analyticOnNhd_integral_of_dominated
      (isOpen_lt continuous_const Complex.continuous_re) (fun z _ => ?_) ?_ fun z₀ hz₀ => ?_
    · refine AEStronglyMeasurable.mul ?_
        (Complex.continuous_ofReal.comp_aestronglyMeasurable hw.aestronglyMeasurable)
      exact Measurable.aestronglyMeasurable (by fun_prop)
    · refine ae_of_all _ fun a z _ => ?_
      exact (analyticAt_const.mul (analyticAt_id.mul analyticAt_const).neg.cexp).mul
        analyticAt_const
    · have hz₀' : 0 < z₀.re := hz₀
      refine ⟨z₀.re / 2, half_pos hz₀', fun a => C * (z₀.re / 2) ^ (-θ) * |w a|,
        hw.abs.const_mul _, fun z hz => ?_⟩
      have hz' : z₀.re / 2 ≤ z.re := by
        have h1 := (Complex.abs_re_le_norm (z - z₀)).trans_lt (mem_ball_iff_norm.1 hz)
        rw [Complex.sub_re] at h1
        linarith [(abs_lt.1 h1).1]
      filter_upwards [h0] with a ha
      have h2 : ‖Complex.exp (-(z * X a))‖ ≤ Real.exp (-(z₀.re / 2 * X a)) := by
        rw [Complex.norm_exp]
        refine Real.exp_le_exp.2 ?_
        simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
          sub_zero]
        exact neg_le_neg (mul_le_mul_of_nonneg_right hz' ha)
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg ha _), Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_right (le_trans ?_ (h _ _ (half_pos hz₀') ha)) (abs_nonneg _)
      exact mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg ha _)
  intro T hT
  refine (hf (T : ℂ) (by simpa using hT)).re_ofReal.congr (Eventually.of_forall fun x => ?_)
  have e : ∫ a, f x a ∂μ = ((laplace μ X w θ x : ℝ) : ℂ) := by
    rw [laplace, ← integral_complex_ofReal]
    refine integral_congr_ae (ae_of_all _ fun a => ?_)
    simp only [f]
    push_cast
    rfl
  change (∫ a, f x a ∂μ).re = _
  rw [e, Complex.ofReal_re]

/-- `1 - exp (-y)` is at most a power of `y`. -/
theorem one_sub_exp_neg_le_rpow {a y : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (hy : 0 ≤ y) :
    1 - Real.exp (-y) ≤ y ^ a := by
  rcases le_total y 1 with h | h
  · have h1 := Real.add_one_le_exp (-y)
    rcases hy.eq_or_lt with rfl | hy
    · simpa using Real.rpow_nonneg le_rfl a
    · have h2 := Real.rpow_le_rpow_of_exponent_ge hy h ha1
      rw [Real.rpow_one] at h2
      linarith
  · have h1 := Real.one_le_rpow h ha
    linarith [Real.exp_pos (-y)]

/-- **The behaviour for small `T`**, if `X ^ a w` is integrable too: the integral differs from the
integral of `w` by at most `C T ^ a`, and its derivative is at most `C T ^ (a - 1)`. -/
theorem exists_laplace_zero {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (hX : Measurable X)
    (h0 : ∀ᵐ x ∂μ, 0 ≤ X x) (hw : Integrable w μ) (hw' : Integrable (fun x => X x ^ a * w x) μ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 0 < T → |laplace μ X w 0 T - ∫ x, w x ∂μ| ≤ C * T ^ a ∧
      |deriv (laplace μ X w 0) T| ≤ C * T ^ (a - 1) := by
  obtain ⟨C, hC, h1⟩ := exists_abs_laplace_le (θ := 1 - a) h0 hw' (by linarith)
  have hI : 0 ≤ ∫ x, |X x ^ a * w x| ∂μ := integral_nonneg fun a => abs_nonneg _
  refine ⟨max C (∫ x, |X x ^ a * w x| ∂μ), hC.trans (le_max_left _ _), fun T hT => ⟨?_, ?_⟩⟩
  · have h2 := integrable_laplace hX h0 hw le_rfl hT
    rw [laplace, ← integral_sub h2 hw]
    have h3 : ∀ᵐ x ∂μ, ‖X x ^ (0 : ℝ) * Real.exp (-(T * X x)) * w x - w x‖ ≤
        T ^ a * |X x ^ a * w x| := by
      filter_upwards [h0] with x hx
      have h4 := one_sub_exp_neg_le_rpow ha ha1 (mul_nonneg hT.le hx)
      have h5 : Real.exp (-(T * X x)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
      rw [Real.rpow_zero, one_mul, ← sub_one_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_sub_comm, abs_of_nonneg (by linarith), abs_mul,
        abs_of_nonneg (Real.rpow_nonneg hx _), ← mul_assoc, ← Real.mul_rpow hT.le hx]
      exact mul_le_mul_of_nonneg_right h4 (abs_nonneg _)
    refine (norm_integral_le_of_norm_le (hw'.abs.const_mul _) h3).trans ?_
    rw [integral_const_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hT.le _)
  · have h2 : laplace μ X w (0 + 1) T = laplace μ X (fun x => X x ^ a * w x) (1 - a) T := by
      refine integral_congr_ae ?_
      filter_upwards [h0] with x hx
      have h3 : X x ^ (0 + 1 : ℝ) = X x ^ (1 - a) * X x ^ a := by
        rw [← Real.rpow_add' hx (by norm_num)]
        congr 1
        ring
      rw [h3]
      ring
    rw [deriv_laplace hX h0 hw le_rfl hT, abs_neg, h2]
    refine (h1 T hT).trans ?_
    rw [neg_sub]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hT.le _)

end QED.FourLoop.LoopA

end
