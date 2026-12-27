/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.EvalBernoulli
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An integral along a ray in terms of the Bernoulli series

Let `z = v exp (i θ)` with `0 < v ≤ 1` and `0 < θ < π`. The integral of
`-log s * sin θ / (1 - 2 s cos θ + s ^ 2)` over `0 < s < v` is computed in two ways: with
`L = -log (1 - z)` in `ray_direct`, and with `L = -log z` in `ray_reflected`. The proofs
differentiate both sides in `v`. The two forms are compared for one small `v`, where their
difference is constant in `θ` and vanishes for `θ = 0`.
-/

@[expose] public section

namespace QED.FourLoop.SetFourA.Num.Eval

open Complex Set Filter Topology MeasureTheory

noncomputable section

/-- The imaginary part of `∑ B_(2 k) L ^ (2 k + 1) / (2 k + 1)!` at `L = a + i b`. -/
def bernoulliIm (a b : ℝ) : ℝ := (oddSeries (a + b * I)).im

/-! ### Symmetries -/

theorem oddSeries_neg (L : ℂ) : oddSeries (-L) = -oddSeries L := by
  unfold oddSeries
  rw [← tsum_neg]
  refine tsum_congr fun k => ?_
  unfold oddTerm
  rw [Odd.neg_pow (show Odd (2 * k + 3) from ⟨k + 1, by ring⟩)]
  ring

theorem oddSeries_conj (L : ℂ) :
    oddSeries ((starRingEnd ℂ) L) = (starRingEnd ℂ) (oddSeries L) := by
  unfold oddSeries
  rw [Complex.conj_tsum]
  refine tsum_congr fun k => ?_
  unfold oddTerm
  simp [map_ofNat]

theorem bernoulliIm_neg (a b : ℝ) : bernoulliIm (-a) b = bernoulliIm a b := by
  have h : ((-a : ℝ) : ℂ) + b * I = -(starRingEnd ℂ) (a + b * I) := by
    simp
    ring
  unfold bernoulliIm
  rw [h, oddSeries_neg, oddSeries_conj]
  simp

theorem bernoulliIm_abs (a b : ℝ) : bernoulliIm |a| b = bernoulliIm a b := by
  rcases abs_choice a with h | h <;> rw [h]
  exact bernoulliIm_neg a b

theorem primitive_im (a b : ℝ) :
    (primitive (a + b * I)).im = b - a * b / 2 + bernoulliIm a b := by
  unfold primitive bernoulliIm
  have h : ((a : ℂ) + b * I) ^ 2 / 4 = ((a ^ 2 - b ^ 2) / 4 : ℝ) + ((a * b / 2 : ℝ) : ℂ) * I := by
    push_cast
    linear_combination ((b : ℂ) ^ 2 / 4) * I_sq
  rw [h]
  simp only [add_im, sub_im, ofReal_im, mul_im, ofReal_re, I_im, I_re]
  ring

theorem primitive_im_conj (a b : ℝ) :
    (primitive (a - b * I)).im = -(b - a * b / 2 + bernoulliIm a b) := by
  have h : (a : ℂ) - b * I = (starRingEnd ℂ) (a + b * I) := by
    simp
    ring
  have h2 : primitive ((starRingEnd ℂ) (a + b * I)) = (starRingEnd ℂ) (primitive (a + b * I)) := by
    unfold primitive
    rw [oddSeries_conj]
    simp [map_ofNat]
  rw [h, h2, Complex.conj_im, primitive_im]

/-! ### The ray -/

/-- The denominator of the integrand, `|1 - s exp (i θ)| ^ 2`. -/
def rayNorm (θ s : ℝ) : ℝ := 1 - 2 * s * Real.cos θ + s ^ 2

/-- The integrand. -/
def rayIntegrand (θ s : ℝ) : ℝ := -Real.log s * Real.sin θ / rayNorm θ s

/-- The point `1 - s exp (i θ)`. -/
def rayPoint (θ s : ℝ) : ℂ := 1 - s * Complex.exp (θ * I)

theorem rayPoint_re (θ s : ℝ) : (rayPoint θ s).re = 1 - s * Real.cos θ := by
  unfold rayPoint
  rw [sub_re, one_re, re_ofReal_mul, exp_ofReal_mul_I_re]

theorem rayPoint_im (θ s : ℝ) : (rayPoint θ s).im = -(s * Real.sin θ) := by
  unfold rayPoint
  rw [sub_im, one_im, im_ofReal_mul, exp_ofReal_mul_I_im, zero_sub]

theorem rayPoint_normSq (θ s : ℝ) : ‖rayPoint θ s‖ ^ 2 = rayNorm θ s := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, rayPoint_re, rayPoint_im]
  unfold rayNorm
  linear_combination s ^ 2 * Real.sin_sq_add_cos_sq θ

theorem rayNorm_pos {θ : ℝ} (h0 : 0 < θ) (h1 : θ < Real.pi) (s : ℝ) : 0 < rayNorm θ s := by
  have hs := Real.sin_pos_of_pos_of_lt_pi h0 h1
  have : rayNorm θ s = (s - Real.cos θ) ^ 2 + Real.sin θ ^ 2 := by
    unfold rayNorm
    linear_combination -Real.sin_sq_add_cos_sq θ
  rw [this]
  positivity

theorem rayPoint_slit {θ s : ℝ} (h0 : 0 < θ) (h1 : θ < Real.pi) (hs : 0 ≤ s) :
    rayPoint θ s ∈ slitPlane := by
  rw [mem_slitPlane_iff, rayPoint_re, rayPoint_im]
  rcases hs.eq_or_lt with rfl | hs
  · left
    simp
  · right
    exact (neg_neg_of_pos (mul_pos hs (Real.sin_pos_of_pos_of_lt_pi h0 h1))).ne

/-- The quotient in the derivative of the logarithm. -/
theorem rayQuotient {θ : ℝ} (h0 : 0 < θ) (h1 : θ < Real.pi) (s : ℝ) :
    Complex.exp (θ * I) / rayPoint θ s
      = ((Real.cos θ - s) / rayNorm θ s : ℝ) + (Real.sin θ / rayNorm θ s : ℝ) * I := by
  have hn := rayNorm_pos h0 h1 s
  have hn' : (rayNorm θ s : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hp : rayPoint θ s ≠ 0 := by
    intro h
    have := rayPoint_normSq θ s
    rw [h, norm_zero] at this
    norm_num at this
    linarith
  rw [div_eq_iff hp]
  have hsc : (Complex.sin θ) ^ 2 + (Complex.cos θ) ^ 2 = 1 := Complex.sin_sq_add_cos_sq _
  have hN : (rayNorm θ s : ℂ) = 1 - 2 * s * Complex.cos θ + s ^ 2 := by
    unfold rayNorm
    push_cast
    ring
  have hE : Complex.exp (θ * I) * rayNorm θ s
      = (Complex.cos θ - s + Complex.sin θ * I) * rayPoint θ s := by
    unfold rayPoint
    rw [hN, exp_mul_I]
    linear_combination ((s : ℂ) * (Complex.sin θ) ^ 2) * I_sq - (s : ℂ) * hsc
  push_cast
  field_simp
  rw [hE]
  ring

/-- `-log (1 - z)` on the ray. -/
def rayLog (θ s : ℝ) : ℂ := -Complex.log (rayPoint θ s)

theorem rayPoint_hasDerivAt (θ s : ℝ) :
    HasDerivAt (rayPoint θ) (-Complex.exp (θ * I)) s := by
  have h := ((hasDerivAt_id s).ofReal_comp.mul_const (Complex.exp (θ * I))).const_sub 1
  refine h.congr_deriv ?_
  simp

theorem rayLog_hasDerivAt {θ s : ℝ} (h0 : 0 < θ) (h1 : θ < Real.pi) (hs : 0 ≤ s) :
    HasDerivAt (rayLog θ) (Complex.exp (θ * I) / rayPoint θ s) s := by
  have h := ((rayPoint_hasDerivAt θ s).clog_real (rayPoint_slit h0 h1 hs)).neg
  refine h.congr_deriv ?_
  ring

theorem exp_rayLog {θ s : ℝ} (h0 : 0 < θ) (h1 : θ < Real.pi) (hs : 0 ≤ s) :
    Complex.exp (rayLog θ s) = (rayPoint θ s)⁻¹ := by
  unfold rayLog
  rw [Complex.exp_neg, Complex.exp_log (slitPlane_ne_zero (rayPoint_slit h0 h1 hs))]

/-- The derivative of the primitive along the ray is the logarithm divided by `s`. -/
theorem generating_rayLog {θ s : ℝ} (h0 : 0 < θ) (h1 : θ < Real.pi) (hs : 0 < s)
    (hL : ‖rayLog θ s‖ ^ 2 < 39) :
    generating (rayLog θ s) * (Complex.exp (θ * I) / rayPoint θ s) = rayLog θ s / s := by
  have h := generating_mul hL
  have hp := slitPlane_ne_zero (rayPoint_slit h0 h1 hs.le)
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  rw [exp_rayLog h0 h1 hs.le] at h
  have e : (rayPoint θ s)⁻¹ - 1 = s * (Complex.exp (θ * I) / rayPoint θ s) := by
    field_simp
    unfold rayPoint
    ring
  rw [e] at h
  rw [eq_div_iff hs']
  linear_combination h

theorem hasDerivAt_im {f : ℝ → ℂ} {f' : ℂ} {s : ℝ} (h : HasDerivAt f f' s) :
    HasDerivAt (fun s => (f s).im) f'.im s :=
  Complex.imCLM.hasFDerivAt.comp_hasDerivAt s h

/-- The direct form on the ray. -/
def rayForm (θ s : ℝ) : ℝ := (primitive (rayLog θ s)).im - Real.log s * (rayLog θ s).im

theorem rayForm_hasDerivAt {θ s : ℝ} (h0 : 0 < θ) (h1 : θ < Real.pi) (hs : 0 < s)
    (hL : ‖rayLog θ s‖ ^ 2 < 39) : HasDerivAt (rayForm θ) (rayIntegrand θ s) s := by
  have h2 := rayLog_hasDerivAt h0 h1 hs.le
  have h3 := hasDerivAt_im ((primitive_hasDerivAt hL).comp s h2)
  have h4 := (Real.hasDerivAt_log hs.ne').mul (hasDerivAt_im h2)
  refine (h3.sub h4).congr_deriv ?_
  rw [generating_rayLog h0 h1 hs hL, rayQuotient h0 h1]
  have e1 : (rayLog θ s / s).im = (rayLog θ s).im / s := Complex.div_ofReal_im _ _
  have e2 : (((Real.cos θ - s) / rayNorm θ s : ℝ) + ((Real.sin θ / rayNorm θ s : ℝ) : ℂ) * I).im
      = Real.sin θ / rayNorm θ s := by
    simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, I_re]
    ring
  rw [e1, e2]
  unfold rayIntegrand
  ring

theorem rayIntegrand_integrable {θ : ℝ} (h0 : 0 < θ) (h1 : θ < Real.pi) (u v : ℝ) :
    IntervalIntegrable (rayIntegrand θ) volume u v := by
  have hc : Continuous fun s : ℝ => -Real.sin θ / rayNorm θ s := by
    refine Continuous.div continuous_const ?_ fun s => (rayNorm_pos h0 h1 s).ne'
    unfold rayNorm
    fun_prop
  have h := (intervalIntegral.intervalIntegrable_log' (a := u) (b := v)).mul_continuousOn
    hc.continuousOn
  refine h.congr fun s _ => ?_
  unfold rayIntegrand
  ring

theorem rayLog_zero (θ : ℝ) : rayLog θ 0 = 0 := by
  simp [rayLog, rayPoint]

theorem rayForm_tendsto_zero {θ : ℝ} (h0 : 0 < θ) (h1 : θ < Real.pi) :
    Tendsto (rayForm θ) (𝓝[>] 0) (𝓝 0) := by
  have h2 := rayLog_hasDerivAt h0 h1 le_rfl
  have h3 : ContinuousAt (fun s => (primitive (rayLog θ s)).im) 0 := by
    have hz : ‖rayLog θ 0‖ ^ 2 < 39 := by
      rw [rayLog_zero]
      norm_num
    exact (hasDerivAt_im ((primitive_hasDerivAt hz).comp 0 h2)).continuousAt
  have h4 : Tendsto (fun s => (primitive (rayLog θ s)).im) (𝓝[>] 0) (𝓝 0) := by
    have := h3.tendsto
    rw [rayLog_zero, primitive_zero, Complex.zero_im] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h5 := (hasDerivAt_im h2).tendsto_slope_zero_right
  have h6 : Tendsto (fun s : ℝ => s * Real.log s) (𝓝[>] 0) (𝓝 0) := by
    have := Real.continuous_mul_log.tendsto 0
    simp only [zero_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h7 := h4.sub (h6.mul h5)
  rw [zero_mul, sub_zero] at h7
  refine h7.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : s ≠ 0 := (mem_Ioi.mp hs).ne'
  unfold rayForm
  rw [zero_add, rayLog_zero, Complex.zero_im, sub_zero, smul_eq_mul]
  field_simp

/-- **The direct form**, as long as the logarithm stays in the disc of convergence. -/
theorem ray_integral {θ v : ℝ} (h0 : 0 < θ) (h1 : θ < Real.pi) (hv : 0 < v)
    (hL : ∀ s ∈ Ioc 0 v, ‖rayLog θ s‖ ^ 2 < 39) :
    ∫ s in (0 : ℝ)..v, rayIntegrand θ s = rayForm θ v := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hv
    (fun s hs => rayForm_hasDerivAt h0 h1 hs.1 (hL s ⟨hs.1, hs.2.le⟩))
    (rayIntegrand_integrable h0 h1 0 v) (rayForm_tendsto_zero h0 h1)
    ((rayForm_hasDerivAt h0 h1 hv (hL v ⟨hv, le_rfl⟩)).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds)
  rw [h, sub_zero]

/-! ### The logarithm on the ray stays bounded -/

/-- The denominator on the way is at least a third of its value at the end, or at least one. -/
theorem rayNorm_lower {θ s v : ℝ} (hs : 0 ≤ s) (hsv : s ≤ v) (hv : v ≤ 1) :
    rayNorm θ v / 3 ≤ rayNorm θ s ∨ 1 ≤ rayNorm θ s := by
  have hc1 := Real.cos_le_one θ
  rcases le_total (Real.cos θ) 0 with hc | hc
  · right
    unfold rayNorm
    nlinarith [mul_nonneg hs (neg_nonneg.mpr hc), sq_nonneg s]
  · left
    have h1 : (1 - v) ^ 2 ≤ rayNorm θ s := by
      have h2 : (1 - v) ^ 2 ≤ (1 - s) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
      have h3 : rayNorm θ s = (1 - s) ^ 2 + 2 * (s * (1 - Real.cos θ)) := by
        unfold rayNorm
        ring
      have h4 : 0 ≤ s * (1 - Real.cos θ) := mul_nonneg hs (by linarith)
      linarith
    have h2 : v * (1 - Real.cos θ) ≤ rayNorm θ s := by
      have h3 : rayNorm θ s
          = (s - Real.cos θ) ^ 2 + (1 - Real.cos θ) * (1 + Real.cos θ) := by
        unfold rayNorm
        ring
      nlinarith [sq_nonneg (s - Real.cos θ), mul_nonneg (by linarith : 0 ≤ 1 - Real.cos θ) hc,
        mul_nonneg (by linarith : 0 ≤ 1 - Real.cos θ) (by linarith : 0 ≤ 1 - v)]
    have h3 : rayNorm θ v = (1 - v) ^ 2 + 2 * (v * (1 - Real.cos θ)) := by
      unfold rayNorm
      ring
    linarith

theorem rayLog_normSq (θ s : ℝ) :
    ‖rayLog θ s‖ ^ 2 = (Real.log (rayNorm θ s) / 2) ^ 2 + (rayPoint θ s).arg ^ 2 := by
  unfold rayLog
  rw [norm_neg, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.log_re, Complex.log_im,
    ← rayPoint_normSq, Real.log_pow]
  push_cast
  ring

/-- The logarithm on the way to a point where its square is at most `13 / 4`. -/
theorem rayLog_bound {θ v : ℝ} (h0 : 0 < θ) (h1 : θ < Real.pi) (hv : v ≤ 1)
    (hend : ‖rayLog θ v‖ ^ 2 ≤ 13 / 4) : ∀ s ∈ Ioc 0 v, ‖rayLog θ s‖ ^ 2 < 39 := by
  intro s hs
  have harg : (rayPoint θ s).arg ^ 2 ≤ Real.pi ^ 2 := by
    rw [sq_le_sq, abs_of_pos Real.pi_pos]
    exact Complex.abs_arg_le_pi _
  have hpi : Real.pi ^ 2 ≤ 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have hpos := rayNorm_pos h0 h1 s
  have hup : Real.log (rayNorm θ s) ≤ 4 := by
    have h2 : rayNorm θ s ≤ 4 := by
      unfold rayNorm
      nlinarith [Real.neg_one_le_cos θ, hs.1, hs.2, mul_nonneg hs.1.le
        (by linarith [Real.neg_one_le_cos θ] : 0 ≤ 1 + Real.cos θ)]
    linarith [Real.log_le_sub_one_of_pos hpos]
  have hlow : -8 ≤ Real.log (rayNorm θ s) := by
    rcases rayNorm_lower (θ := θ) hs.1.le hs.2 hv with h2 | h2
    · have hposv := rayNorm_pos h0 h1 v
      have h3 := Real.log_le_log (by positivity) h2
      rw [Real.log_div hposv.ne' (by norm_num)] at h3
      have h4 : Real.log 3 ≤ 2 := by
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
      rw [rayLog_normSq] at hend
      nlinarith [sq_nonneg (rayPoint θ v).arg, sq_nonneg (Real.log (rayNorm θ v) / 2 + 2)]
    · linarith [Real.log_nonneg h2]
  rw [rayLog_normSq]
  nlinarith

/-- The logarithm from its real and imaginary part. -/
theorem rayLog_eq {θ v a b : ℝ} (hb0 : 0 < b) (hb1 : b < Real.pi)
    (hc : 1 - v * Real.cos θ = Real.exp (-a) * Real.cos b)
    (hs : v * Real.sin θ = Real.exp (-a) * Real.sin b) : rayLog θ v = a + b * I := by
  have h : rayPoint θ v = Complex.exp (-(a + b * I)) := by
    apply Complex.ext
    · rw [rayPoint_re, hc, Complex.exp_re]
      simp
    · rw [rayPoint_im, hs, Complex.exp_im]
      simp
  unfold rayLog
  rw [h, Complex.log_exp]
  · ring
  · simp only [neg_im, add_im, ofReal_im, mul_im, ofReal_re, I_im, I_re]
    linarith
  · simp only [neg_im, add_im, ofReal_im, mul_im, ofReal_re, I_im, I_re]
    linarith

/-- **The integral with `L = -log (1 - z) = a + i b`.** The number `a` may be negative. -/
theorem ray_direct {θ v a b : ℝ} (h0 : 0 < θ) (h1 : θ < Real.pi) (hv0 : 0 < v) (hv1 : v ≤ 1)
    (hb0 : 0 < b) (hb1 : b < Real.pi)
    (hc : 1 - v * Real.cos θ = Real.exp (-a) * Real.cos b)
    (hs : v * Real.sin θ = Real.exp (-a) * Real.sin b) (hab : a ^ 2 + b ^ 2 ≤ 13 / 4) :
    ∫ s in (0 : ℝ)..v, rayIntegrand θ s
      = b - Real.log v * b - a * b / 2 + bernoulliIm a b := by
  have hL := rayLog_eq hb0 hb1 hc hs
  have hn : ‖rayLog θ v‖ ^ 2 = a ^ 2 + b ^ 2 := by
    rw [hL, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
  rw [ray_integral h0 h1 hv0 (rayLog_bound h0 h1 hv1 (hn ▸ hab))]
  unfold rayForm
  rw [hL, primitive_im]
  simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, I_re]
  ring

/-! ### The comparison of the two forms at one small point -/

theorem bernoulliIm_zero (a : ℝ) : bernoulliIm a 0 = 0 := by
  have h := oddSeries_conj ((a : ℂ) + (0 : ℝ) * I)
  have e : (starRingEnd ℂ) ((a : ℂ) + (0 : ℝ) * I) = (a : ℂ) + (0 : ℝ) * I := by simp
  rw [e] at h
  exact Complex.conj_eq_iff_im.mp h.symm

/-- The difference of the two forms for the modulus `exp (-5)`, as a complex number. -/
def compareForms (t : ℝ) : ℂ :=
  primitive (rayLog t (Real.exp (-5))) + primitive ((5 : ℝ) - t * I)
    + (-(5 : ℝ) + t * I) * Complex.log (rayPoint t (Real.exp (-5)))

theorem small_modulus : Real.exp (-5) ≤ 1 / 6 := by
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 5) (by norm_num)]
  have := Real.add_one_le_exp (5 : ℝ)
  linarith

theorem small_point (t : ℝ) : rayPoint t (Real.exp (-5)) ∈ slitPlane ∧
    ‖rayLog t (Real.exp (-5))‖ ^ 2 < 39 := by
  have h1 := small_modulus
  have h2 := Real.exp_pos (-5)
  constructor
  · rw [mem_slitPlane_iff, rayPoint_re]
    left
    nlinarith [Real.cos_le_one t, Real.neg_one_le_cos t]
  · have hn : ‖-((Real.exp (-5) : ℂ) * Complex.exp (t * I))‖ ≤ 1 / 6 := by
      rw [norm_neg, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg h2.le]
      exact h1
    have h3 := Complex.norm_log_one_add_half_le_self (hn.trans (by norm_num))
    have e : rayPoint t (Real.exp (-5)) = 1 + -((Real.exp (-5) : ℂ) * Complex.exp (t * I)) := by
      unfold rayPoint
      ring
    have h4 : ‖rayLog t (Real.exp (-5))‖ ≤ 1 := by
      unfold rayLog
      rw [norm_neg, e]
      linarith
    nlinarith [norm_nonneg (rayLog t (Real.exp (-5)))]

theorem compareForms_hasDerivAt {t : ℝ} (h0 : 0 ≤ t) (h1 : t < Real.pi) :
    HasDerivAt compareForms 0 t := by
  obtain ⟨hs, hn⟩ := small_point t
  set u : ℝ := Real.exp (-5) with hu
  have hg0 := slitPlane_ne_zero hs
  set w : ℂ := u * Complex.exp (t * I) with hw
  have hu0 : u ≠ 0 := (Real.exp_pos (-5)).ne'
  have hw0 : w ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hu0) (Complex.exp_ne_zero _)
  have hg : rayPoint t u = 1 - w := rfl
  have he : HasDerivAt (fun t : ℝ => Complex.exp (t * I)) (Complex.exp (t * I) * I) t := by
    have h := ((hasDerivAt_id t).ofReal_comp.mul_const I).cexp
    refine h.congr_deriv ?_
    simp
  have hp : HasDerivAt (fun t : ℝ => rayPoint t u) (-(w * I)) t := by
    refine ((he.const_mul (u : ℂ)).const_sub 1).congr_deriv ?_
    rw [hw]
    ring
  have hlog := hp.clog_real hs
  have hL1 : HasDerivAt (fun t : ℝ => rayLog t u) (w * I / rayPoint t u) t := by
    refine hlog.neg.congr_deriv ?_
    ring
  have g1 := (primitive_hasDerivAt hn).comp t hL1
  have hn2 : ‖((5 : ℝ) : ℂ) - t * I‖ ^ 2 < 39 := by
    have e : ((5 : ℝ) : ℂ) - t * I = (5 : ℝ) + ((-t : ℝ) : ℂ) * I := by
      push_cast
      ring
    rw [e, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
    nlinarith [Real.pi_lt_d2]
  have hl : HasDerivAt (fun t : ℝ => (t : ℂ) * I) I t := by
    refine ((hasDerivAt_id t).ofReal_comp.mul_const I).congr_deriv ?_
    simp
  have g2 := (primitive_hasDerivAt hn2).comp t (hl.const_sub ((5 : ℝ) : ℂ))
  have g3 := (hl.const_add (-((5 : ℝ) : ℂ))).mul hlog
  refine ((g1.add g2).add g3).congr_deriv ?_
  -- the two values of the generating function
  have m1 := generating_mul hn
  have m2 := generating_mul hn2
  have e1 : Complex.exp (rayLog t u) = (rayPoint t u)⁻¹ := by
    unfold rayLog
    rw [Complex.exp_neg, Complex.exp_log hg0]
  have e2 : Complex.exp (((5 : ℝ) : ℂ) - t * I) = w⁻¹ := by
    rw [hw, hu, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_neg]
    congr 1
    push_cast
    ring
  rw [e1] at m1
  rw [e2] at m2
  have hlogeq : Complex.log (rayPoint t u) = -rayLog t u := by
    unfold rayLog
    rw [neg_neg]
  rw [hlogeq]
  rw [hg] at m1 hg0 ⊢
  have k1 : generating (rayLog t u) * (w * I / (1 - w)) = rayLog t u * I := by
    have : (1 - w)⁻¹ - 1 = w / (1 - w) := by
      field_simp
      ring
    rw [this] at m1
    linear_combination I * m1
  have k2 : generating (((5 : ℝ) : ℂ) - t * I) = (((5 : ℝ) : ℂ) - t * I) * (w / (1 - w)) := by
    have : w⁻¹ - 1 = (1 - w) / w := by
      field_simp
    rw [this] at m2
    refine Eq.trans ?_ (congrArg (· * (w / (1 - w))) m2)
    field_simp
  rw [k1, k2]
  ring

theorem compareForms_im {θ : ℝ} (h0 : 0 < θ) (h1 : θ < Real.pi) : (compareForms θ).im = 0 := by
  have hd : ∀ t ∈ uIcc 0 θ, HasDerivAt compareForms 0 t := by
    intro t ht
    rw [uIcc_of_le h0.le] at ht
    exact compareForms_hasDerivAt ht.1 (ht.2.trans_lt h1)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at h
  rw [sub_eq_zero.mp h.symm]
  have hx : 0 < 1 - Real.exp (-5) := by linarith [small_modulus]
  have e1 : rayPoint 0 (Real.exp (-5)) = ((1 - Real.exp (-5) : ℝ) : ℂ) := by
    simp [rayPoint]
  have e2 : rayLog 0 (Real.exp (-5)) = ((-Real.log (1 - Real.exp (-5)) : ℝ) : ℂ) + (0 : ℝ) * I := by
    unfold rayLog
    rw [e1, ← Complex.ofReal_log hx.le]
    push_cast
    ring
  have e3 : ((5 : ℝ) : ℂ) - ((0 : ℝ) : ℂ) * I = (5 : ℝ) + ((0 : ℝ) : ℂ) * I := by simp
  have e4 : (-((5 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * I) * ((Real.log (1 - Real.exp (-5)) : ℝ) : ℂ)
      = ((-5 * Real.log (1 - Real.exp (-5)) : ℝ) : ℂ) := by
    push_cast
    ring
  unfold compareForms
  rw [e2, e3, e1, ← Complex.ofReal_log hx.le, e4, add_im, add_im, primitive_im, primitive_im,
    bernoulliIm_zero, bernoulliIm_zero, ofReal_im]
  ring

/-! ### The reflected form -/

/-- The reflected form on the ray. -/
def reflectedForm (θ s : ℝ) : ℝ :=
  (primitive ((-Real.log s : ℝ) + θ * I)).im - θ * (Real.log (rayNorm θ s) / 2)

theorem reflectedForm_small {θ : ℝ} (h0 : 0 < θ) (h1 : θ < Real.pi) :
    rayForm θ (Real.exp (-5)) = reflectedForm θ (Real.exp (-5)) := by
  have h := compareForms_im h0 h1
  have hre : (Complex.log (rayPoint θ (Real.exp (-5)))).re
      = Real.log (rayNorm θ (Real.exp (-5))) / 2 := by
    rw [Complex.log_re, ← rayPoint_normSq, Real.log_pow]
    push_cast
    ring
  have him : (rayLog θ (Real.exp (-5))).im
      = -(Complex.log (rayPoint θ (Real.exp (-5)))).im := by
    unfold rayLog
    rw [neg_im]
  unfold compareForms at h
  rw [add_im, add_im, primitive_im_conj] at h
  unfold rayForm reflectedForm
  rw [Real.log_exp, neg_neg, primitive_im, him, ← hre]
  simp only [mul_im, add_re, add_im, neg_re, neg_im, mul_re, ofReal_re, ofReal_im, I_re, I_im] at h
  linarith

theorem reflectedForm_hasDerivAt {θ s : ℝ} (h0 : 0 < θ) (h1 : θ < Real.pi)
    (hs : Real.exp (-5) ≤ s) (hs1 : s ≤ 1) :
    HasDerivAt (reflectedForm θ) (rayIntegrand θ s) s := by
  have hpos : 0 < s := (Real.exp_pos _).trans_le hs
  have hl0 : 0 ≤ -Real.log s := neg_nonneg.mpr (Real.log_nonpos hpos.le hs1)
  have hl5 : -Real.log s ≤ 5 := by
    have := Real.log_le_log (Real.exp_pos _) hs
    rw [Real.log_exp] at this
    linarith
  have hn : ‖((-Real.log s : ℝ) : ℂ) + θ * I‖ ^ 2 < 39 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
    nlinarith [Real.pi_lt_d2]
  have hN := rayNorm_pos h0 h1 s
  have hN' : (rayNorm θ s : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  have hl : HasDerivAt (fun s : ℝ => ((-Real.log s : ℝ) : ℂ) + θ * I) ((-s⁻¹ : ℝ) : ℂ) s :=
    ((Real.hasDerivAt_log hpos.ne').neg.ofReal_comp).add_const _
  have g1 := hasDerivAt_im ((primitive_hasDerivAt hn).comp s hl)
  have hNd : HasDerivAt (rayNorm θ) (-(2 * Real.cos θ) + 2 * s) s := by
    have := ((((hasDerivAt_id s).const_mul 2).mul_const (Real.cos θ)).const_sub 1).add
      (hasDerivAt_pow 2 s)
    refine this.congr_deriv ?_
    norm_num
  have g2 := ((hNd.log hN.ne').div_const 2).const_mul θ
  refine (g1.sub g2).congr_deriv ?_
  have m := generating_mul hn
  have e : Complex.exp (((-Real.log s : ℝ) : ℂ) + θ * I) = Complex.exp (θ * I) / s := by
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_neg, Real.exp_log hpos]
    push_cast
    field_simp
  rw [e] at m
  have hsc : (Complex.sin θ) ^ 2 + (Complex.cos θ) ^ 2 = 1 := Complex.sin_sq_add_cos_sq _
  have hNe : (rayNorm θ s : ℂ) = 1 - 2 * s * Complex.cos θ + s ^ 2 := by
    unfold rayNorm
    push_cast
    ring
  have hprod : (Complex.exp (θ * I) - s) * (Complex.cos θ - s - Complex.sin θ * I)
      = rayNorm θ s := by
    rw [hNe, exp_mul_I]
    linear_combination -(Complex.sin θ) ^ 2 * I_sq + hsc
  have hgen : generating (((-Real.log s : ℝ) : ℂ) + θ * I) * ((-s⁻¹ : ℝ) : ℂ)
      = ((-(θ * (Real.cos θ - s) - -Real.log s * Real.sin θ) / rayNorm θ s : ℝ) : ℂ) * I
        + ((-(-Real.log s * (Real.cos θ - s) + θ * Real.sin θ) / rayNorm θ s : ℝ) : ℂ) := by
    have m' : generating (((-Real.log s : ℝ) : ℂ) + θ * I) * (Complex.exp (θ * I) - s)
        = s * (((-Real.log s : ℝ) : ℂ) + θ * I) := by
      have : Complex.exp (θ * I) / s - 1 = (Complex.exp (θ * I) - s) / s := by
        field_simp
      rw [this] at m
      field_simp at m
      rw [m]
      ring
    have m2 : generating (((-Real.log s : ℝ) : ℂ) + θ * I) * rayNorm θ s
        = s * (((-Real.log s : ℝ) : ℂ) + θ * I) * (Complex.cos θ - s - Complex.sin θ * I) := by
      rw [← hprod, ← mul_assoc, m']
    set G := generating (((-Real.log s : ℝ) : ℂ) + θ * I)
    refine mul_right_cancel₀ hN' ?_
    have m3 : G * ((-s⁻¹ : ℝ) : ℂ) * rayNorm θ s = -(s : ℂ)⁻¹ * (G * rayNorm θ s) := by
      push_cast
      ring
    rw [m3, m2]
    push_cast
    field_simp
    linear_combination ((θ : ℂ) * Complex.sin θ) * I_sq
  rw [hgen]
  have him : ∀ x y : ℝ, ((x : ℂ) * I + (y : ℂ)).im = x := by
    intro x y
    simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, I_re]
    ring
  rw [him]
  unfold rayIntegrand
  field_simp
  ring

/-- **The integral with `L = -log z = l + i θ`.** -/
theorem ray_reflected {θ v : ℝ} (h0 : 0 < θ) (h1 : θ < Real.pi) (hv0 : Real.exp (-5) ≤ v)
    (hv1 : v ≤ 1) : ∫ s in (0 : ℝ)..v, rayIntegrand θ s
      = θ - Real.log ((1 - v * Real.cos θ) ^ 2 + (v * Real.sin θ) ^ 2) / 2 * θ
        - -Real.log v * θ / 2 + bernoulliIm (-Real.log v) θ := by
  have hu := Real.exp_pos (-5)
  have a1 := ray_integral h0 h1 hu fun s hs => by
    have h3 := small_modulus
    have hN := rayNorm_pos h0 h1 s
    have harg : (rayPoint θ s).arg ^ 2 ≤ Real.pi ^ 2 := by
      rw [sq_le_sq, abs_of_pos Real.pi_pos]
      exact Complex.abs_arg_le_pi _
    have h4 : 1 / 2 ≤ rayNorm θ s := by
      unfold rayNorm
      nlinarith [Real.cos_le_one θ, hs.1, hs.2, sq_nonneg s]
    have h5 : rayNorm θ s ≤ 2 := by
      unfold rayNorm
      nlinarith [Real.neg_one_le_cos θ, hs.1, hs.2]
    have h6 := Real.log_le_sub_one_of_pos hN
    have h7 := Real.one_sub_inv_le_log_of_pos hN
    have h8 : (rayNorm θ s)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ hN (by norm_num)]
      linarith
    rw [rayLog_normSq]
    nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have a2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := Real.exp (-5)) (b := v)
    (f := reflectedForm θ) (f' := rayIntegrand θ) (fun s hs => by
      rw [uIcc_of_le hv0] at hs
      exact reflectedForm_hasDerivAt h0 h1 hs.1 (hs.2.trans hv1))
    (rayIntegrand_integrable h0 h1 _ _)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (rayIntegrand_integrable h0 h1 0 (Real.exp (-5))) (rayIntegrand_integrable h0 h1 _ v), a1, a2,
    reflectedForm_small h0 h1, add_sub_cancel]
  have e : (1 - v * Real.cos θ) ^ 2 + (v * Real.sin θ) ^ 2 = rayNorm θ v := by
    unfold rayNorm
    linear_combination v ^ 2 * Real.sin_sq_add_cos_sq θ
  unfold reflectedForm
  rw [primitive_im, e]
  ring

end

end QED.FourLoop.SetFourA.Num.Eval
end
