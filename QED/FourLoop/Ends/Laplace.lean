/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Analytic.Basic
import QED.DimReg.CubeMellin
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounds of integrals of exponentials with all derivatives

The integral `lap` is `∫ (A + t B) exp (-S - t R)` with `R ≥ 0`, and `theta` is `t d/dt`.

* `lap_bound`: **a bound `t ^ c`** of the integral and of all derivatives by `theta`;
* `lap_rate`: **the rate `t ^ a` at `t = 0`** for the difference to the value at `0`, and for all
  derivatives by `theta`.
-/

@[expose] public section

open Filter Function MeasureTheory Polynomial Set Topology

namespace QED.FourLoop.Ends

noncomputable section

/-- The operator `t d/dt`. -/
def theta (g : ℝ → ℝ) (t : ℝ) : ℝ := t * deriv g t

/-- The integral. -/
def lap {α : Type} [MeasurableSpace α] (μ : Measure α) (A B S R : α → ℝ) (t : ℝ) : ℝ :=
  ∫ x, (A x + t * B x) * Real.exp (-(S x) - t * R x) ∂μ

variable {α : Type} [MeasurableSpace α] {μ : Measure α} {A B S R h : α → ℝ}
variable {I : Set ℝ} {p q : ℝ[X]}

/-- The pointwise majorant with half of the exponential decay. -/
private def envelope (A B S R : α → ℝ) (t : ℝ) (x : α) : ℝ :=
  (|A x| + t * |B x|) * Real.exp (-S x - t * R x / 2)

/-- Kernels obtained by applying the Euler differential operator. -/
private def kernel (A B S R : α → ℝ) (p q : ℝ[X]) (t : ℝ) (x : α) : ℝ :=
  (A x * p.eval (t * R x) + t * B x * q.eval (t * R x)) *
    Real.exp (-S x - t * R x)

/-- The polynomial update arising from differentiating the polynomial and the exponential. -/
private def step (p : ℝ[X]) : ℝ[X] := X * (p.derivative - p)

/-- A monomial times the decaying exponential is bounded on the nonnegative half-line. -/
private lemma pow_exp_bound (n : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    y ^ n * Real.exp (-(y / 2)) ≤ 2 ^ n * (n.factorial : ℝ) := by
  have hy' : 0 ≤ y / 2 := by positivity
  have h := Real.pow_div_factorial_le_exp (y / 2) hy' n
  rw [div_le_iff₀ (by positivity), div_pow] at h
  have h' := (div_le_iff₀ (show (0 : ℝ) < 2 ^ n by positivity)).mp h
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  calc
    y ^ n ≤ Real.exp (y / 2) * (n.factorial : ℝ) * 2 ^ n := h'
    _ = _ := by ring

/-- Every polynomial admits a uniform bound after multiplication by the half-decay factor. -/
private lemma polynomial_exp_bound (p : ℝ[X]) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ≥ 0, |p.eval y| * Real.exp (-(y / 2)) ≤ C := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨C, hC, hp⟩ := hp
    obtain ⟨D, hD, hq⟩ := hq
    refine ⟨C + D, add_nonneg hC hD, fun y hy => ?_⟩
    rw [eval_add]
    calc
      |p.eval y + q.eval y| * Real.exp (-(y / 2)) ≤
          (|p.eval y| + |q.eval y|) * Real.exp (-(y / 2)) :=
        mul_le_mul_of_nonneg_right (abs_add_le _ _) (Real.exp_pos _).le
      _ ≤ C + D := by rw [add_mul]; exact add_le_add (hp y hy) (hq y hy)
  | monomial n a =>
    refine ⟨|a| * (2 ^ n * (n.factorial : ℝ)), by positivity, fun y hy => ?_⟩
    rw [eval_monomial, abs_mul, abs_of_nonneg (pow_nonneg hy _), mul_assoc]
    exact mul_le_mul_of_nonneg_left (pow_exp_bound n hy) (abs_nonneg _)

/-- Replacing half decay by full decay preserves the polynomial bound. -/
private lemma full_exp_bound {p : ℝ[X]} {y C : ℝ} (hy : 0 ≤ y)
    (h : |p.eval y| * Real.exp (-(y / 2)) ≤ C) :
    |p.eval y| * Real.exp (-y) ≤ C :=
  (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith))
    (abs_nonneg (p.eval y))).trans h

/-- Two coefficient bounds give a bound for any linear combination. -/
private lemma abs_linear_le (a b : ℝ) {u v e P Q : ℝ} (he : 0 ≤ e)
    (hp : |u| * e ≤ P) (hq : |v| * e ≤ Q) :
    |(a * u + b * v) * e| ≤ |a| * P + |b| * Q := by
  rw [abs_mul, abs_of_nonneg he]
  calc
    |a * u + b * v| * e ≤ (|a * u| + |b * v|) * e :=
      mul_le_mul_of_nonneg_right (abs_add_le _ _) he
    _ = |a| * (|u| * e) + |b| * (|v| * e) := by simp only [abs_mul]; ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hp (abs_nonneg a))
      (mul_le_mul_of_nonneg_left hq (abs_nonneg b))

omit [MeasurableSpace α] in
/-- Each polynomial kernel is bounded by a constant times the half-decay envelope. -/
private lemma kernel_bound (p q : ℝ[X]) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t x, 0 ≤ t → 0 ≤ R x →
      ‖kernel A B S R p q t x‖ ≤ C * envelope A B S R t x := by
  obtain ⟨P, hP, hp⟩ := polynomial_exp_bound p
  obtain ⟨Q, hQ, hq⟩ := polynomial_exp_bound q
  refine ⟨max P Q, hP.trans (le_max_left _ _), fun t x ht hx => ?_⟩
  have he : Real.exp (-S x - t * R x) =
      Real.exp (-(t * R x / 2)) * Real.exp (-S x - t * R x / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hy := mul_nonneg ht hx
  rw [Real.norm_eq_abs, kernel, he, ← mul_assoc, abs_mul,
    abs_of_nonneg (Real.exp_pos (-S x - t * R x / 2)).le]
  refine (mul_le_mul_of_nonneg_right
    (abs_linear_le (A x) (t * B x) (Real.exp_pos _).le
      ((hp _ hy).trans (le_max_left P Q)) ((hq _ hy).trans (le_max_right P Q)))
    (Real.exp_pos _).le).trans_eq ?_
  rw [abs_mul, abs_of_nonneg ht, envelope]
  ring

/-- The linear amplitude at a bounded parameter is controlled by its value at a positive one. -/
private lemma amplitude_le (A B : ℝ) {r u v : ℝ} (hr : 0 < r)
    (hu : 0 ≤ u) (hv : v ≤ u) :
    |A| + v * |B| ≤ (1 + u / r) * (|A| + r * |B|) := by
  have h₁ := mul_nonneg (div_nonneg hu hr.le) (abs_nonneg A)
  have h₂ := mul_le_mul_of_nonneg_right hv (abs_nonneg B)
  have h₃ := mul_nonneg hr.le (abs_nonneg B)
  have h₄ : u / r * r = u := div_mul_cancel₀ _ hr.ne'
  calc
    |A| + v * |B| ≤ |A| + u * |B| := add_le_add_right h₂ _
    _ ≤ (1 + u / r) * (|A| + r * |B|) := by
      rw [add_mul, one_mul, mul_add, ← mul_assoc, h₄]
      linarith

omit [MeasurableSpace α] in
/-- An earlier positive parameter gives a common envelope over a bounded interval. -/
private lemma envelope_le {r t u : ℝ} {x : α} (hr : 0 < r) (hrt : r ≤ t)
    (htu : t ≤ u) (hx : 0 ≤ R x) :
    envelope A B S R t x ≤ (1 + u / r) * envelope A B S R r x := by
  have ht := hr.le.trans hrt
  have hu := ht.trans htu
  have h₁ := amplitude_le (A x) (B x) hr hu htu
  have h₂ : Real.exp (-S x - t * R x / 2) ≤ Real.exp (-S x - r * R x / 2) := by
    apply Real.exp_le_exp.mpr
    linarith [mul_le_mul_of_nonneg_right hrt hx]
  unfold envelope
  rw [← mul_assoc]
  exact mul_le_mul h₁ h₂ (Real.exp_pos _).le
    (mul_nonneg (by positivity) (add_nonneg (abs_nonneg _) (mul_nonneg hr.le (abs_nonneg _))))

/-- Every point of an open positive set has an earlier point in the same set. -/
private lemma earlier_parameter (hI : IsOpen I) (hpos : I ⊆ Ioi (0 : ℝ))
    {t : ℝ} (ht : t ∈ I) : ∃ r ∈ I, 0 < r ∧ r < t := by
  obtain ⟨l, u, hlu, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hI.mem_nhds ht)
  obtain ⟨r, hlr, hrt⟩ := exists_between hlu.1
  have hr := hsub ⟨hlr, hrt.trans hlu.2⟩
  exact ⟨r, hr, hpos hr, hrt⟩

/-- Each kernel is measurable in the integration variable. -/
private lemma kernel_measurable (hA : Measurable A) (hB : Measurable B)
    (hS : Measurable S) (hR : Measurable R) (p q : ℝ[X]) (t : ℝ) :
    Measurable (kernel A B S R p q t) := by
  have hp : Measurable (fun y : ℝ => p.eval y) := p.continuous.measurable
  have hq : Measurable (fun y : ℝ => q.eval y) := q.continuous.measurable
  unfold kernel
  fun_prop

omit [MeasurableSpace α] in
/-- The ordinary derivative is the updated Euler kernel divided by the parameter. -/
private lemma kernel_hasDerivAt {t : ℝ} (ht : t ≠ 0) (x : α) :
    HasDerivAt (fun t => kernel A B S R p q t x)
      (kernel A B S R (step p) (q + step q) t x / t) t := by
  have hy : HasDerivAt (fun t => t * R x) (R x) t := by
    simpa using (hasDerivAt_id t).mul_const (R x)
  have hb : HasDerivAt (fun t => t * B x) (B x) t := by
    simpa using (hasDerivAt_id t).mul_const (B x)
  have hp := (p.hasDerivAt (t * R x)).comp t hy
  have hq := (q.hasDerivAt (t * R x)).comp t hy
  have he := ((hy.const_sub (-S x)).exp)
  refine (((hp.const_mul (A x)).add (hb.mul hq)).mul he).congr_deriv ?_
  simp only [kernel, step, eval_add, eval_mul, eval_X, eval_sub, Function.comp_apply,
    Pi.add_apply, Pi.mul_apply]
  symm
  apply (div_eq_iff ht).2
  ring

/-- The half-decay envelope is integrable whenever it has an integrable majorant. -/
private lemma envelope_integrable (hA : Measurable A) (hB : Measurable B)
    (hS : Measurable S) (hR : Measurable R) {t : ℝ} (ht : 0 ≤ t)
    (hh : Integrable h μ) (hdom : ∀ᵐ x ∂μ, envelope A B S R t x ≤ h x) :
    Integrable (envelope A B S R t) μ := by
  have hm : Measurable (envelope A B S R t) := by unfold envelope; fun_prop
  refine hh.mono' hm.aestronglyMeasurable ?_
  filter_upwards [hdom] with x hx
  rw [Real.norm_of_nonneg]
  · exact hx
  · unfold envelope
    exact mul_nonneg (add_nonneg (abs_nonneg _) (mul_nonneg ht (abs_nonneg _)))
      (Real.exp_pos _).le

/-- Integrability of the envelope implies integrability of every polynomial kernel. -/
private lemma kernel_integrable (hA : Measurable A) (hB : Measurable B)
    (hS : Measurable S) (hR : Measurable R) (hR₀ : ∀ᵐ x ∂μ, 0 ≤ R x)
    {t : ℝ} (ht : 0 ≤ t) (hdom : Integrable (envelope A B S R t) μ) :
    Integrable (kernel A B S R p q t) μ := by
  obtain ⟨C, -, hC⟩ := kernel_bound (A := A) (B := B) (S := S) (R := R) p q
  refine (hdom.const_mul C).mono' (kernel_measurable hA hB hS hR p q t).aestronglyMeasurable ?_
  filter_upwards [hR₀] with x hx using hC t x ht hx

/-- Differentiating the integral applies the polynomial update under the integral sign. -/
private lemma integral_step (hA : Measurable A) (hB : Measurable B)
    (hS : Measurable S) (hR : Measurable R) (hR₀ : ∀ᵐ x ∂μ, 0 ≤ R x)
    {r t : ℝ} (hr : 0 < r) (hrt : r < t)
    (hrint : Integrable (envelope A B S R r) μ)
    (htint : Integrable (envelope A B S R t) μ) :
    theta (fun s => ∫ x, kernel A B S R p q s x ∂μ) t =
      ∫ x, kernel A B S R (step p) (q + step q) t x ∂μ := by
  let F := kernel A B S R (step p) (q + step q)
  obtain ⟨C, hC, hkernel⟩ :=
    kernel_bound (A := A) (B := B) (S := S) (R := R) (step p) (q + step q)
  let u := t + 1
  have ht : 0 < t := hr.trans hrt
  have htu : t < u := by dsimp [u]; linarith
  have hmeas (s : ℝ) := (kernel_measurable hA hB hS hR p q s).aestronglyMeasurable (μ := μ)
  have hmeas' : AEStronglyMeasurable (fun x => F t x / t) μ :=
    ((kernel_measurable hA hB hS hR (step p) (q + step q) t).div_const _).aestronglyMeasurable
  have hbound : ∀ᵐ x ∂μ, ∀ s ∈ Ioo r u,
      ‖F s x / s‖ ≤ (C / r * (1 + u / r)) * envelope A B S R r x := by
    filter_upwards [hR₀] with x hx s hs
    have hs' : 0 < s := hr.trans hs.1
    rw [norm_div, Real.norm_of_nonneg hs'.le]
    calc
      ‖F s x‖ / s ≤ ‖F s x‖ / r := div_le_div_of_nonneg_left (norm_nonneg _) hr hs.1.le
      _ ≤ (C * envelope A B S R s x) / r :=
        div_le_div_of_nonneg_right (hkernel s x hs'.le hx) hr.le
      _ ≤ (C * ((1 + u / r) * envelope A B S R r x)) / r :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (envelope_le hr hs.1.le hs.2.le hx) hC) hr.le
      _ = _ := by ring
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F' := fun s x => F s x / s)
    (Ioo_mem_nhds hrt htu) (Eventually.of_forall hmeas)
    (kernel_integrable hA hB hS hR hR₀ ht.le htint) hmeas' hbound
    (hrint.const_mul _) (ae_of_all _ fun x s hs => kernel_hasDerivAt
      (p := p) (q := q) (hr.trans (mem_Ioo.mp hs).1).ne' x)).2
  rw [theta, hd.deriv, integral_div, mul_div_cancel₀ _ ht.ne']

/-- The polynomial multiplying the constant part of the amplitude. -/
private def constantPolynomial : ℕ → ℝ[X]
  | 0 => 1
  | n + 1 => step (constantPolynomial n)

/-- The polynomial multiplying the linear part of the amplitude. -/
private def linearPolynomial : ℕ → ℝ[X]
  | 0 => 1
  | n + 1 => linearPolynomial n + step (linearPolynomial n)

/-- The Euler iterates on the open set are integrals of the recursively updated kernels. -/
private lemma iterate_integral (hA : Measurable A) (hB : Measurable B)
    (hS : Measurable S) (hR : Measurable R) (hR₀ : ∀ᵐ x ∂μ, 0 ≤ R x)
    (hI : IsOpen I) (hpos : I ⊆ Ioi (0 : ℝ))
    (hint : ∀ t ∈ I, Integrable (envelope A B S R t) μ) (n : ℕ) :
    EqOn (theta^[n] (lap μ A B S R))
      (fun t => ∫ x, kernel A B S R (constantPolynomial n) (linearPolynomial n) t x ∂μ) I := by
  induction n with
  | zero =>
    intro t _
    simp [constantPolynomial, linearPolynomial, lap, kernel]
  | succ n ih =>
    intro t ht
    obtain ⟨r, hrI, hr, hrt⟩ := earlier_parameter hI hpos ht
    have he := (eventuallyEq_of_mem (hI.mem_nhds ht) ih).deriv_eq
    rw [iterate_succ_apply']
    calc
      _ = theta
          (fun s =>
            ∫ x, kernel A B S R (constantPolynomial n) (linearPolynomial n) s x ∂μ) t :=
        congrArg (t * ·) he
      _ = _ := integral_step hA hB hS hR hR₀ hr hrt (hint r hrI) (hint t ht)

/-- The complex extension of the original Laplace kernel. -/
private def complexKernel (A B S R : α → ℝ) (z : ℂ) (x : α) : ℂ :=
  ((A x : ℂ) + z * (B x : ℂ)) * Complex.exp (-(S x : ℂ) - z * (R x : ℂ))

omit [MeasurableSpace α] in
/-- A strip bounded in real part below and in norm above has a common integrable majorant. -/
private lemma complex_kernel_bound {r u : ℝ} {z : ℂ} {x : α}
    (hr : 0 < r) (hz : r ≤ z.re) (hzu : ‖z‖ ≤ u) (hx : 0 ≤ R x) :
    ‖complexKernel A B S R z x‖ ≤ (1 + u / r) * envelope A B S R r x := by
  have hu := (norm_nonneg z).trans hzu
  have he : Real.exp (-S x - z.re * R x) ≤ Real.exp (-S x - r * R x / 2) := by
    apply Real.exp_le_exp.mpr
    linarith [mul_le_mul_of_nonneg_right hz hx, mul_nonneg hr.le hx]
  have ha : ‖(A x : ℂ) + z * (B x : ℂ)‖ ≤ |A x| + ‖z‖ * |B x| := by
    simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs] using
      (norm_add_le (A x : ℂ) (z * (B x : ℂ)))
  unfold complexKernel envelope
  rw [norm_mul, Complex.norm_exp, ← mul_assoc]
  simp only [Complex.sub_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re,
    Complex.ofReal_im, mul_zero, sub_zero]
  exact mul_le_mul (ha.trans (amplitude_le (A x) (B x) hr hu hzu)) he
    (Real.exp_pos _).le (by positivity)

/-- The complex integral is holomorphic near positive real points with an earlier envelope. -/
private lemma lap_analyticAt (hA : Measurable A) (hB : Measurable B)
    (hS : Measurable S) (hR : Measurable R) (hR₀ : ∀ᵐ x ∂μ, 0 ≤ R x)
    {r t : ℝ} (hr : 0 < r) (hrt : r < t)
    (hint : Integrable (envelope A B S R r) μ) :
    AnalyticAt ℝ (lap μ A B S R) t := by
  let u := t + 1
  let U : Set ℂ := {z | r < z.re ∧ ‖z‖ < u}
  have hU : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt continuous_norm continuous_const)
  have ht : (t : ℂ) ∈ U := by
    change r < (t : ℂ).re ∧ ‖(t : ℂ)‖ < t + 1
    simp only [Complex.ofReal_re, Complex.norm_real, Real.norm_of_nonneg (hr.trans hrt).le]
    exact ⟨hrt, by linarith⟩
  have hmeas (z : ℂ) : Measurable (complexKernel A B S R z) := by
    unfold complexKernel
    fun_prop
  have hd : DifferentiableOn ℂ (fun z => ∫ x, complexKernel A B S R z x ∂μ) U := by
    intro z hz
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hz)
    refine (QED.DimReg.differentiableAt_integral_of_holomorphic hε (hint.const_mul (1 + u / r))
      (fun w _ => (hmeas w).aestronglyMeasurable) ?_ ?_).differentiableWithinAt
    · filter_upwards [hR₀] with x hx w hw
      have hw' : r < w.re ∧ ‖w‖ < u := hsub hw
      exact complex_kernel_bound hr hw'.1.le hw'.2.le hx
    · exact ae_of_all _ fun x => by unfold complexKernel; fun_prop
  refine ((hd.analyticOnNhd hU (t : ℂ) ht).re_ofReal).congr (Eventually.of_forall fun s => ?_)
  have he : ∫ x, complexKernel A B S R (s : ℂ) x ∂μ =
      ((lap μ A B S R s : ℝ) : ℂ) := by
    rw [lap, ← integral_complex_ofReal]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by simp [complexKernel, Complex.ofReal_exp]
  change (∫ x, complexKernel A B S R (s : ℂ) x ∂μ).re = _
  rw [he, Complex.ofReal_re]

/-- An almost-everywhere rate bound transfers to the integral. -/
private lemma integral_bound (hh : Integrable h μ) {f : α → ℝ} {C w : ℝ}
    (hdom : ∀ᵐ x ∂μ, ‖f x‖ ≤ (C * w) * h x) :
    |∫ x, f x ∂μ| ≤ (C * ∫ x, h x ∂μ) * w := by
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hh.const_mul (C * w)) hdom).trans_eq ?_
  rw [integral_const_mul]
  ring

/-- The weight for the fractional moment assumption at the zero endpoint. -/
private def momentEnvelope (A B S R : α → ℝ) (a : ℝ) (x : α) : ℝ :=
  (|A x| + |B x|) * (1 + R x ^ a) * Real.exp (-S x)

omit [MeasurableSpace α] in
/-- The fractional moment controls the half-decay envelope throughout the closed unit interval. -/
private lemma envelope_le_moment {a t : ℝ} {x : α}
    (ht : 0 ≤ t) (ht₁ : t ≤ 1) (hx : 0 ≤ R x) :
    envelope A B S R t x ≤ momentEnvelope A B S R a x := by
  have he : Real.exp (-S x - t * R x / 2) ≤ Real.exp (-S x) := by
    apply Real.exp_le_exp.mpr
    have htR : 0 ≤ t * R x := mul_nonneg ht hx
    linarith
  have hb : t * |B x| ≤ |B x| := mul_le_of_le_one_left (abs_nonneg _) ht₁
  unfold envelope momentEnvelope
  calc
    _ ≤ (|A x| + |B x|) * Real.exp (-S x) :=
      mul_le_mul (add_le_add_right hb _) he (Real.exp_pos _).le (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (by positivity)
        (by linarith [Real.rpow_nonneg hx a])) (Real.exp_pos _).le

/-- On the unit interval, a power with exponent at most one dominates the argument. -/
private lemma le_fractional_power {a y : ℝ} (ha : a ≤ 1) (hy : 0 ≤ y) (hy₁ : y ≤ 1) :
    y ≤ y ^ a := by
  rcases hy.eq_or_lt with rfl | hy
  · exact Real.rpow_nonneg le_rfl _
  · simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hy hy₁ ha

/-- The exponential increment is controlled by the fractional power. -/
private lemma exp_neg_sub_one_bound {a y : ℝ} (ha : 0 ≤ a) (ha₁ : a ≤ 1) (hy : 0 ≤ y) :
    |Real.exp (-y) - 1| ≤ y ^ a := by
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hy)))]
  rcases le_total y 1 with hy₁ | hy₁
  · have he := Real.add_one_le_exp (-y)
    linarith [le_fractional_power ha₁ hy hy₁]
  · linarith [Real.one_le_rpow hy₁ ha, Real.exp_pos (-y)]

/-- With zero constant coefficient, full decay gives an additional fractional power. -/
private lemma polynomial_fractional_bound {a : ℝ} (ha : 0 ≤ a) (ha₁ : a ≤ 1)
    (hp : p.eval 0 = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ≥ 0, |p.eval y| * Real.exp (-y) ≤ C * y ^ a := by
  obtain ⟨d, rfl⟩ := X_dvd_iff.mpr ((coeff_zero_eq_eval_zero p).trans hp)
  obtain ⟨P, hP, hp⟩ := polynomial_exp_bound (X * d)
  obtain ⟨D, hD, hd⟩ := polynomial_exp_bound d
  refine ⟨max P D, hP.trans (le_max_left _ _), fun y hy => ?_⟩
  rcases le_total y 1 with hy₁ | hy₁
  · rw [eval_mul, eval_X, abs_mul, abs_of_nonneg hy, mul_assoc]
    calc
      _ ≤ y * D := mul_le_mul_of_nonneg_left (full_exp_bound hy (hd y hy)) hy
      _ ≤ max P D * y ^ a := by
        rw [mul_comm y D]
        exact mul_le_mul (le_max_right _ _) (le_fractional_power ha₁ hy hy₁) hy
          (hD.trans (le_max_right _ _))
  · calc
      _ ≤ P := full_exp_bound hy (hp y hy)
      _ ≤ max P D := le_max_left _ _
      _ ≤ max P D * y ^ a :=
        le_mul_of_one_le_right (hP.trans (le_max_left _ _)) (Real.one_le_rpow hy₁ ha)

omit [MeasurableSpace α] in
/-- The two fractional coefficient bounds combine into the fractional moment majorant. -/
private lemma moment_linear_bound {a t u v C : ℝ} {x : α}
    (ht : 0 ≤ t) (hx : 0 ≤ R x) (hC : 0 ≤ C)
    (hu : |u| ≤ C * (t * R x) ^ a) (hv : |v| ≤ C * t ^ a) :
    ‖(A x * u + B x * v) * Real.exp (-S x)‖ ≤
      (C * t ^ a) * momentEnvelope A B S R a x := by
  have he := (Real.exp_pos (-S x)).le
  have hlinear := abs_linear_le (A x) (B x) he
    (mul_le_mul_of_nonneg_right hu he) (mul_le_mul_of_nonneg_right hv he)
  have hm : |A x| * R x ^ a + |B x| ≤ (|A x| + |B x|) * (1 + R x ^ a) := by
    nlinarith [abs_nonneg (A x), mul_nonneg (abs_nonneg (B x)) (Real.rpow_nonneg hx a)]
  rw [Real.norm_eq_abs]
  calc
    _ ≤ |A x| * (C * (t * R x) ^ a * Real.exp (-S x)) +
        |B x| * (C * t ^ a * Real.exp (-S x)) := hlinear
    _ = (C * t ^ a) * (|A x| * R x ^ a + |B x|) * Real.exp (-S x) := by
      rw [Real.mul_rpow ht hx]
      ring
    _ ≤ _ := by
      unfold momentEnvelope
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm
        (mul_nonneg hC (Real.rpow_nonneg ht _))) he

omit [MeasurableSpace α] in
/-- The difference kernel has a uniform fractional bound at zero. -/
private lemma difference_bound {a t : ℝ} {x : α} (ha : 0 ≤ a) (ha₁ : a ≤ 1)
    (ht : 0 ≤ t) (ht₁ : t ≤ 1) (hx : 0 ≤ R x) :
    ‖kernel A B S R 1 1 t x - kernel A B S R 1 1 0 x‖ ≤
      (1 * t ^ a) * momentEnvelope A B S R a x := by
  have hy := mul_nonneg ht hx
  have hu := exp_neg_sub_one_bound ha ha₁ hy
  have he := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hy)
  have hv : |t * Real.exp (-(t * R x))| ≤ 1 * t ^ a := by
    rw [abs_of_nonneg (mul_nonneg ht (Real.exp_pos _).le), one_mul]
    exact (mul_le_of_le_one_right ht he).trans (le_fractional_power ha₁ ht ht₁)
  have heq : kernel A B S R 1 1 t x - kernel A B S R 1 1 0 x =
      (A x * (Real.exp (-(t * R x)) - 1) + B x * (t * Real.exp (-(t * R x)))) *
        Real.exp (-S x) := by
    simp [kernel, sub_eq_add_neg, Real.exp_add]
    ring
  rw [heq]
  exact moment_linear_bound ht hx zero_le_one (by simpa only [one_mul] using hu) hv

omit [MeasurableSpace α] in
/-- A polynomial kernel with zero constant term in its first polynomial has the fractional rate. -/
private lemma kernel_fractional_bound {a : ℝ} (ha : 0 ≤ a) (ha₁ : a ≤ 1)
    (hp : p.eval 0 = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t x, 0 ≤ t → t ≤ 1 → 0 ≤ R x →
      ‖kernel A B S R p q t x‖ ≤ (C * t ^ a) * momentEnvelope A B S R a x := by
  obtain ⟨P, hP, hp⟩ := polynomial_fractional_bound ha ha₁ hp
  obtain ⟨Q, hQ, hq⟩ := polynomial_exp_bound q
  refine ⟨max P Q, hP.trans (le_max_left _ _), fun t x ht ht₁ hx => ?_⟩
  have hy := mul_nonneg ht hx
  have heq : kernel A B S R p q t x =
      (A x * (p.eval (t * R x) * Real.exp (-(t * R x))) +
        B x * (t * (q.eval (t * R x) * Real.exp (-(t * R x))))) * Real.exp (-S x) := by
    rw [kernel, sub_eq_add_neg, Real.exp_add]
    ring
  rw [heq]
  refine moment_linear_bound ht hx (hP.trans (le_max_left P Q)) ?_ ?_
  · rw [abs_mul, abs_of_nonneg (Real.exp_pos _).le]
    exact (hp _ hy).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hy _))
  · rw [abs_mul t, abs_mul, abs_of_nonneg ht, abs_of_nonneg (Real.exp_pos _).le]
    calc
      _ ≤ t * Q := mul_le_mul_of_nonneg_left (full_exp_bound hy (hq _ hy)) ht
      _ ≤ max P Q * t ^ a := by
        rw [mul_comm t Q]
        exact mul_le_mul (le_max_right _ _) (le_fractional_power ha₁ ht ht₁) ht
          (hQ.trans (le_max_right _ _))

/-- Every positive Euler order has zero constant coefficient in its first polynomial. -/
private lemma constantPolynomial_eval_zero (n : ℕ) (hn : n ≠ 0) :
    (constantPolynomial n).eval 0 = 0 := by
  cases n with
  | zero => exact (hn rfl).elim
  | succ n => simp [constantPolynomial, step]

/-- The two unit polynomials give the original Laplace integral. -/
private lemma lap_eq_integral :
    lap μ A B S R = fun t => ∫ x, kernel A B S R 1 1 t x ∂μ := by
  funext t
  simp [lap, kernel]

/-- A bound by a power `t ^ c` on an open set of `t > 0`, for all derivatives; the
integral is analytic there. -/
theorem lap_bound :
  ∀ (α : Type) (_ : MeasurableSpace α) (μ : Measure α) (A B S R h : α → ℝ) (I : Set ℝ) (c : ℝ),
    Measurable A → Measurable B → Measurable S → Measurable R → IsOpen I → I ⊆ Ioi 0 →
    (∀ᵐ x ∂μ, 0 ≤ R x) → Integrable h μ →
    (∀ t ∈ I, ∀ᵐ x ∂μ, (|A x| + t * |B x|) * Real.exp (-(S x) - t * R x / 2) ≤ t ^ c * h x) →
    AnalyticOnNhd ℝ (lap μ A B S R) I ∧
      ∀ n : ℕ, ∃ K, ∀ t ∈ I, |theta^[n] (lap μ A B S R) t| ≤ K * t ^ c := by
  intro α _ μ A B S R h I c hA hB hS hR hI hpos hR₀ hh hdom
  have hint (t : ℝ) (ht : t ∈ I) : Integrable (envelope A B S R t) μ :=
    envelope_integrable hA hB hS hR (hpos ht).le (hh.const_mul (t ^ c)) (hdom t ht)
  constructor
  · intro t ht
    obtain ⟨r, hrI, hr, hrt⟩ := earlier_parameter hI hpos ht
    exact lap_analyticAt hA hB hS hR hR₀ hr hrt (hint r hrI)
  · intro n
    obtain ⟨C, hC, hkernel⟩ := kernel_bound (A := A) (B := B) (S := S) (R := R)
      (constantPolynomial n) (linearPolynomial n)
    refine ⟨C * ∫ x, h x ∂μ, fun t ht => ?_⟩
    rw [iterate_integral hA hB hS hR hR₀ hI hpos hint n ht]
    apply integral_bound hh
    filter_upwards [hR₀, hdom t ht] with x hx hxdom
    exact (hkernel t x (hpos ht).le hx).trans
      ((mul_le_mul_of_nonneg_left hxdom hC).trans_eq (mul_assoc _ _ _).symm)

/-- The rate `t ^ a` at `t = 0` for the difference to the value at `0`, and for all
derivatives. -/
theorem lap_rate :
  ∀ (α : Type) (_ : MeasurableSpace α) (μ : Measure α) (A B S R h : α → ℝ) (a : ℝ),
    Measurable A → Measurable B → Measurable S → Measurable R → 0 < a → a ≤ 1 →
    (∀ᵐ x ∂μ, 0 ≤ R x) → Integrable h μ →
    (∀ᵐ x ∂μ, (|A x| + |B x|) * (1 + R x ^ a) * Real.exp (-(S x)) ≤ h x) →
    (∃ K, ∀ t ∈ Ioo (0 : ℝ) 1, |lap μ A B S R t - lap μ A B S R 0| ≤ K * t ^ a) ∧
      ∀ n : ℕ, n ≠ 0 → ∃ K, ∀ t ∈ Ioo (0 : ℝ) 1, |theta^[n] (lap μ A B S R) t| ≤ K * t ^ a
 := by
  intro α _ μ A B S R h a hA hB hS hR ha ha₁ hR₀ hh hdom
  have hint (t : ℝ) (ht : 0 ≤ t) (ht₁ : t ≤ 1) : Integrable (envelope A B S R t) μ := by
    apply envelope_integrable hA hB hS hR ht hh
    filter_upwards [hR₀, hdom] with x hx hxm
    exact (envelope_le_moment ht ht₁ hx).trans hxm
  constructor
  · refine ⟨1 * ∫ x, h x ∂μ, fun t ht => ?_⟩
    have hkt := kernel_integrable (p := 1) (q := 1) hA hB hS hR hR₀
      ht.1.le (hint t ht.1.le ht.2.le)
    have hk₀ := kernel_integrable (p := 1) (q := 1) hA hB hS hR hR₀
      le_rfl (hint 0 le_rfl zero_le_one)
    rw [lap_eq_integral, ← integral_sub hkt hk₀]
    apply integral_bound hh
    filter_upwards [hR₀, hdom] with x hx hxm
    exact (difference_bound ha.le ha₁ ht.1.le ht.2.le hx).trans
      (mul_le_mul_of_nonneg_left hxm (mul_nonneg zero_le_one (Real.rpow_nonneg ht.1.le a)))
  · intro n hn
    obtain ⟨C, hC, hkernel⟩ := kernel_fractional_bound (A := A) (B := B) (S := S) (R := R)
      (q := linearPolynomial n) ha.le ha₁ (constantPolynomial_eval_zero n hn)
    refine ⟨C * ∫ x, h x ∂μ, fun t ht => ?_⟩
    rw [iterate_integral hA hB hS hR hR₀ isOpen_Ioo (fun _ hs => hs.1)
      (fun s hs => hint s hs.1.le hs.2.le) n ht]
    apply integral_bound hh
    filter_upwards [hR₀, hdom] with x hx hxm
    exact (hkernel t x ht.1.le ht.2.le hx).trans
      (mul_le_mul_of_nonneg_left hxm (mul_nonneg hC (Real.rpow_nonneg ht.1.le a)))

end

end QED.FourLoop.Ends

end
