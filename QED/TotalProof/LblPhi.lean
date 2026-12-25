/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TotalProof.LblConstDefs
import QED.TotalProof.LblPhiRadial
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# The massless triangle function at a triangle with sides `q`, `1` and angle `θ`

`triPhi_eq_sin`: for `0 < q < 1` and `0 < θ < π`,
`triPhi q² 1 s = 2 (∑ qⁿ sin (n θ)/n² - log q ∑ qⁿ sin (n θ)/n) / (q sin θ)` with
`s = 1 - 2 q cos θ + q²`.

In radial coordinates the function is `∫₀¹ (log (1 + a v) - log (q² v (1 - v))) / N(v) dv` with
`a = s - 1` and `N(v) = 1 - 2 q v cos θ + q² v²`. The involution `v ↦ (1 - v)/(1 + a v)` turns the
part with `log (1 + a v) - log (1 - v)` into the part with `-log v`, and the rest follows from the
expansion `sin θ / N(v) = ∑ (q v)ⁿ sin ((n + 1) θ)`.
-/

public section

open MeasureTheory Set

namespace QED.TotalProof.Lbl

/-! ### The expansion of the inverse quadratic -/

/-- The quadratic with the roots `e^{±iθ}/q`. -/
private noncomputable def phiN (q θ v : ℝ) : ℝ := 1 - 2 * q * Real.cos θ * v + q ^ 2 * v ^ 2

private theorem phiN_pos {q θ : ℝ} (hq : 0 < q) (hq1 : q < 1) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    0 < phiN q θ v := by
  have h1 : q * v < 1 := by nlinarith [mul_le_mul_of_nonneg_left hv.2 hq.le]
  have h2 : 0 ≤ (q * v) * (1 - Real.cos θ) :=
    mul_nonneg (mul_nonneg hq.le hv.1) (sub_nonneg.2 (Real.cos_le_one θ))
  have h3 : 0 < (1 - q * v) ^ 2 := pow_pos (sub_pos.2 h1) 2
  unfold phiN
  nlinarith

private theorem hasSum_sin {r θ : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    HasSum (fun n : ℕ => r ^ n * Real.sin (((n : ℝ) + 1) * θ))
      (Real.sin θ / (1 - 2 * r * Real.cos θ + r ^ 2)) := by
  let e : ℂ := ⟨Real.cos θ, Real.sin θ⟩
  have he : ‖(r : ℂ) * e‖ < 1 := by
    have : ‖e‖ = 1 := by
      rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, Complex.sq_norm,
        Complex.normSq_mk]
      nlinarith [Real.sin_sq_add_cos_sq θ]
    rwa [norm_mul, this, mul_one, Complex.norm_real, Real.norm_of_nonneg h0]
  have hpow (n : ℕ) : e ^ n = ⟨Real.cos (n * θ), Real.sin (n * θ)⟩ := by
    have h2 : e = Complex.exp (θ * Complex.I) := by
      rw [Complex.exp_mul_I]
      apply Complex.ext <;> simp [e, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    rw [h2, ← Complex.exp_nat_mul, ← mul_assoc, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
      Complex.exp_mul_I]
    apply Complex.ext <;> simp [← Complex.ofReal_cos, ← Complex.ofReal_sin,
      -Complex.ofReal_mul]
  have h := Complex.hasSum_im ((hasSum_geometric_of_norm_lt_one he).mul_right e)
  have hterm (n : ℕ) : (((r : ℂ) * e) ^ n * e).im = r ^ n * Real.sin (((n : ℝ) + 1) * θ) := by
    rw [mul_pow, mul_assoc, ← pow_succ, hpow, ← Complex.ofReal_pow, Complex.im_ofReal_mul]
    push_cast
    rfl
  have hval : ((1 - (r : ℂ) * e)⁻¹ * e).im = Real.sin θ / (1 - 2 * r * Real.cos θ + r ^ 2) := by
    have hn : Complex.normSq (1 - (r : ℂ) * e) = 1 - 2 * r * Real.cos θ + r ^ 2 := by
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
        Complex.one_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul, e]
      linear_combination r ^ 2 * Real.sin_sq_add_cos_sq θ
    rw [Complex.mul_im, Complex.inv_re, Complex.inv_im, hn]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
      Complex.re_ofReal_mul, Complex.im_ofReal_mul, e]
    ring
  simpa only [hterm, hval] using h

/-! ### Term by term integration -/

/-- Integration of the expansion against a nonnegative weight. -/
private theorem hasSum_weight {q θ : ℝ} (hq : 0 < q) (hq1 : q < 1)
    {ω : ℝ → ℝ} (hω : ∀ v ∈ Ioo (0 : ℝ) 1, 0 ≤ ω v) {c : ℕ → ℝ} (hc : ∀ n, |c n| ≤ 1)
    (hi : ∀ n : ℕ, IntegrableOn (fun v => v ^ n * ω v) (Ioo 0 1))
    (hval : ∀ n : ℕ, ∫ v in Ioo (0 : ℝ) 1, v ^ n * ω v = c n) :
    HasSum (fun n : ℕ => q ^ (n + 1) * Real.sin (((n : ℝ) + 1) * θ) * c n)
      (q * Real.sin θ * ∫ v in Ioo (0 : ℝ) 1, ω v / phiN q θ v) := by
  let F : ℕ → ℝ → ℝ := fun n v => q ^ (n + 1) * Real.sin (((n : ℝ) + 1) * θ) * (v ^ n * ω v)
  have hFi (n : ℕ) : Integrable (F n) (volume.restrict (Ioo 0 1)) := (hi n).const_mul _
  have hnorm (n : ℕ) : ∫ v in Ioo (0 : ℝ) 1, ‖F n v‖ =
      |q ^ (n + 1) * Real.sin (((n : ℝ) + 1) * θ)| * c n := by
    rw [← hval n, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun v hv => ?_
    dsimp only [F]
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg
      (mul_nonneg (pow_nonneg hv.1.le n) (hω v hv))]
  have hsum : Summable fun n => ∫ v in Ioo (0 : ℝ) 1, ‖F n v‖ := by
    refine Summable.of_norm_bounded (summable_geometric_of_lt_one hq.le hq1) fun n => ?_
    rw [hnorm, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_abs, abs_mul,
      abs_of_pos (pow_pos hq (n + 1))]
    have a := Real.abs_sin_le_one (((n : ℝ) + 1) * θ)
    have b : q ^ (n + 1) ≤ q ^ n := pow_le_pow_of_le_one hq.le hq1.le (Nat.le_succ n)
    have p := pow_pos hq (n + 1)
    calc q ^ (n + 1) * |Real.sin (((n : ℝ) + 1) * θ)| * |c n| ≤ q ^ (n + 1) * 1 * 1 := by
          gcongr
          exact hc n
      _ ≤ q ^ n := by rwa [mul_one, mul_one]
  have h := hasSum_integral_of_summable_integral_norm hFi hsum
  have hterm (n : ℕ) : ∫ v in Ioo (0 : ℝ) 1, F n v =
      q ^ (n + 1) * Real.sin (((n : ℝ) + 1) * θ) * c n := by
    rw [← hval n, ← integral_const_mul]
  have htot : ∫ v in Ioo (0 : ℝ) 1, ∑' n, F n v =
      q * Real.sin θ * ∫ v in Ioo (0 : ℝ) 1, ω v / phiN q θ v := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun v hv => ?_
    have h2 := (hasSum_sin (θ := θ) (mul_nonneg hq.le hv.1.le)
      (show q * v < 1 by nlinarith [mul_lt_mul_of_pos_left hv.2 hq])).mul_left (q * ω v)
    have h3 : HasSum (fun n => F n v)
        (q * ω v * (Real.sin θ / (1 - 2 * (q * v) * Real.cos θ + (q * v) ^ 2))) := by
      refine h2.congr_fun fun n => ?_
      dsimp only [F]
      rw [mul_pow, pow_succ]
      ring
    rw [h3.tsum_eq, phiN, show 1 - 2 * (q * v) * Real.cos θ + (q * v) ^ 2 =
      1 - 2 * q * Real.cos θ * v + q ^ 2 * v ^ 2 by ring]
    ring
  simpa only [hterm, htot] using h

private theorem integral_pow_Ioo (n : ℕ) : ∫ v in Ioo (0 : ℝ) 1, v ^ n * 1 = 1 / ((n : ℝ) + 1) := by
  simp only [mul_one]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one, integral_pow]
  simp

private theorem integrable_log : IntegrableOn Real.log (Ioo 0 1) :=
  ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
    intervalIntegral.intervalIntegrable_log').mono_set Ioo_subset_Ioc_self

private theorem integrable_pow_log (n : ℕ) :
    IntegrableOn (fun v : ℝ => v ^ n * -Real.log v) (Ioo 0 1) := by
  refine integrable_log.neg.bdd_mul (c := 1) (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
  rw [Real.norm_of_nonneg (pow_nonneg hv.1.le n)]
  exact pow_le_one₀ hv.1.le hv.2.le

private theorem integral_pow_log (n : ℕ) :
    ∫ v in Ioo (0 : ℝ) 1, v ^ n * -Real.log v = 1 / ((n : ℝ) + 1) ^ 2 := by
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  have hc : Continuous fun v : ℝ => v ^ (n + 1) / ((n : ℝ) + 1) ^ 2 -
      v ^ n * (v * Real.log v) / ((n : ℝ) + 1) :=
    ((continuous_pow _).div_const _).sub
      (((continuous_pow n).mul Real.continuous_mul_log).div_const _)
  have hd (v : ℝ) (hv : v ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt (fun v : ℝ => v ^ (n + 1) / ((n : ℝ) + 1) ^ 2 -
        v ^ n * (v * Real.log v) / ((n : ℝ) + 1)) (v ^ n * -Real.log v) v := by
    have h1 := (hasDerivAt_pow (n + 1) v).div_const (((n : ℝ) + 1) ^ 2)
    have h2 := ((hasDerivAt_pow (n + 1) v).mul (Real.hasDerivAt_log hv.1.ne')).div_const
      ((n : ℝ) + 1)
    have h3 := h1.sub h2
    refine (h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)).congr_deriv ?_
    · simp only [Pi.sub_apply, Pi.mul_apply]
      ring
    · have := hv.1.ne'
      push_cast
      field_simp
      ring
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hc.continuousOn hd
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 (integrable_pow_log n))]
  simp

/-- `∫₀¹ dv / N(v) = ∑ qⁿ sin (n θ)/n / (q sin θ)`. -/
private theorem integral_sinOne {q θ : ℝ} (hq : 0 < q) (hq1 : q < 1) :
    q * Real.sin θ * ∫ v in Ioo (0 : ℝ) 1, 1 / phiN q θ v = sinOne q θ := by
  have h := hasSum_weight (θ := θ) hq hq1 (ω := fun _ => 1) (c := fun n => 1 / ((n : ℝ) + 1))
    (fun _ _ => zero_le_one) (fun n => ?_) (fun n => ?_) integral_pow_Ioo
  · rw [← h.tsum_eq, sinOne]
    exact tsum_congr fun n => mul_one_div _ _
  · rw [abs_of_nonneg (by positivity)]
    exact div_le_one_of_le₀ (by linarith [n.cast_nonneg (α := ℝ)]) (by positivity)
  · exact (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioo_subset_Icc_self

/-- `∫₀¹ -log v / N(v) dv = ∑ qⁿ sin (n θ)/n² / (q sin θ)`. -/
private theorem integral_sinTwo {q θ : ℝ} (hq : 0 < q) (hq1 : q < 1) :
    q * Real.sin θ * ∫ v in Ioo (0 : ℝ) 1, -Real.log v / phiN q θ v = sinTwo q θ := by
  have h := hasSum_weight (θ := θ) hq hq1 (ω := fun v => -Real.log v)
    (c := fun n => 1 / ((n : ℝ) + 1) ^ 2)
    (fun v hv => neg_nonneg.2 (Real.log_nonpos hv.1.le hv.2.le)) (fun n => ?_)
    integrable_pow_log integral_pow_log
  · rw [← h.tsum_eq, sinTwo]
    exact tsum_congr fun n => mul_one_div _ _
  · rw [abs_of_nonneg (by positivity)]
    exact div_le_one_of_le₀ (one_le_pow₀ (by linarith [n.cast_nonneg (α := ℝ)])) (by positivity)

/-! ### The involution -/

section Involution

variable {q θ : ℝ}

private theorem sideSq_pos (hq : 0 < q) (hq1 : q < 1) : 0 < sideSq q θ := by
  have := phiN_pos (θ := θ) hq hq1 (v := 1) ⟨zero_le_one, le_rfl⟩
  unfold phiN at this
  unfold sideSq
  linarith

private theorem lin_pos (hq : 0 < q) (hq1 : q < 1) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    0 < 1 - v + sideSq q θ * v := by
  have h := sideSq_pos (θ := θ) hq hq1
  rcases hv.1.eq_or_lt with h0 | h0
  · rw [← h0]; norm_num
  · nlinarith [mul_pos h h0, hv.2]

/-- The part of the integrand which the involution maps to `-log v / N(v)`. -/
private theorem integral_involution (hq : 0 < q) (hq1 : q < 1) :
    IntegrableOn (fun v => (Real.log (1 - v + sideSq q θ * v) - Real.log (1 - v)) / phiN q θ v)
        (Ioo 0 1) ∧
      ∫ v in Ioo (0 : ℝ) 1,
          (Real.log (1 - v + sideSq q θ * v) - Real.log (1 - v)) / phiN q θ v =
        ∫ v in Ioo (0 : ℝ) 1, -Real.log v / phiN q θ v := by
  have hS := sideSq_pos (θ := θ) hq hq1
  let w : ℝ → ℝ := fun v => (1 - v) / (1 - v + sideSq q θ * v)
  have hL (v : ℝ) (hv : v ∈ Ioo (0 : ℝ) 1) : 0 < 1 - v + sideSq q θ * v :=
    lin_pos hq hq1 (Ioo_subset_Icc_self hv)
  have hw (v : ℝ) (hv : v ∈ Ioo (0 : ℝ) 1) : w v ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨div_pos (sub_pos.2 hv.2) (hL v hv), (div_lt_one (hL v hv)).2 ?_⟩
    linarith [mul_pos hS hv.1]
  have hwL (v : ℝ) (hv : v ∈ Ioo (0 : ℝ) 1) : w v * (1 - v + sideSq q θ * v) = 1 - v :=
    div_mul_cancel₀ _ (hL v hv).ne'
  have hww (v : ℝ) (hv : v ∈ Ioo (0 : ℝ) 1) : w (w v) = v := by
    have h1 := (hL v hv).ne'
    have e : 1 - w v + sideSq q θ * w v = sideSq q θ / (1 - v + sideSq q θ * v) := by
      rw [eq_div_iff h1]
      linear_combination (sideSq q θ - 1) * hwL v hv
    change (1 - w v) / (1 - w v + sideSq q θ * w v) = v
    rw [e, div_eq_iff (div_pos hS (hL v hv)).ne', ← mul_div_assoc, eq_div_iff h1]
    linear_combination -hwL v hv
  have hinj : InjOn w (Ioo 0 1) := fun a ha b hb h => by rw [← hww a ha, h, hww b hb]
  have him : w '' Ioo 0 1 = Ioo 0 1 := by
    ext v
    exact ⟨fun ⟨u, hu, h⟩ => h ▸ hw u hu, fun hv => ⟨w v, hw v hv, hww v hv⟩⟩
  have hd (v : ℝ) (hv : v ∈ Ioo (0 : ℝ) 1) :
      HasDerivWithinAt w (-(sideSq q θ / (1 - v + sideSq q θ * v) ^ 2)) (Ioo 0 1) v := by
    have h1 := (hasDerivAt_id v).const_sub 1
    have h2 := h1.add ((hasDerivAt_id v).const_mul (sideSq q θ))
    refine (HasDerivAt.congr_deriv (h1.div h2 (hL v hv).ne') ?_).hasDerivWithinAt
    simp only [id, Pi.add_apply]
    have := (hL v hv).ne'
    field_simp
    ring
  have he (v : ℝ) (hv : v ∈ Ioo (0 : ℝ) 1) :
      |-(sideSq q θ / (1 - v + sideSq q θ * v) ^ 2)| • (-Real.log (w v) / phiN q θ (w v)) =
        (Real.log (1 - v + sideSq q θ * v) - Real.log (1 - v)) / phiN q θ v := by
    have h1 := hL v hv
    have hN := phiN_pos (θ := θ) hq hq1 (Ioo_subset_Icc_self hv)
    have eN : phiN q θ (w v) = sideSq q θ * phiN q θ v / (1 - v + sideSq q θ * v) ^ 2 := by
      rw [eq_div_iff (pow_pos h1 2).ne']
      have h2 := hwL v hv
      generalize w v = z at h2
      unfold phiN
      unfold sideSq at h2 ⊢
      linear_combination (-2 * q * Real.cos θ * (1 - v + (1 - 2 * q * Real.cos θ + q ^ 2) * v) +
        q ^ 2 * (z * (1 - v + (1 - 2 * q * Real.cos θ + q ^ 2) * v) + (1 - v))) * h2
    rw [abs_neg, abs_of_pos (by positivity), eN, smul_eq_mul,
      Real.log_div (sub_pos.2 hv.2).ne' h1.ne']
    field_simp
    ring
  have hint : IntegrableOn (fun v => -Real.log v / phiN q θ v) (Ioo 0 1) := by
    have hc : ContinuousOn (fun v => (phiN q θ v)⁻¹) (Icc 0 1) :=
      ContinuousOn.inv₀ (by unfold phiN; fun_prop) fun v hv => (phiN_pos hq hq1 hv).ne'
    exact (((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).1
      intervalIntegral.intervalIntegrable_log').neg.mul_continuousOn hc isCompact_Icc).mono_set
        Ioo_subset_Icc_self
  have h1 := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hd hinj
    (fun v => -Real.log v / phiN q θ v)
  have h2 := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd hinj
    (fun v => -Real.log v / phiN q θ v)
  rw [him] at h1 h2
  exact ⟨(h1.1 hint).congr_fun he measurableSet_Ioo,
    by rw [h2, setIntegral_congr_fun measurableSet_Ioo he]⟩

end Involution

/-! ### The triangle function -/

/-- **The triangle function** at a triangle with sides `q < 1` and `1` and angle `θ`. -/
theorem triPhi_eq_sin {q θ : ℝ} (hq : 0 < q) (hq1 : q < 1) (hθ : 0 < θ) (hθπ : θ < Real.pi) :
    triPhi (q ^ 2) 1 (sideSq q θ) =
      2 * (sinTwo q θ - Real.log q * sinOne q θ) / (q * Real.sin θ) := by
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ hθπ
  have hS := sideSq_pos (θ := θ) hq hq1
  obtain ⟨hi1, hv1⟩ := integral_involution (θ := θ) hq hq1
  have hc : ContinuousOn (fun v => (phiN q θ v)⁻¹) (Icc 0 1) :=
    ContinuousOn.inv₀ (by unfold phiN; fun_prop) fun v hv => (phiN_pos hq hq1 hv).ne'
  have hi2 : IntegrableOn (fun v => -Real.log v / phiN q θ v) (Ioo 0 1) :=
    (((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).1
      intervalIntegral.intervalIntegrable_log').neg.mul_continuousOn hc isCompact_Icc).mono_set
        Ioo_subset_Icc_self
  have hi3 : IntegrableOn (fun v => 1 / phiN q θ v) (Ioo 0 1) := by
    simp only [one_div]
    exact (hc.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  let g : ℝ → ℝ := fun v => (Real.log (1 - v + sideSq q θ * v) - Real.log (q ^ 2 * (v * (1 - v)))) /
    (1 - v + sideSq q θ * v - q ^ 2 * (v * (1 - v)))
  have hden (v : ℝ) : 1 - v + sideSq q θ * v - q ^ 2 * (v * (1 - v)) = phiN q θ v := by
    unfold sideSq phiN; ring
  have hg (v : ℝ) (hv : v ∈ Ioo (0 : ℝ) 1) :
      (Real.log (1 - v + sideSq q θ * v) - Real.log (1 - v)) / phiN q θ v +
        -Real.log v / phiN q θ v + -(2 * Real.log q) * (1 / phiN q θ v) = g v := by
    have h1 := sub_pos.2 hv.2
    simp only [g, hden]
    rw [Real.log_mul (pow_pos hq 2).ne' (mul_pos hv.1 h1).ne', Real.log_mul hv.1.ne' h1.ne',
      Real.log_pow]
    push_cast
    ring
  have hgi : IntegrableOn g (Ioo 0 1) :=
    ((hi1.add hi2).add (hi3.const_mul (-(2 * Real.log q)))).congr_fun hg measurableSet_Ioo
  have hKL (v : ℝ) (hv : v ∈ Ioo (0 : ℝ) 1) : 0 < q ^ 2 * (v * (1 - v)) ∧
      q ^ 2 * (v * (1 - v)) < 1 - v + sideSq q θ * v := by
    refine ⟨mul_pos (pow_pos hq 2) (mul_pos hv.1 (sub_pos.2 hv.2)), ?_⟩
    have := phiN_pos (θ := θ) hq hq1 (Ioo_subset_Icc_self hv)
    linarith [hden v]
  have hpos (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (hxy : x + y < 1) :
      0 < formA (q ^ 2) 1 (sideSq q θ) x y := by
    have hz : 0 < 1 - x - y := by linarith
    unfold formA
    positivity
  have hmain : triPhi (q ^ 2) 1 (sideSq q θ) = ∫ v in Ioo (0 : ℝ) 1, g v := by
    refine integral_triangle_eq (f := fun p => 1 / formA (q ^ 2) 1 (sideSq q θ) p.1 p.2)
      (by unfold formA; fun_prop) (fun x y hx hy hxy => (one_div_pos.2 (hpos x y hx hy hxy)).le)
      hgi (fun v hv => ?_) fun v hv => ?_
    · exact div_nonneg (sub_nonneg.2 (Real.log_le_log (hKL v hv).1 (hKL v hv).2.le))
        (sub_nonneg.2 (hKL v hv).2.le)
    · rw [← lintegral_inv_linear (hKL v hv).1 (hKL v hv).2]
      refine setLIntegral_congr_fun measurableSet_Ioo fun ρ hρ => ?_
      have hf : formA (q ^ 2) 1 (sideSq q θ) (ρ * (1 - v)) (ρ * v) =
          ρ * (ρ * (q ^ 2 * (v * (1 - v))) + (1 - ρ) * (1 - v + sideSq q θ * v)) := by
        unfold formA; ring
      dsimp only
      rw [← ENNReal.ofReal_mul hρ.1.le, hf]
      congr 1
      have := hρ.1.ne'
      field_simp
  have h1 := integral_sinOne (θ := θ) hq hq1
  have h2 := integral_sinTwo (θ := θ) hq hq1
  have hi12 : IntegrableOn (fun v => (Real.log (1 - v + sideSq q θ * v) - Real.log (1 - v)) /
      phiN q θ v + -Real.log v / phiN q θ v) (Ioo 0 1) := hi1.add hi2
  rw [hmain, ← setIntegral_congr_fun measurableSet_Ioo hg, integral_add hi12
    (hi3.const_mul _), integral_add hi1 hi2, integral_const_mul, hv1,
    eq_div_iff (mul_pos hq hs).ne', ← h1, ← h2]
  ring

end QED.TotalProof.Lbl

end
