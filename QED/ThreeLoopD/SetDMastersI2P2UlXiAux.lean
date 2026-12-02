/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import QED.Polylog.LiN
import QED.TwoLoop.UnitXXiDilog
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Logarithmic weight in the parameter derivative of the mixed moment

Partial fractions and reflection reduce the derivative to two affine
denominators. The affine antiderivative uses the real dilogarithm on
the entire negative axis. Landen's identity gives a bounded argument
in the result.
-/

public section

open Set Real MeasureTheory Filter Topology QED.Polylog QED.TwoLoop.UnitXClose
open scoped Interval

namespace QED.ThreeLoopD

private theorem i2P2Ul_aff_pos {b x : ℝ} (hb : -1 < b) (hx : x ∈ Icc (0 : ℝ) 1) :
    0 < 1 + b * x := by
  rcases le_or_gt 0 b with hn | hn
  · have := hx.1
    positivity
  · nlinarith [mul_nonneg (neg_nonneg.mpr hn.le) (sub_nonneg.mpr hx.2)]

private noncomputable def i2P2Ul_logDivPrim (b x : ℝ) : ℝ :=
  (log x * log (1 + b * x) + dilogI (-(b * x))) / b

private theorem i2P2Ul_logDivPrim_deriv {b x : ℝ} (hb : b ≠ 0) (hx : x ≠ 0)
    (hB : 0 < 1 + b * x) :
    HasDerivAt (i2P2Ul_logDivPrim b) (log x / (1 + b * x)) x := by
  have ha := ((hasDerivAt_id' x).const_mul b).const_add 1
  have hL := ha.log hB.ne'
  have hD := (hasDerivAt_dilogI_of_ne (by linarith : -(b * x) < 1)
    (neg_ne_zero.mpr (mul_ne_zero hb hx))).comp x ((hasDerivAt_id' x).const_mul b).neg
  have h := (((hasDerivAt_log hx).mul hL).add hD).div_const b
  convert h using 1
  · rfl
  · rw [show 1 - -(b * x) = 1 + b * x by ring]
    field_simp
    ring

private theorem i2P2Ul_logDivPrim_zero (b : ℝ) :
    Tendsto (i2P2Ul_logDivPrim b) (𝓝[>] 0) (𝓝 0) := by
  have h := (((hasDerivAt_id' (0 : ℝ)).const_mul b).const_add 1).log (by simp)
  have he : Tendsto (fun x : ℝ => log (1 + b * x) / x) (𝓝[>] 0) (𝓝 b) := by
    have hs := h.tendsto_slope_zero
    simp only [zero_add, sub_zero, mul_zero, add_zero, log_one, smul_eq_mul, mul_one, div_one] at hs
    refine (hs.mono_left (nhdsWithin_mono _ ?_)).congr (fun x => ?_)
    · exact fun x hx => (show (0 : ℝ) < x from hx).ne'
    · rw [inv_mul_eq_div]
  have hl : Tendsto (fun x : ℝ => x * log x) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_mul] using
      (continuous_mul_log.continuousAt (x := (0 : ℝ))).continuousWithinAt.tendsto
  have hd : Tendsto (dilogI ∘ fun x : ℝ => -(b * x)) (𝓝[>] 0) (𝓝 0) := by
    have hi : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have ha : Tendsto (fun x : ℝ => -(b * x)) (𝓝[>] 0) (𝓝 0) := by
      simpa only [mul_zero, neg_zero] using (hi.const_mul b).neg
    simpa only [dilogI_zero] using
      ((hasDerivAt_dilogI (show (0 : ℝ) < 1 by norm_num)).continuousAt.tendsto.comp ha)
  have ht := ((hl.mul he).add hd).div_const b
  simp only [zero_mul, add_zero, zero_div] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  unfold i2P2Ul_logDivPrim
  simp only [Function.comp_apply]
  rw [mul_comm x (log x), mul_assoc, mul_div_cancel₀ _ hx.ne']

private theorem i2P2Ul_log_affine_den_lint {b : ℝ} (hb : -1 < b) :
    IntervalIntegrable (fun x : ℝ => log x / (1 + b * x)) volume 0 1 :=
  by
    have hc : ContinuousOn (fun x : ℝ => (1 + b * x)⁻¹) [[0, 1]] :=
      (by fun_prop : ContinuousOn (fun x : ℝ => 1 + b * x) [[0, 1]]).inv₀
        (fun x hx => (i2P2Ul_aff_pos hb (by simpa only [uIcc_of_le zero_le_one] using hx)).ne')
    simpa only [div_eq_mul_inv] using intervalIntegral.intervalIntegrable_log'.mul_continuousOn hc

private theorem integral_i2P2Ul_log_affine_den {b : ℝ} (hb : -1 < b) (hb0 : b ≠ 0) :
    ∫ x in (0 : ℝ)..1, log x / (1 + b * x) = dilogI (-b) / b := by
  have h1 := i2P2Ul_logDivPrim_deriv hb0 one_ne_zero (i2P2Ul_aff_pos hb ⟨zero_le_one, le_rfl⟩)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one
    (fun x hx => i2P2Ul_logDivPrim_deriv hb0 hx.1.ne' (i2P2Ul_aff_pos hb (Ioo_subset_Icc_self hx)))
    (i2P2Ul_log_affine_den_lint hb) (i2P2Ul_logDivPrim_zero b)
    h1.continuousAt.continuousWithinAt.tendsto]
  simp [i2P2Ul_logDivPrim]

private theorem i2P2Ul_reflect_interval (f : ℝ → ℝ) :
    ∫ x in (0 : ℝ)..1, f (1 - x) = ∫ x in (0 : ℝ)..1, f x := by
  simpa only [sub_self, sub_zero] using intervalIntegral.integral_comp_sub_left f 1
    (a := 0) (b := 1)

private theorem i2P2Ul_log_div_one_sub {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    ∫ x in (0 : ℝ)..1, log x / (1 - p * x) = -Li₂ p / p := by
  have h := integral_i2P2Ul_log_affine_den (b := -p) (by linarith [hp.2])
    (neg_ne_zero.mpr hp.1.ne')
  simpa only [neg_mul, ← sub_eq_add_neg, neg_neg, div_neg_eq_neg_div, neg_div,
    dilogI_eq_Li₂ ⟨by linarith [hp.1], hp.2⟩] using h

private theorem i2P2Ul_log_one_sub_div_one_sub {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    ∫ x in (0 : ℝ)..1, log (1 - x) / (1 - p * x) =
      (-Li₂ p - log (1 - p)^2 / 2) / p := by
  have h0 := hp.1
  have h1 : 0 < 1 - p := sub_pos.mpr hp.2
  have hq := div_pos h0 h1
  rw [← i2P2Ul_reflect_interval (fun x => log (1 - x) / (1 - p * x))]
  simp only [sub_sub_cancel]
  have he (x : ℝ) :
      log x / (1 - p * (1 - x)) =
        (1 - p)⁻¹ * (log x / (1 + (p / (1 - p)) * x)) := by
    rw [show 1 - p * (1 - x) = (1 - p) * (1 + p / (1 - p) * x) by field_simp; ring,
      div_eq_mul_inv, mul_inv_rev]
    simp only [div_eq_mul_inv]
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul,
    integral_i2P2Ul_log_affine_den (by linarith : -1 < p / (1 - p)) hq.ne',
    QED.TwoLoop.UnitXXi.dilogI_neg_div_one_sub hp]
  field_simp

private theorem i2P2Ul_log_k_den_lint {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    IntervalIntegrable (fun x : ℝ => log (x * (1 - x)) / (1 - p * x)) volume 0 1 := by
  have hl := intervalIntegral.intervalIntegrable_log' (a := 0) (b := 1)
  have hr : IntervalIntegrable (fun x : ℝ => log (1 - x)) volume 0 1 := by
    simpa only [sub_self, sub_zero] using (hl.comp_sub_left 1).symm
  have hc : ContinuousOn (fun x : ℝ => (1 - p * x)⁻¹) [[0, 1]] :=
    (by fun_prop : ContinuousOn (fun x : ℝ => 1 - p * x) [[0, 1]]).inv₀ (fun x hx => by
      simpa only [neg_mul, ← sub_eq_add_neg] using
        (i2P2Ul_aff_pos (b := -p) (by linarith [hp.2])
          (by simpa only [uIcc_of_le zero_le_one] using hx)).ne')
  have he := (hl.add hr).mul_continuousOn hc
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at he ⊢
  refine he.congr_fun (fun x hx => ?_) measurableSet_Ioo
  rw [log_mul hx.1.ne' (sub_pos.mpr hx.2).ne', div_eq_mul_inv]

/-- The parameter derivative for the logarithmically weighted simplex integral. -/
theorem integral_i2P2Ul_xi_derivative {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    ∫ ξ in (0 : ℝ)..1, log (ξ * (1 - ξ)) / (1 + p^2 / (1 - p) * (ξ * (1 - ξ))) =
      -(1 - p) * (4 * Li₂ p + log (1 - p)^2) / (p * (2 - p)) := by
  let f (x : ℝ) := log (x * (1 - x)) / (1 - p * x)
  have hf := i2P2Ul_log_k_den_lint hp
  have hr : IntervalIntegrable (fun x => f (1 - x)) volume 0 1 := by
    simpa only [sub_self, sub_zero] using (hf.comp_sub_left 1).symm
  have h1 : 0 < 1 - p := sub_pos.mpr hp.2
  have he (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
      log (x * (1 - x)) / (1 + p^2 / (1 - p) * (x * (1 - x))) =
        (1 - p) / (2 - p) * (f x + f (1 - x)) := by
    have ha : 1 - p * x ≠ 0 := by
      simpa only [neg_mul, ← sub_eq_add_neg] using
        (i2P2Ul_aff_pos (b := -p) (by linarith [hp.2]) (Ioo_subset_Icc_self hx)).ne'
    have hb : 1 - p * (1 - x) ≠ 0 := by
      have hx' : 1 - x ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
      simpa only [neg_mul, ← sub_eq_add_neg] using
        (i2P2Ul_aff_pos (b := -p) (by linarith [hp.2]) hx').ne'
    have he : 1 + p^2 / (1 - p) * (x * (1 - x)) =
        (1 - p * x) * (1 - p * (1 - x)) / (1 - p) := by field_simp; ring
    simp only [f, sub_sub_cancel]
    rw [mul_comm (1 - x) x, he, div_div_eq_mul_div]
    have hsum : (1 - p * x) + (1 - p * (1 - x)) = 2 - p := by ring
    rw [← hsum]
    have hsum' : (1 - p * x) + (1 - p * (1 - x)) ≠ 0 := by rw [hsum]; linarith [hp.2]
    generalize (1 - p * x) = a at ha hsum' ⊢
    generalize (1 - p * (1 - x)) = b at hb hsum' ⊢
    field_simp [ha, hb, hsum']
    ring
  rw [intervalIntegral.integral_congr_Ioo_of_le zero_le_one he,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_add hf hr,
    i2P2Ul_reflect_interval f]
  have hL := intervalIntegral.intervalIntegrable_log' (a := 0) (b := 1)
  have hR : IntervalIntegrable (fun x : ℝ => log (1 - x)) volume 0 1 := by
    simpa only [sub_self, sub_zero] using (hL.comp_sub_left 1).symm
  have hden : ContinuousOn (fun x : ℝ => 1 - p * x) [[0, 1]] := by fun_prop
  have hn x (hx : x ∈ [[(0 : ℝ), 1]]) : 1 - p * x ≠ 0 := by
    simpa only [neg_mul, ← sub_eq_add_neg] using
      (i2P2Ul_aff_pos (b := -p) (by linarith [hp.2])
        (by simpa only [uIcc_of_le zero_le_one] using hx)).ne'
  have I : (∫ x in (0 : ℝ)..1, f x) =
      -Li₂ p / p + (-Li₂ p - log (1 - p)^2 / 2) / p := by
    rw [intervalIntegral.integral_congr_Ioo_of_le zero_le_one (g := fun x =>
          log x / (1 - p * x) + log (1 - x) / (1 - p * x)) (fun x hx => by
        unfold f
        rw [log_mul hx.1.ne' (sub_pos.mpr hx.2).ne', add_div]),
      intervalIntegral.integral_add
        (by simpa only [div_eq_mul_inv, Pi.inv_apply] using hL.mul_continuousOn (hden.inv₀ hn))
        (by simpa only [div_eq_mul_inv, Pi.inv_apply] using hR.mul_continuousOn (hden.inv₀ hn)),
      i2P2Ul_log_div_one_sub hp, i2P2Ul_log_one_sub_div_one_sub hp]
  rw [I]
  have h2 : 2 - p ≠ 0 := by linarith [hp.2]
  field_simp [hp.1.ne', h2]
  ring

end QED.ThreeLoopD
