/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import QED.Polylog.LogLiDiv
import QED.Polylog.LogLogSq
import QED.Polylog.Reflection
import QED.Polylog.ExtraIntegrals

/-!
# Weight-four moments for the constant period of the dotted set (e) master

The crossed dilogarithm moment follows from reflection and the derivative
of the squared dilogarithm. Both rational denominators of the compact scale
are treated as separate absolutely convergent integrals.
-/

public section

open MeasureTheory Set Real Filter Topology QED.Polylog

namespace QED.ThreeLoopE

private theorem i6_integral_square_dilog_deriv :
    IntervalIntegrable (fun x => -log (1 - x) * Li₂ x / x) volume 0 1 ∧
      (∫ x in (0 : ℝ)..1, -log (1 - x) * Li₂ x / x) = π ^ 4 / 72 := by
  have h := intervalIntegrable_and_integral_eq_of_nonneg
    (F := fun x => Li₂ x ^ 2 / 2)
    (f := fun x => -log (1 - x) * Li₂ x / x)
    (fun x hx => by
      refine ((hasDerivAt_Li₂' hx).pow 2 |>.div_const 2).congr_deriv ?_
      ring)
    (fun x hx => by
      have h := neg_nonneg.mpr (log_nonpos (sub_nonneg.mpr hx.2.le) (by linarith [hx.1]))
      exact div_nonneg (mul_nonneg h (Li₂_nonneg hx.1.le)) hx.1.le)
    ((tendsto_Li₂_zero_right.pow 2).div_const 2)
    ((tendsto_Li₂_one_left.pow 2).div_const 2)
  exact ⟨h.1, h.2.trans (by ring)⟩

private theorem i6_crossed_sq_dilog :
    IntervalIntegrable (fun x => log x * Li₂ (1 - x) / (1 - x)) volume 0 1 ∧
      (∫ x in (0 : ℝ)..1, log x * Li₂ (1 - x) / (1 - x)) = -π ^ 4 / 72 := by
  obtain ⟨hi, hv⟩ := i6_integral_square_dilog_deriv
  have he (x : ℝ) :
      log x * Li₂ (1 - x) / (1 - x) = -( -log (1 - (1 - x)) * Li₂ (1 - x) / (1 - x)) := by
    rw [sub_sub_cancel]
    ring
  simp_rw [he]
  refine ⟨?_, ?_⟩
  · simpa only [sub_self, sub_zero, Pi.neg_apply] using (hi.neg.comp_sub_left 1).symm
  · rw [intervalIntegral.integral_neg, intervalIntegral.integral_comp_sub_left
      (fun x => -log (1 - x) * Li₂ x / x) 1, sub_self, sub_zero, hv]
    ring

/-- The crossed logarithm-dilogarithm moment is \(-\zeta(2,2)\). -/
theorem i6_crossed_dilog_moment :
    IntervalIntegrable (fun x => log x * Li₂ x / (1 - x)) volume 0 1 ∧
      (∫ x in (0 : ℝ)..1, log x * Li₂ x / (1 - x)) = -π ^ 4 / 120 := by
  let f (x : ℝ) := (π ^ 2 / 6) * (log x / (1 - x))
  let g (x : ℝ) := log x * Li₂ (1 - x) / (1 - x)
  let h (x : ℝ) := log (1 - x) * log x ^ 2 / (1 - x)
  have he (x : ℝ) (hx : x ∈ uIoo (0 : ℝ) 1) :
      f x - g x - h x = log x * Li₂ x / (1 - x) := by
    rw [uIoo_of_le zero_le_one] at hx
    have e : Li₂ x = π ^ 2 / 6 - log x * log (1 - x) - Li₂ (1 - x) :=
      eq_sub_of_add_eq (Li₂_add_Li₂_one_sub hx.1.le hx.2.le)
    rw [e]
    unfold f g h
    ring
  obtain ⟨h₁, hv₁⟩ := intervalIntegrable_and_integral_log_one_sub_div
  obtain ⟨h₂, hv₂⟩ := i6_crossed_sq_dilog
  obtain ⟨h₃, hv₃⟩ := intervalIntegrable_and_integral_log_mul_log_one_sub_sq_div
  have hi₁ : IntervalIntegrable (fun x => log x / (1 - x)) volume 0 1 := by
    simpa only [sub_self, sub_zero, sub_sub_cancel] using (h₁.comp_sub_left 1).symm
  have hi₃ : IntervalIntegrable h volume 0 1 := by
    simpa only [h, sub_self, sub_zero, sub_sub_cancel] using (h₃.comp_sub_left 1).symm
  have e₁ : (∫ x in (0 : ℝ)..1, log x / (1 - x)) = -π ^ 2 / 6 := by
    have hh := intervalIntegral.integral_comp_sub_left
      (fun x => log (1 - x) / x) (a := (0 : ℝ)) (b := 1) 1
    rw [sub_self, sub_zero, hv₁] at hh
    simpa only [sub_sub_cancel, neg_div] using hh
  have e₃ : (∫ x in (0 : ℝ)..1, h x) = -(π ^ 4 / 180) := by
    have hh := intervalIntegral.integral_comp_sub_left
      (fun x => log x * log (1 - x) ^ 2 / x) (a := (0 : ℝ)) (b := 1) 1
    rw [sub_self, sub_zero, hv₃] at hh
    simpa only [h, sub_sub_cancel] using hh
  have hfi : IntervalIntegrable f volume 0 1 := hi₁.const_mul _
  refine ⟨((hfi.sub h₂).sub hi₃).congr_uIoo he, ?_⟩
  rw [← intervalIntegral.integral_congr_uIoo he, intervalIntegral.integral_sub (hfi.sub h₂) hi₃,
    intervalIntegral.integral_sub hfi h₂, hv₂, e₃]
  unfold f
  rw [intervalIntegral.integral_const_mul, e₁]
  ring

/-- The logarithmic moment with the two compact-scale factors in its denominator. -/
theorem i6_dilog_compact_moment :
    IntervalIntegrable (fun x => log x * Li₂ x / (x * (1 - x))) volume 0 1 ∧
      (∫ x in (0 : ℝ)..1, log x * Li₂ x / (x * (1 - x))) = -7 * π ^ 4 / 360 := by
  obtain ⟨hi₁, hv₁⟩ := intervalIntegrable_and_integral_log_mul_Li_two_div
  rw [Li_two] at hi₁ hv₁
  obtain ⟨hi₂, hv₂⟩ := i6_crossed_dilog_moment
  have he (x : ℝ) (hx : x ∈ uIoo (0 : ℝ) 1) :
      log x * Li₂ x / x + log x * Li₂ x / (1 - x) = log x * Li₂ x / (x * (1 - x)) := by
    rw [uIoo_of_le zero_le_one] at hx
    field_simp [hx.1.ne', (sub_pos.mpr hx.2).ne']
    ring
  refine ⟨(hi₁.add hi₂).congr_uIoo he, ?_⟩
  rw [← intervalIntegral.integral_congr_uIoo he, intervalIntegral.integral_add hi₁ hi₂, hv₁, hv₂]
  ring

/-- The compact-scale log-squared moment. -/
theorem i6_logSq_compact_moment :
    IntervalIntegrable (fun x => log x * log (1 - x) ^ 2 / (x * (1 - x))) volume 0 1 ∧
      (∫ x in (0 : ℝ)..1, log x * log (1 - x) ^ 2 / (x * (1 - x))) = -π ^ 4 / 36 := by
  obtain ⟨hi₁, hv₁⟩ := intervalIntegrable_and_integral_log_mul_log_one_sub_sq_div
  obtain ⟨hi, hv⟩ := intervalIntegrable_and_integral_log_sq_mul_log_one_sub_div
  have hi₂ : IntervalIntegrable (fun x => log x * log (1 - x) ^ 2 / (1 - x)) volume 0 1 := by
    simpa only [sub_zero, sub_self, sub_sub_cancel, mul_comm (log _ ^ 2) (log _)] using
      (hi.comp_sub_left 1).symm
  have hv₂ : (∫ x in (0 : ℝ)..1, log x * log (1 - x) ^ 2 / (1 - x)) = -(π ^ 4 / 45) := by
    have hh := intervalIntegral.integral_comp_sub_left
      (fun x => log x ^ 2 * log (1 - x) / x) (a := (0 : ℝ)) (b := 1) 1
    rw [sub_self, sub_zero, hv] at hh
    simpa only [sub_sub_cancel, mul_comm (log _ ^ 2) (log _)] using hh
  have he (x : ℝ) (hx : x ∈ uIoo (0 : ℝ) 1) :
      log x * log (1 - x) ^ 2 / x + log x * log (1 - x) ^ 2 / (1 - x) =
        log x * log (1 - x) ^ 2 / (x * (1 - x)) := by
    rw [uIoo_of_le zero_le_one] at hx
    field_simp [hx.1.ne', (sub_pos.mpr hx.2).ne']
    ring
  refine ⟨(hi₁.add hi₂).congr_uIoo he, ?_⟩
  rw [← intervalIntegral.integral_congr_uIoo he, intervalIntegral.integral_add hi₁ hi₂, hv₁, hv₂]
  ring

end QED.ThreeLoopE
