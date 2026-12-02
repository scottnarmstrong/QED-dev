/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI5C1Fub
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Real resolvent of the angular-weight logarithm

An extra angular logarithm inserts a real quadratic resolvent. Partial
fractions separate the two resolvents at distinct parameters; the coincidence
point is a null set in the parameter integral.
-/

public section

open MeasureTheory Set Real

namespace QED.ThreeLoopD

/-- The angular denominator (1 - (1 - b²) z²) in the real resolvent. -/
@[expose] noncomputable def i5C2ResolventDen (b z : ℝ) : ℝ := 1 - (1 - b ^ 2) * z ^ 2

/-- Angular moments of powers of the angular-weight logarithm in the real resolvent. -/
@[expose] noncomputable def i5C2LogWeight (b : ℝ) (n : ℕ) : ℝ :=
  ∫ z in Ioo (-1 : ℝ) 1, √(1 - z ^ 2) * log (1 - z ^ 2) ^ n / i5C2ResolventDen b z

private theorem i5C2_resolventDen_pos {b : ℝ} (hb : 0 < b) {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1) :
    0 < i5C2ResolventDen b z := by
  convert i5_asF_den_pos one_pos hb hz using 1
  unfold i5C2ResolventDen
  ring

private theorem i5C2_resolventDen_ge {b z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1) :
    min 1 (b ^ 2) ≤ i5C2ResolventDen b z := by
  have hz2 : z ^ 2 ≤ 1 := by nlinarith [hz.1, hz.2]
  unfold i5C2ResolventDen
  rcases le_total 1 (b ^ 2) with hb | hb
  · rw [min_eq_left hb]
    nlinarith [mul_nonneg (sub_nonneg.mpr hb) (sq_nonneg z)]
  · rw [min_eq_right hb]
    nlinarith [mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hz2)]

private theorem i5C2_integrableOn_log_weight :
    IntegrableOn (fun z : ℝ => log (1 - z ^ 2)) (Ioo (-1 : ℝ) 1) := by
  have h₁ : IntervalIntegrable (fun z : ℝ => log (1 - z)) volume (-1) 1 := by
    have he := ((intervalIntegral.intervalIntegrable_log' (a := 0) (b := 2)).comp_sub_left 1).symm
    norm_num at he
    exact he
  have h₂ : IntervalIntegrable (fun z : ℝ => log (1 + z)) volume (-1) 1 := by
    have he := (intervalIntegral.intervalIntegrable_log' (a := 0) (b := 2)).comp_add_left 1
    norm_num at he
    simpa only [add_comm] using he
  have h := (h₁.add h₂).1
  apply (h.mono_set Ioo_subset_Ioc_self).congr_fun _ measurableSet_Ioo
  intro z hz
  change log (1 - z) + log (1 + z) = log (1 - z ^ 2)
  rw [← log_mul (sub_pos.mpr hz.2).ne' (by linarith [hz.1]),
    show (1 - z) * (1 + z) = 1 - z ^ 2 by ring]

private theorem i5C2_weight_pow_integrable (n : ℕ) (hn : n ≤ 1) :
    IntegrableOn (fun z : ℝ => log (1 - z ^ 2) ^ n) (Ioo (-1 : ℝ) 1) := by
  interval_cases n
  · simp
  · simpa only [pow_one] using i5C2_integrableOn_log_weight

private theorem i5C2_weight_continuous (n : ℕ) (hn : n ≤ 1) :
    Continuous fun z : ℝ => √(1 - z ^ 2) * log (1 - z ^ 2) ^ n := by
  interval_cases n
  · simp only [pow_zero, mul_one]
    fun_prop
  · simpa only [pow_one] using continuous_i5SqLog

private theorem i5C2_weight_integrable {b : ℝ} (hb : 0 < b) (n : ℕ) (hn : n ≤ 1) :
    IntegrableOn (fun z : ℝ => √(1 - z ^ 2) * log (1 - z ^ 2) ^ n / i5C2ResolventDen b z)
      (Ioo (-1 : ℝ) 1) := by
  have hc : ContinuousOn (fun z : ℝ => √(1 - z ^ 2) * log (1 - z ^ 2) ^ n / i5C2ResolventDen b z)
      (Icc (-1 : ℝ) 1) :=
    (i5C2_weight_continuous n hn).continuousOn.div (by unfold i5C2ResolventDen; fun_prop)
      fun _ hz => (i5C2_resolventDen_pos hb hz).ne'
  exact hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self

private theorem i5C2_resolvent_weight_le {r z : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)
    (hz : z ∈ Ioo (-1 : ℝ) 1) :
    √(1 - z ^ 2) * (2 * r * z ^ 2 / i5C2ResolventDen r z) ≤ 1 := by
  have hD := i5C2_resolventDen_pos hr.1 (Ioo_subset_Icc_self hz)
  have hz2 : z ^ 2 ≤ 1 := by nlinarith [hz.1, hz.2]
  have hs := Real.sq_sqrt (sub_nonneg.mpr hz2)
  rw [← mul_div_assoc, div_le_one hD]
  unfold i5C2ResolventDen
  nlinarith [sq_nonneg (√(1 - z ^ 2) - r * z ^ 2),
    mul_le_mul_of_nonneg_left hz2 (mul_nonneg (sq_nonneg r) (sq_nonneg z))]

private noncomputable def i5C2LogWeightJoint (b : ℝ) (n : ℕ) (p : ℝ × ℝ) : ℝ :=
  (√(1 - p.1 ^ 2) * (2 * p.2 * p.1 ^ 2 / i5C2ResolventDen p.2 p.1)) *
    log (1 - p.1 ^ 2) ^ n / i5C2ResolventDen b p.1

private theorem i5C2LogWeightJoint_integrable {b : ℝ} (hb : 0 < b) {n : ℕ} (hn : n ≤ 1) :
    Integrable (i5C2LogWeightJoint b n)
      ((volume.restrict (Ioo (-1 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))) := by
  let c : ℝ := min 1 (b ^ 2)
  have hc : 0 < c := lt_min one_pos (sq_pos_of_pos hb)
  refine Integrable.mono' (((i5C2_weight_pow_integrable n hn).norm.const_mul c⁻¹).mul_prod
    (integrable_const (1 : ℝ))) (show Measurable (i5C2LogWeightJoint b n) by
      unfold i5C2LogWeightJoint i5C2ResolventDen
      fun_prop).aestronglyMeasurable ?_
  rw [Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p hp
  have hd := i5C2_resolventDen_pos hb (Ioo_subset_Icc_self hp.1)
  have hr := i5C2_resolventDen_pos hp.2.1 (Ioo_subset_Icc_self hp.1)
  have hm := i5C2_resolventDen_ge (b := b) (Ioo_subset_Icc_self hp.1)
  have hnbr : 0 ≤ √(1 - p.1 ^ 2) * (2 * p.2 * p.1 ^ 2 / i5C2ResolventDen p.2 p.1) :=
    mul_nonneg (Real.sqrt_nonneg _) (div_nonneg (by positivity [hp.2.1]) hr.le)
  unfold i5C2LogWeightJoint
  rw [norm_div, norm_mul, Real.norm_of_nonneg hnbr, Real.norm_of_nonneg hd.le]
  simp only [mul_one]
  rw [div_eq_mul_inv]
  calc
    _ ≤ 1 * ‖log (1 - p.1 ^ 2) ^ n‖ * (i5C2ResolventDen b p.1)⁻¹ := by
      gcongr
      exact i5C2_resolvent_weight_le hp.2 hp.1
    _ ≤ _ := by
      rw [one_mul, mul_comm c⁻¹]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ hc hm) (norm_nonneg _)

/-- The zeroth logarithmic moment of the real resolvent. -/
theorem i5C2_log_weight_zero {b : ℝ} (hb : 0 < b) :
    i5C2LogWeight b 0 = π / (1 + b) := by
  unfold i5C2LogWeight
  simp only [pow_zero, mul_one]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num)]
  by_cases hb1 : b = 1
  · subst b
    have he := integral_sqrt_one_sub_sq
    norm_num [i5C2ResolventDen]
    exact he
  · have hsq : b ^ 2 - 1 ^ 2 ≠ 0 := by
      rw [show b ^ 2 - 1 ^ 2 = (b - 1) * (b + 1) by ring]
      exact mul_ne_zero (sub_ne_zero.mpr hb1) (by positivity)
    have h := i5_integral_asF one_pos hb hsq
    simpa only [i5C2ResolventDen, one_pow, one_mul, sub_mul, sub_sub_eq_add_sub,
      add_comm, sub_add_eq_add_sub] using h

/-- Inserting one logarithm gives a difference of two lower-order real resolvents. -/
theorem i5C2_log_weight_step {b : ℝ} (hb : 0 < b) (n : ℕ) (hn : n ≤ 1) :
    i5C2LogWeight b (n + 1) = -(∫ r in Ioo (0 : ℝ) 1,
      2 * r / (b ^ 2 - r ^ 2) * (i5C2LogWeight r n - i5C2LogWeight b n)) := by
  unfold i5C2LogWeight at ⊢
  have hf : ∀ z ∈ Ioo (-1 : ℝ) 1, √(1 - z ^ 2) * log (1 - z ^ 2) ^ (n + 1) /
      i5C2ResolventDen b z = -(∫ r in Ioo (0 : ℝ) 1, i5C2LogWeightJoint b n (z, r)) := by
    intro z hz
    have e (r : ℝ) : i5C2LogWeightJoint b n (z, r) =
        (√(1 - z ^ 2) * log (1 - z ^ 2) ^ n / i5C2ResolventDen b z) *
          (2 * r * z ^ 2 / i5C2ResolventDen r z) := by
      unfold i5C2LogWeightJoint
      ring
    simp_rw [e, integral_const_mul]
    have hlog := i5_log_one_sub_sq_eq hz
    change log (1 - z ^ 2) = -(∫ r in Ioo (0 : ℝ) 1, 2 * r * z ^ 2 / i5C2ResolventDen r z) at hlog
    rw [← mul_neg, ← hlog, pow_succ' (log (1 - z ^ 2)) n]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioo hf, integral_neg,
    integral_integral_swap (f := fun z r => i5C2LogWeightJoint b n (z, r))
      (i5C2LogWeightJoint_integrable hb hn)]
  congr 1
  apply setIntegral_congr_ae measurableSet_Ioo
  filter_upwards [(countable_singleton b).ae_notMem (volume : Measure ℝ)] with r hne hr
  have hsq : b ^ 2 - r ^ 2 ≠ 0 := by
    rw [show b ^ 2 - r ^ 2 = (b - r) * (b + r) by ring]
    exact mul_ne_zero (sub_ne_zero.mpr (Ne.symm hne)) (by positivity [hr.1])
  have e : ∀ z ∈ Ioo (-1 : ℝ) 1, i5C2LogWeightJoint b n (z, r) =
      2 * r / (b ^ 2 - r ^ 2) *
        (√(1 - z ^ 2) * log (1 - z ^ 2) ^ n / i5C2ResolventDen r z -
          √(1 - z ^ 2) * log (1 - z ^ 2) ^ n / i5C2ResolventDen b z) := by
    intro z hz
    have hbr := (i5C2_resolventDen_pos hb (Ioo_subset_Icc_self hz)).ne'
    have hrr := (i5C2_resolventDen_pos hr.1 (Ioo_subset_Icc_self hz)).ne'
    unfold i5C2LogWeightJoint
    simp only
    field_simp
    unfold i5C2ResolventDen
    ring
  rw [setIntegral_congr_fun measurableSet_Ioo e, integral_const_mul,
    integral_sub (i5C2_weight_integrable hr.1 n hn) (i5C2_weight_integrable hb n hn)]

private theorem i5C2_integral_resolvent_parameter {b : ℝ} (hb : 0 < b) (hb1 : b ≠ 1) :
    (∫ r in Ioo (0 : ℝ) 1, r / ((1 + r) * (b + r))) =
      (b * log ((1 + b) / b) - log 2) / (b - 1) := by
  let F : ℝ → ℝ := fun r => (b * log (b + r) - log (1 + r)) / (b - 1)
  have hc : ContinuousOn F (Icc 0 1) := by
    refine ((continuousOn_const.mul (ContinuousOn.log (by fun_prop) ?_)).sub
      (ContinuousOn.log (by fun_prop) ?_)).div_const _
    · intro r hr
      have := hr.1
      positivity
    · intro r hr
      have := hr.1
      positivity
  have hd : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt F (r / ((1 + r) * (b + r))) r := by
    intro r hr
    have hr0 := hr.1
    have hbr : b + r ≠ 0 := by positivity
    have h1r : 1 + r ≠ 0 := by positivity
    have e₁ := ((hasDerivAt_id' r).const_add b).log hbr
    have e₂ := ((hasDerivAt_id' r).const_add 1).log h1r
    refine (((e₁.const_mul b).sub e₂).div_const (b - 1)).congr_deriv ?_
    have h : b - 1 ≠ 0 := sub_ne_zero.mpr hb1
    field_simp
    ring
  have hi : IntervalIntegrable (fun r => r / ((1 + r) * (b + r))) volume 0 1 :=
    ContinuousOn.intervalIntegrable_of_Icc zero_le_one
      (ContinuousOn.div (by fun_prop) (by fun_prop) fun r hr => by
        have := hr.1
        positivity)
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hc hd hi]
  unfold F
  simp only [add_zero, log_one, sub_zero, log_div (by positivity : 1 + b ≠ 0) hb.ne']
  rw [add_comm b 1]
  ring

/-- The first logarithmic moment of the real resolvent. -/
theorem i5C2_log_weight_one {b : ℝ} (hb : 0 < b) (hb1 : b ≠ 1) :
    i5C2LogWeight b 1 = -2 * π * (b * log ((1 + b) / b) - log 2) / (b ^ 2 - 1) := by
  have h := i5C2_log_weight_step hb 0 (by norm_num)
  change i5C2LogWeight b 1 = _ at h
  rw [h]
  have e :
      (∫ r in Ioo (0 : ℝ) 1, 2 * r / (b ^ 2 - r ^ 2) *
        (i5C2LogWeight r 0 - i5C2LogWeight b 0)) =
        2 * π / (1 + b) * ∫ r in Ioo (0 : ℝ) 1, r / ((1 + r) * (b + r)) := by
    rw [← integral_const_mul]
    apply setIntegral_congr_ae measurableSet_Ioo
    filter_upwards [(countable_singleton b).ae_notMem (volume : Measure ℝ)] with r hne hr
    have hrs := hr.1
    have hn : b - r ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    have h1r : 1 + r ≠ 0 := by positivity
    have h1b : 1 + b ≠ 0 := by positivity
    have hbr : b + r ≠ 0 := by positivity
    rw [i5C2_log_weight_zero hrs, i5C2_log_weight_zero hb,
      show b ^ 2 - r ^ 2 = (b - r) * (b + r) by ring]
    field_simp
    ring
  rw [e, i5C2_integral_resolvent_parameter hb hb1]
  have h1b : 1 + b ≠ 0 := by positivity
  have hb' : b - 1 ≠ 0 := sub_ne_zero.mpr hb1
  rw [show b ^ 2 - 1 = (b - 1) * (1 + b) by ring]
  field_simp

end QED.ThreeLoopD
