/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI3LogAffine
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Endpoint formulas for the logarithmic photon moments

The extra factor r is removed using r Q'/Q = 1 - Q(0)/Q.
The formulas cover constant affine functions and a logarithmic endpoint.
-/

public section

open Real Set MeasureTheory QED.TwoLoop.UnitXClose

namespace QED.ThreeLoopE

/-- Integral of log(a + b r) on (0,1). -/
@[expose] noncomputable def i3eLogMoment (a b : ℝ) : ℝ :=
  if b = 0 then log a else ((a + b) * log (a + b) - a * log a - b) / b

private theorem intervalIntegrable_i3e_log_affine {a b : ℝ} (ha : 0 ≤ a)
    (hp : ∀ r ∈ Ioc (0 : ℝ) 1, 0 < a + b * r) :
    IntervalIntegrable (fun r => log (a + b * r)) volume 0 1 := by
  rcases eq_or_lt_of_le ha with he | ha'
  · subst a
    have hb : 0 < b := by simpa only [zero_add, mul_one] using hp 1 (by norm_num)
    have hconst : IntervalIntegrable (fun _ : ℝ => log b) volume 0 1 := intervalIntegrable_const
    refine (hconst.add intervalIntegral.intervalIntegrable_log').congr ?_
    have h₀ : (0 : ℝ) ≤ 1 := zero_le_one
    rw [uIoc_of_le h₀]
    intro r hr
    simp only [zero_add, log_mul hb.ne' hr.1.ne']
  · have hcont : Continuous fun r : ℝ => a + b * r := by fun_prop
    refine (hcont.continuousOn.log (fun r hr => ?_)).intervalIntegrable_of_Icc zero_le_one
    rcases eq_or_lt_of_le hr.1 with h | h
    · simpa only [← h, mul_zero, add_zero] using ha'.ne'
    · exact (hp r ⟨h, hr.2⟩).ne'

/-- Endpoint evaluation of the unweighted logarithm. -/
theorem integral_i3e_log_moment {a b : ℝ} (ha : 0 ≤ a)
    (hp : ∀ r ∈ Ioc (0 : ℝ) 1, 0 < a + b * r) :
    ∫ r in Ioo (0 : ℝ) 1, log (a + b * r) = i3eLogMoment a b := by
  by_cases hb : b = 0
  · simp [i3eLogMoment, hb]
  let P := fun r : ℝ => a + b * r
  let G := fun r => (P r * log (P r) - P r) / b
  have hP (r : ℝ) : HasDerivAt P b r := by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id r).const_mul b).const_add a
  have hc : Continuous P := by unfold P; fun_prop
  have cG : Continuous G :=
    ((continuous_mul_log.comp hc).sub hc).div_const b
  have hD (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) : HasDerivAt G (log (P r)) r := by
    have hrp := hp r ⟨hr.1, hr.2.le⟩
    refine (((((hP r).mul ((hP r).log hrp.ne')).sub (hP r)).div_const b)).congr_deriv ?_
    field_simp [(show P r ≠ 0 from hrp.ne'), hb]
    ring
  have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one cG.continuousOn hD
    (intervalIntegrable_i3e_log_affine ha hp)
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at hf
  unfold i3eLogMoment
  rw [ite_eq_right hb]
  change ∫ r in Ioo (0 : ℝ) 1, log (P r) = _
  rw [hf]
  dsimp only [G, P, mul_one, mul_zero, add_zero]
  rw [← sub_div]
  congr 1
  ring_nf

/-- Logarithmic part of the second photon integral. -/
@[expose] noncomputable def i3eWeightedLogMoment (a b c d : ℝ) : ℝ :=
  if d = 0 then 0 else
    i3eLogMoment a b - c *
      (if a = 0 then
        (log b * (log (c + d) - log c) + dilogI (-d / c)) / d
      else
        (i3eLogAffinePrimitive (b / d) (a - (b / d) * c) (c + d) -
          i3eLogAffinePrimitive (b / d) (a - (b / d) * c) c) / d)

/-- Endpoint evaluation of r log(P(r)) Q'(r)/Q(r). -/
theorem integral_i3e_weighted_log_moment {a b c d : ℝ} (ha : 0 ≤ a)
    (hp : ∀ r ∈ Ioc (0 : ℝ) 1, 0 < a + b * r)
    (hq : ∀ r ∈ Icc (0 : ℝ) 1, 0 < c + d * r) :
    ∫ r in Ioo (0 : ℝ) 1, r * log (a + b * r) * (d / (c + d * r)) =
      i3eWeightedLogMoment a b c d := by
  by_cases hd : d = 0
  · simp [i3eWeightedLogMoment, hd]
  have hqC : Continuous (fun r : ℝ => c + d * r) := by fun_prop
  have hInv : ContinuousOn (fun r => (c + d * r)⁻¹) (uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    exact hqC.continuousOn.inv₀ (fun r hr => (hq r hr).ne')
  have hI := intervalIntegrable_i3e_log_affine ha hp
  have hJ : IntervalIntegrable (fun r => log (a + b * r) / (c + d * r)) volume 0 1 := by
    simpa only [div_eq_mul_inv] using hI.mul_continuousOn hInv
  have hsets {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1) :
      IntegrableOn f (Ioo (0 : ℝ) 1) := hf.1.mono_set Ioo_subset_Ioc_self
  have he (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) :
      r * log (a + b * r) * (d / (c + d * r)) =
        log (a + b * r) - c * (log (a + b * r) / (c + d * r)) := by
    have hq0 : c + d * r ≠ 0 := (hq r ⟨hr.1.le, hr.2.le⟩).ne'
    have ht : d * r / (c + d * r) = 1 - c / (c + d * r) := by
      rw [← div_self hq0, ← sub_div]
      congr 1
      ring
    calc
      _ = log (a + b * r) * (d * r / (c + d * r)) := by ring
      _ = _ := by rw [ht]; ring
  rw [setIntegral_congr_fun measurableSet_Ioo he,
    integral_sub (hsets hI) ((hsets hJ).const_mul c), integral_const_mul,
    integral_i3e_log_moment ha hp]
  unfold i3eWeightedLogMoment
  rw [ite_eq_right hd]
  congr 2
  rcases eq_or_lt_of_le ha with h | h
  · subst a
    rw [ite_eq_left rfl]
    have hb : 0 < b := by simpa only [zero_add, mul_one] using hp 1 (by norm_num)
    have hlog (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) :
        log (0 + b * r) / (c + d * r) =
          log b / (c + d * r) + log r / (c + d * r) := by
      rw [zero_add, log_mul hb.ne' hr.1.ne', add_div]
    have hlogI : IntervalIntegrable (fun r => log r / (c + d * r)) volume 0 1 := by
      simpa only [div_eq_mul_inv] using
        intervalIntegral.intervalIntegrable_log'.mul_continuousOn hInv
    have hbI : IntervalIntegrable (fun r => log b / (c + d * r)) volume 0 1 := by
      simpa only [div_eq_mul_inv] using hInv.intervalIntegrable.const_mul (log b)
    have hbEval := integral_i3e_log_affine (a := b) (b := 0) hd
      (fun r _ => by simpa only [zero_mul, add_zero] using hb) hq
    rw [setIntegral_congr_fun measurableSet_Ioo hlog, integral_add (hsets hbI) (hsets hlogI),
      integral_i3e_log_div_affine hd hq, ← show (fun r => log (b + 0 * r) / (c + d * r)) =
        (fun r => log b / (c + d * r)) by funext r; simp, hbEval]
    simp only [zero_div, zero_mul, sub_zero, i3eLogAffinePrimitive, ite_eq_left hb,
      neg_zero, dilogI_zero]
    ring
  · rw [ite_eq_right h.ne']
    refine integral_i3e_log_affine hd (fun r hr => ?_) hq
    rcases eq_or_lt_of_le hr.1 with hh | hh
    · simpa only [← hh, mul_zero, add_zero] using h
    · exact hp r ⟨hh, hr.2⟩

end QED.ThreeLoopE
