/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Radial subtraction for the set (d) projective bridge

At the face with the three electron parameters vanishing, the radial density
has the form `t^(e-1) J(t)`. A first-order Taylor subtraction makes it
integrable for `-2 < re e`. The two powers removed from `(0,1]` have an
explicit combined integral, which can be compensated on `(1,2]`.
-/

public section

open Complex MeasureTheory Set

namespace QED.DimReg.SetDBridge

/-- The two lowest radial powers, with their coefficients. -/
@[expose] noncomputable def radialTaylorPowers (e A B : ℂ) (t : ℝ) : ℂ :=
  A * (t : ℂ) ^ (e - 1) + B * (t : ℂ) ^ e

private theorem integral_radialPower_unit {e : ℂ} (he : 0 < e.re) :
    (∫ t : ℝ in 0..1, (t : ℂ) ^ (e - 1)) = 1 / e := by
  have he' : -1 < (e - 1).re := by simp only [sub_re, one_re]; linarith
  have hn : e ≠ 0 := by intro h; rw [h, zero_re] at he; exact (lt_irrefl _ he)
  rw [integral_cpow (Or.inl he'), sub_add_cancel, ofReal_one, ofReal_zero, one_cpow,
    zero_cpow hn, sub_zero]

/-- The compensated counterterm has zero integral on the two radial intervals. -/
theorem integral_radialTaylor_compensated {e : ℂ} (he : 0 < e.re) (A B : ℂ) :
    (∫ t in (0 : ℝ)..1, radialTaylorPowers e A B t) +
      (∫ _t in (1 : ℝ)..2, -(A / e + B / (e + 1))) = 0 := by
  have he' : -1 < (e - 1).re := by simp only [sub_re, one_re]; linarith
  have he₁ : 0 < (e + 1).re := by simp only [add_re, one_re]; linarith
  have h₁ := (intervalIntegral.intervalIntegrable_cpow' (a := 0) (b := 1) he').const_mul A
  have h₂ := (intervalIntegral.intervalIntegrable_cpow' (a := 0) (b := 1)
    (show -1 < e.re by linarith)).const_mul B
  have h₂val : (∫ t : ℝ in 0..1, (t : ℂ) ^ e) = 1 / (e + 1) := by
    simpa only [add_sub_cancel_right] using integral_radialPower_unit he₁
  unfold radialTaylorPowers
  rw [intervalIntegral.integral_add h₁ h₂]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_radialPower_unit he, h₂val, intervalIntegral.integral_const]
  norm_num [div_eq_mul_inv]

private theorem radial_taylor_bound (J : ℝ → ℂ) (hJ : ContDiffOn ℝ 2 J (Icc 0 1)) :
    ∃ C : ℝ, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖J t - (J 0 + (t : ℂ) * derivWithin J (Icc 0 1) 0)‖ ≤ C * t ^ 2 := by
  obtain ⟨C, hC⟩ := exists_taylor_mean_remainder_bound (n := 1)
    (show (0 : ℝ) ≤ 1 by norm_num) hJ
  refine ⟨C, fun t ht => ?_⟩
  have h := hC t ht
  simpa only [taylorWithinEval_succ, taylor_within_zero_eval, iteratedDerivWithin_one,
    Nat.factorial_zero, Nat.cast_one, Nat.cast_zero, zero_add, mul_one, one_mul, inv_one,
    pow_one, sub_zero, real_smul, Nat.reduceAdd] using h

/-- A quadratic Taylor remainder supplies two powers of the radial coordinate. -/
theorem integrableOn_radialTaylor_remainder {e : ℂ} (he : -2 < e.re)
    (J : ℝ → ℂ) (hJ : ContDiffOn ℝ 2 J (Icc 0 1)) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ (e - 1) *
      (J t - (J 0 + (t : ℂ) * derivWithin J (Icc 0 1) 0))) (Ioc 0 1) := by
  obtain ⟨C, hC⟩ := radial_taylor_bound J hJ
  have hI : IntegrableOn (fun t : ℝ => C * t ^ (e.re + 1)) (Ioc 0 1) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < e.re + 1))).const_mul C
  have hm : ContinuousOn (fun t : ℝ => (t : ℂ) ^ (e - 1)) (Ioc 0 1) :=
    fun t ht => (continuousAt_ofReal_cpow_const t _ (Or.inr ht.1.ne')).continuousWithinAt
  have hj := hJ.continuousOn.mono (Ioc_subset_Icc_self (a := (0 : ℝ)) (b := 1))
  have hg : Continuous fun t : ℝ => J 0 + (t : ℂ) * derivWithin J (Icc 0 1) 0 :=
    continuous_const.add (continuous_ofReal.mul continuous_const)
  apply hI.mono' ((hm.mul (hj.sub hg.continuousOn)).aestronglyMeasurable measurableSet_Ioc)
  refine ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => ?_
  change ‖(t : ℂ) ^ (e - 1) * (J t - (J 0 + (t : ℂ) * derivWithin J (Icc 0 1) 0))‖ ≤ _
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos ht.1, sub_re, one_re]
  calc
    _ ≤ t ^ (e.re - 1) * (C * t ^ 2) :=
      mul_le_mul_of_nonneg_left (hC t (Ioc_subset_Icc_self ht))
        (Real.rpow_nonneg ht.1.le _)
    _ = _ := by
      rw [mul_left_comm, ← Real.rpow_ofNat t 2, ← Real.rpow_add ht.1]
      congr 2
      ring

/-- Every nested rate in the three coordinates retains a fixed positive margin. -/
theorem radialTaylor_nested_margin {a b c m h : ℝ} (hm : 0 ≤ m)
    (ha : m ≤ a) (hb : m ≤ b) (hc : m ≤ c) (hh : |h| ≤ 1 / 4) :
    3 / 4 * max a (max b c) ≤ a + b + c - (2 + h) * m := by
  have hp := mul_le_mul_of_nonneg_right (abs_le.mp hh).2 hm
  rw [mul_max_of_nonneg _ _ (by norm_num), mul_max_of_nonneg _ _ (by norm_num)]
  exact max_le (by nlinarith) (max_le (by nlinarith) (by nlinarith))

end QED.DimReg.SetDBridge
