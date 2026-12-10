/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4P1ScaleMixed
import QED.Polylog.Reflection

/-!
# Set (e), master I₄: a uniform dilogarithm formula for the outer integration

Euler reflection extends the real dilogarithm across one. With this formula
the scale moment uses the same arguments on all sign branches. The arguments
and their complements are rational functions of the reciprocal coordinate.
-/

@[expose] public section

open MeasureTheory Set Real Filter Topology
open QED.TwoLoop.UnitXClose

namespace QED.ThreeLoopE

/-- The real part of the dilogarithm, with Euler reflection for arguments above one. -/
noncomputable def i4RealDilog (x : ℝ) : ℝ :=
  if x < 1 then dilogI x else π ^ 2 / 6 - log x * log (1 - x) - dilogI (1 - x)

theorem i4_hasDerivAt_real_dilog {x : ℝ} (h1 : x ≠ 1) (h0 : x ≠ 0) :
    HasDerivAt i4RealDilog (-log (1 - x) / x) x := by
  rcases lt_or_gt_of_ne h1 with h | h
  · refine (hasDerivAt_dilogI_of_ne h h0).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with t ht
    rw [i4RealDilog, ite_eq_left (mem_Iio.mp ht)]
  · have hq : 1 - x < 1 := sub_lt_self 1 (zero_lt_one.trans h)
    have hq0 : 1 - x ≠ 0 := sub_ne_zero.mpr h.ne
    have hg := (hasDerivAt_id' x).const_sub 1
    have hh := (hasDerivAt_log h0).mul (hg.log hq0)
    have hD := (hasDerivAt_dilogI_of_ne hq hq0).comp x hg
    have hd := (hh.const_sub (π ^ 2 / 6)).sub hD
    refine (hd.congr_deriv ?_).congr_of_eventuallyEq ?_
    · simp only [neg_div, sub_sub_cancel]
      field_simp [hq0]
      ring
    · filter_upwards [Ioi_mem_nhds h] with t ht
      dsimp only [Function.comp_apply, Pi.mul_apply]
      rw [i4RealDilog, ite_eq_right (not_lt.mpr (mem_Ioi.mp ht).le)]
      rfl

private noncomputable def i4ScaleMixedUniformPrim (a b s : ℝ) : ℝ :=
  -log (1 - b / a) * log (1 - a * s) + i4RealDilog (b / (b - a) * (1 - a * s))

private theorem i4_deriv_scale_mixed_uniform {a b s : ℝ}
    (ha : a < 1) (hb : b < 1) (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hne : a ≠ b)
    (hs : s ∈ Icc 0 1) :
    HasDerivAt (i4ScaleMixedUniformPrim a b) (a * (log (1 - b * s) / (1 - a * s))) s := by
  let X := 1 - a * s
  let Y := 1 - b * s
  let q := b / (b - a)
  let c := 1 - b / a
  have hX : 0 < X := i4_scale_affine_pos ha hs
  have hY : 0 < Y := i4_scale_affine_pos hb hs
  have hab : b - a ≠ 0 := sub_ne_zero.mpr hne.symm
  have hq : q ≠ 0 := div_ne_zero hb0 hab
  have hc : c ≠ 0 := by
    intro h
    have e : b / a = 1 := by unfold c at h; linarith
    have he := (div_eq_iff ha0).1 e
    exact hne (by linarith)
  have he : c * (1 - q * X) = Y := by
    unfold c q X Y
    field_simp
    ring
  have hq1 : q * X ≠ 1 := by
    intro e
    rw [e, sub_self, mul_zero] at he
    exact hY.ne' he.symm
  have hXR : HasDerivAt (fun s => 1 - a * s) (-a) s := by
    simpa only [mul_one] using ((hasDerivAt_id' s).const_mul a).const_sub 1
  have hD := (i4_hasDerivAt_real_dilog hq1 (mul_ne_zero hq hX.ne')).comp s
    (hXR.const_mul q)
  have hd := ((i4_hasDerivAt_scale_log hX).const_mul (-log c)).add hD
  have hL : log Y = log c + log (1 - q * X) := by
    rw [← he, log_mul hc (sub_ne_zero.mpr hq1.symm)]
  refine hd.congr_deriv ?_
  change -log c * (-a / X) + (-log (1 - q * X) / (q * X)) * (q * -a) = _
  change _ = a * (log Y / X)
  rw [hL]
  field_simp

/-- A sign-independent scale formula away from coincident slopes. -/
theorem i4_scale_mixed_uniform {a b : ℝ} (ha : a < 1) (hb : b < 1)
    (ha0 : a ≠ 0) (hne : a ≠ b) :
    a * i4ScaleMixedValue a b =
      -log (1 - b / a) * log (1 - a) +
      i4RealDilog (b / (b - a) * (1 - a)) - i4RealDilog (b / (b - a)) := by
  by_cases hb0 : b = 0
  · subst b
    have h := i4_scale_mixed_value ha (b := 0) zero_lt_one
    simp only [zero_mul, sub_zero, log_one, zero_div, integral_zero] at h
    simp [← h]
  have hc : ContinuousOn (fun s => a * (log (1 - b * s) / (1 - a * s))) (Icc 0 1) :=
    ((i4_continuousOn_scale_log hb).div (by fun_prop)
      (fun s hs => (i4_scale_affine_pos ha hs).ne')).const_mul a
  have hd := fun s hs => i4_deriv_scale_mixed_uniform ha hb ha0 hb0 hne (s := s) hs
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs => hd s (Ioo_subset_Icc_self hs)) (hc.intervalIntegrable_of_Icc zero_le_one)
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    integral_const_mul, i4_scale_mixed_value ha hb] at he
  simpa only [i4ScaleMixedUniformPrim, mul_one, mul_zero, sub_zero, log_one, zero_add] using he

end QED.ThreeLoopE

end
