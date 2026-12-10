/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4OuterRegularCompare
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Set (e), master I₄: an integral estimate for coalescing poles

Beyond a positive cutoff, replacing a nearby nonpositive root
by zero has an absolute integral error bounded by the root
distance divided by the cutoff.
-/

@[expose] public section

open Set Real MeasureTheory

namespace QED.ThreeLoopE

theorem i4_outer_reciprocal_kernel_difference {r s x : ℝ} (hr : x ≠ r) (hs : x ≠ s) :
    |(x - r)⁻¹ - (x - s)⁻¹| = |r - s| / (|x - r| * |x - s|) := by
  have hr' := sub_ne_zero.mpr hr
  have hs' := sub_ne_zero.mpr hs
  have H : (x - r)⁻¹ - (x - s)⁻¹ = (r - s) / ((x - r) * (x - s)) := by
    field_simp [hr', hs']
    ring
  rw [H, abs_div, abs_mul]

private theorem i4_outer_integral_inv_sq {c d : ℝ} (hc : 0 < c) (hcd : c ≤ d) :
    (∫ t in c..d, (t ^ 2)⁻¹) = c⁻¹ - d⁻¹ := by
  have h0 (t : ℝ) (ht : t ∈ uIcc c d) : t ≠ 0 := by
    rw [uIcc_of_le hcd] at ht
    exact (hc.trans_le ht.1).ne'
  have hD (t : ℝ) (ht : t ∈ uIcc c d) :
      HasDerivAt (fun x : ℝ => -x⁻¹) (t ^ 2)⁻¹ t := by
    have H := (hasDerivAt_inv (h0 t ht)).neg
    exact (H.congr_deriv (neg_neg _)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ => rfl)
  have hI : IntervalIntegrable (fun t : ℝ => (t ^ 2)⁻¹) volume c d := by
    apply ContinuousOn.intervalIntegrable
    exact (continuousOn_id.pow 2).inv₀ (fun t ht => pow_ne_zero _ (h0 t ht))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hD hI]
  ring

theorem i4_outer_coalescing_kernel_integral {r c d : ℝ} (hr : r ≤ 0) (hc : 0 < c)
    (hcd : c ≤ d) :
    (∫ t in c..d, |(t - r)⁻¹ - t⁻¹|) ≤ |r| / c := by
  have hpos (t : ℝ) (ht : t ∈ Icc c d) : 0 < t := hc.trans_le ht.1
  have hrpos (t : ℝ) (ht : t ∈ Icc c d) : 0 < t - r :=
    sub_pos.mpr (hr.trans_lt (hpos t ht))
  have hK : ContinuousOn (fun t : ℝ => |(t - r)⁻¹ - t⁻¹|) (Icc c d) :=
    (((continuousOn_id.sub continuousOn_const).inv₀ (fun t ht => (hrpos t ht).ne')).sub
      (continuousOn_id.inv₀ (fun t ht => (hpos t ht).ne'))).abs
  have hB : ContinuousOn (fun t : ℝ => |r| * (t ^ 2)⁻¹) (Icc c d) :=
    continuousOn_const.mul ((continuousOn_id.pow 2).inv₀
      (fun t ht => pow_ne_zero 2 (hpos t ht).ne'))
  calc
    _ ≤ ∫ t in c..d, |r| * (t ^ 2)⁻¹ := by
      refine intervalIntegral.integral_mono_on hcd (hK.intervalIntegrable_of_Icc hcd)
        (hB.intervalIntegrable_of_Icc hcd) fun t ht => ?_
      have h := hpos t ht
      have h' := hrpos t ht
      have he := i4_outer_reciprocal_kernel_difference (sub_ne_zero.mp h'.ne') h.ne'
      rw [sub_zero, sub_zero, abs_of_pos h', abs_of_pos h] at he
      rw [he, div_eq_mul_inv]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      refine inv_anti₀ (sq_pos_of_pos h) ?_
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (by linarith : t ≤ t - r) h.le
    _ = |r| * (c⁻¹ - d⁻¹) := by
      rw [intervalIntegral.integral_const_mul, i4_outer_integral_inv_sq hc hcd]
    _ ≤ |r| / c := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (sub_le_self _ (inv_nonneg.mpr (hc.le.trans hcd)))
        (abs_nonneg _)

end QED.ThreeLoopE

end
