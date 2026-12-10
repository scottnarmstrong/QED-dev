/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Set (e), master I₄: kernel mass estimates on regular segments

A nonpositive root has at most the mass of the zero root on a
positive segment. A bounded remote kernel has mass at most its
bound times the length of the segment.
-/

@[expose] public section

open Set Real MeasureTheory

namespace QED.ThreeLoopE

theorem i4_outer_nonpositive_root_kernel_mass {r c d : ℝ} (hr : r ≤ 0) (hc : 0 < c)
    (hcd : c ≤ d) : (∫ t in c..d, |(t - r)⁻¹|) ≤ log (d / c) := by
  have hp (t : ℝ) (ht : t ∈ Icc c d) : 0 < t := hc.trans_le ht.1
  have hpr (t : ℝ) (ht : t ∈ Icc c d) : 0 < t - r :=
    sub_pos.mpr (hr.trans_lt (hp t ht))
  have hK : ContinuousOn (fun t => |(t - r)⁻¹|) (Icc c d) :=
    ((continuousOn_id.sub continuousOn_const).inv₀ (fun t ht => (hpr t ht).ne')).abs
  have hI : ContinuousOn (fun t : ℝ => t⁻¹) (Icc c d) :=
    continuousOn_id.inv₀ (fun t ht => (hp t ht).ne')
  rw [← integral_inv_of_pos hc (hc.trans_le hcd)]
  refine intervalIntegral.integral_mono_on hcd (hK.intervalIntegrable_of_Icc hcd)
    (hI.intervalIntegrable_of_Icc hcd) fun t ht => ?_
  rw [abs_of_pos (inv_pos.mpr (hpr t ht))]
  exact inv_anti₀ (hp t ht) (by linarith)

theorem i4_outer_nonpositive_root_kernel_mass_log {r c d : ℝ} (hr : r ≤ 0) (hc : 0 < c)
    (hcd : c ≤ d) (hd : d ≤ 1) : (∫ t in c..d, |(t - r)⁻¹|) ≤ |log c| := by
  apply (i4_outer_nonpositive_root_kernel_mass hr hc hcd).trans
  rw [log_div (hc.trans_le hcd).ne' hc.ne',
    abs_of_nonpos (log_nonpos hc.le (hcd.trans hd))]
  linarith [log_nonpos (hc.le.trans hcd) hd]

theorem i4_outer_bounded_kernel_mass {K : ℝ → ℝ} {M c d : ℝ} (hcd : c ≤ d)
    (hK : ContinuousOn K (Icc c d)) (h : ∀ t ∈ Icc c d, |K t| ≤ M) :
    (∫ t in c..d, |K t|) ≤ (d - c) * M := by
  have H := intervalIntegral.integral_mono_on hcd (hK.abs.intervalIntegrable_of_Icc hcd)
    (g := fun _ => M) (intervalIntegrable_const :
      IntervalIntegrable (fun _ => M) volume c d) h
  simpa only [intervalIntegral.integral_const, smul_eq_mul] using H

end QED.ThreeLoopE

end
