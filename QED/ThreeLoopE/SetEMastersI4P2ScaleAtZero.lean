/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4P2ScaleTrilog
import QED.Polylog.ParamHPLLog
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Set (e), master I₄: the normalized squared-log primitive at zero

For a fixed nonzero pole, the logarithm and dilogarithm at the scaled argument
vanish to first order at zero. This controls their products with the first two
powers of the scale logarithm.
-/

@[expose] public section

open MeasureTheory Set Real Filter Topology
open QED.TwoLoop.UnitXClose QED.Polylog.ParamHPL

namespace QED.ThreeLoopE

private theorem i4_tendsto_div_scale_right {f : ℝ → ℝ} {a : ℝ}
    (h : HasDerivAt f a 0) (h0 : f 0 = 0) :
    Tendsto (fun s => f s / s) (𝓝[>] 0) (𝓝 a) := by
  simpa only [zero_add, h0, sub_zero, smul_eq_mul, inv_mul_eq_div] using
    h.tendsto_slope_zero_right

private theorem i4_tendsto_mul_log_sq :
    Tendsto (fun s : ℝ => s * log s ^ 2) (𝓝[>] 0) (𝓝 0) := by
  have h := tendsto_mul_of_abs_le_logs (f := fun s => log s ^ 2) (C := 0) (D := 1)
    (by norm_num) (by norm_num) 2 (fun s _ => by
      simp only [abs_pow, zero_add, one_mul]
      exact pow_le_pow_left₀ (abs_nonneg _) (le_add_of_nonneg_right (abs_nonneg _)) 2)
  simpa only [mul_zero] using h

private theorem i4_tendsto_log_sq_mul_log_scaled (a : ℝ) :
    Tendsto (fun s : ℝ => log s ^ 2 * log (1 - s / a)) (𝓝[>] 0) (𝓝 0) := by
  have hd : HasDerivAt (fun s : ℝ => log (1 - s / a)) (-(1 / a)) 0 := by
    have := (((hasDerivAt_id' (0 : ℝ)).div_const a).const_sub 1).log (by simp)
    simpa only [zero_div, sub_zero, div_one] using this
  have h := i4_tendsto_mul_log_sq.mul (i4_tendsto_div_scale_right hd (by simp))
  rw [zero_mul] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hne := (mem_Ioi.mp hs).ne'
  field_simp

private theorem i4_tendsto_log_mul_dilog_scaled (a : ℝ) :
    Tendsto (fun s : ℝ => log s * dilogI (s / a)) (𝓝[>] 0) (𝓝 0) := by
  have hd : HasDerivAt (fun s : ℝ => dilogI (s / a)) (1 / a) 0 := by
    have h := (hasDerivAt_dilogI (show (0 : ℝ) / a < 1 by simp)).comp 0
      ((hasDerivAt_id' (0 : ℝ)).div_const a)
    simpa [dilogKer, Function.comp_def] using h
  have hLog : Tendsto (fun s : ℝ => s * log s) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_mul] using (Real.continuous_mul_log.tendsto (0 : ℝ)).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have h := hLog.mul (i4_tendsto_div_scale_right hd (by simp))
  rw [zero_mul] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hne := (mem_Ioi.mp hs).ne'
  field_simp

theorem i4_tendsto_log_sq_pole_prim_zero {a : ℝ} (ha : a ≠ 0) :
    Tendsto (i4LogSqPolePrim a) (𝓝[>] 0) (𝓝 0) := by
  have hT : ContinuousAt (fun s : ℝ => i4Trilog (s / a)) 0 := by
    apply ContinuousAt.comp (f := fun s : ℝ => s / a) (g := i4Trilog)
    · rw [zero_div]
      exact (i4_hasDerivAt_trilog zero_lt_one).continuousAt
    · fun_prop
  have ht := hT.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  simp only [zero_div, i4Trilog_zero] at ht
  have h := ((i4_tendsto_log_sq_mul_log_scaled a).add
    ((i4_tendsto_log_mul_dilog_scaled a).const_mul 2)).sub (ht.const_mul 2)
  simp only [mul_zero, add_zero, sub_zero] at h
  refine h.congr' ?_
  have hcase : ∀ᶠ s in 𝓝[>] (0 : ℝ), a < 0 ∨ s < a := by
    rcases lt_or_gt_of_ne ha with h | h
    · exact Eventually.of_forall fun _ => Or.inl h
    · filter_upwards [nhdsWithin_le_nhds (s := Ioi (0 : ℝ)) (Iio_mem_nhds h)] with s hs
      exact Or.inr hs
  filter_upwards [hcase] with s hs
  rw [i4LogSqPolePrim, ite_eq_right ha, ite_eq_left hs]
  ring

end QED.ThreeLoopE

end
