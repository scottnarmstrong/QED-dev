/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TwoLoop.UnitXCloseDilog
import QED.ThreeLoopE.SetEMastersI4P2MElementary
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Set (e), master I₄: elementary scale integrals

The scale integrals use the linear factors `1 - a * s` with `a < 1`.
The dilogarithm accommodates negative values of the parameter, and the
coincident zero parameter is evaluated separately.
-/

@[expose] public section

open MeasureTheory Set Real Filter Topology
open QED.TwoLoop.UnitXClose

namespace QED.ThreeLoopE

theorem i4_scale_affine_pos {a s : ℝ} (ha : a < 1) (hs : s ∈ Icc 0 1) :
    0 < 1 - a * s := by
  by_cases h : 0 ≤ a
  · exact sub_pos.mpr ((mul_le_of_le_one_right h hs.2).trans_lt ha)
  · exact sub_pos.mpr ((mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) hs.1).trans_lt one_pos)

theorem i4_scale_mul_lt_one {a s : ℝ} (ha : a < 1) (hs : s ∈ Icc 0 1) : a * s < 1 :=
  sub_pos.mp (i4_scale_affine_pos ha hs)

theorem i4_hasDerivAt_scale_log {a s : ℝ} (h : 0 < 1 - a * s) :
    HasDerivAt (fun s => log (1 - a * s)) (-a / (1 - a * s)) s := by
  have hd := (((hasDerivAt_id' s).const_mul a).const_sub 1).log h.ne'
  simpa only [mul_one] using hd

theorem i4_continuousOn_scale_log {a : ℝ} (ha : a < 1) :
    ContinuousOn (fun s => log (1 - a * s)) (Icc 0 1) :=
  fun _ hs => (i4_hasDerivAt_scale_log (i4_scale_affine_pos ha hs)).continuousAt.continuousWithinAt

theorem i4_continuousOn_scale_inv {a : ℝ} (ha : a < 1) :
    ContinuousOn (fun s => (1 - a * s)⁻¹) (Icc 0 1) :=
  (show ContinuousOn (fun s : ℝ => 1 - a * s) (Icc 0 1) from by fun_prop).inv₀
    (fun _ hs => (i4_scale_affine_pos ha hs).ne')

/-- The integral of the reciprocal of an affine scale factor. -/
noncomputable def i4ScaleInvValue (a : ℝ) : ℝ :=
  if a = 0 then 1 else -log (1 - a) / a

/-- The integral of the reciprocal scale factor times the logarithm of the scale. -/
noncomputable def i4ScaleLogValue (a : ℝ) : ℝ :=
  if a = 0 then -1 else -dilogI a / a

theorem i4_scale_inv_value {a : ℝ} (ha : a < 1) :
    (∫ s in Ioo (0 : ℝ) 1, (1 - a * s)⁻¹) = i4ScaleInvValue a := by
  by_cases h : a = 0
  · subst a
    simp [i4ScaleInvValue, Measure.real, Real.volume_Ioo]
  · have hcont := i4_continuousOn_scale_inv ha
    have hi : IntervalIntegrable (fun s => (1 - a * s)⁻¹) volume 0 1 :=
      hcont.intervalIntegrable_of_Icc zero_le_one
    have hd : ∀ s ∈ Icc (0 : ℝ) 1,
        HasDerivAt (fun s => -log (1 - a * s) / a) ((1 - a * s)⁻¹) s := by
      intro s hs
      refine ((i4_hasDerivAt_scale_log (i4_scale_affine_pos ha hs)).neg.div_const a).congr_deriv ?_
      field_simp
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
        (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
        (fun s hs => hd s (Ioo_subset_Icc_self hs)) hi]
    simp [i4ScaleInvValue, h]

private noncomputable def i4ScaleLogPrim (a s : ℝ) : ℝ :=
  -(log s * log (1 - a * s) + dilogI (a * s)) / a

private theorem i4_hasDerivAt_scale_log_prim {a s : ℝ} (ha : a < 1) (ha0 : a ≠ 0)
    (hs : s ∈ Ioo 0 1) :
    HasDerivAt (i4ScaleLogPrim a) (log s / (1 - a * s)) s := by
  have hs' := Ioo_subset_Icc_self hs
  have hd₁ := (hasDerivAt_log hs.1.ne').mul
    (i4_hasDerivAt_scale_log (i4_scale_affine_pos ha hs'))
  have hd₂ := (hasDerivAt_dilogI_of_ne (i4_scale_mul_lt_one ha hs')
    (mul_ne_zero ha0 hs.1.ne')).comp s ((hasDerivAt_id' s).const_mul a)
  refine ((hd₁.add hd₂).neg.div_const a).congr_deriv ?_
  simp only [mul_one]
  field_simp [(i4_scale_affine_pos ha hs').ne']
  ring

private theorem i4_tendsto_scale_log_prim_zero (a : ℝ) :
    Tendsto (i4ScaleLogPrim a) (𝓝[>] 0) (𝓝 0) := by
  have dd := (i4_hasDerivAt_scale_log (a := a) (s := 0) (by simp)).tendsto_slope_zero_right
  have hD : Tendsto (fun s : ℝ => log (1 - a * s) / s) (𝓝[>] 0) (𝓝 (-a)) := by
    simpa [div_eq_mul_inv, mul_comm] using dd
  have hL : Tendsto (fun s : ℝ => s * log s) (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.continuous_mul_log.tendsto (0 : ℝ)).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have ht := hL.mul hD
  rw [zero_mul] at ht
  have ht' : Tendsto (fun s : ℝ => log s * log (1 - a * s)) (𝓝[>] 0) (𝓝 0) := by
    refine ht.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have h : 0 < s := hs
    field_simp
  have hcomp : ContinuousAt (fun s : ℝ => dilogI (a * s)) 0 := by
    apply ContinuousAt.comp (f := fun s : ℝ => a * s) (g := dilogI)
    · rw [mul_zero]
      exact (hasDerivAt_dilogI zero_lt_one).continuousAt
    · fun_prop
  have hLi := hcomp.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  simp only [mul_zero, dilogI_zero] at hLi
  unfold i4ScaleLogPrim
  simpa only [zero_add, neg_zero, zero_div] using
    (ht'.add hLi).neg.div_const a

theorem i4_scale_log_value {a : ℝ} (ha : a < 1) :
    (∫ s in Ioo (0 : ℝ) 1, log s / (1 - a * s)) = i4ScaleLogValue a := by
  by_cases h : a = 0
  · subst a
    simpa [i4ScaleLogValue] using i4P2_integral_log_unit
  · have hi : IntegrableOn (fun s => log s / (1 - a * s)) (Ioo 0 1) := by
      have hinv : ContinuousOn (fun s => (1 - a * s)⁻¹) (uIcc 0 1) := by
        rw [uIcc_of_le zero_le_one]
        exact i4_continuousOn_scale_inv ha
      have hi := (intervalIntegral.intervalIntegrable_log' (a := 0) (b := 1)).continuousOn_mul hinv
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hi
      simpa only [div_eq_mul_inv, mul_comm] using hi
    have hcont : ContinuousAt (i4ScaleLogPrim a) 1 := by
      have h₁ := (hasDerivAt_log (one_ne_zero : (1 : ℝ) ≠ 0)).continuousAt
      have h₂ := (i4_hasDerivAt_scale_log (sub_pos.mpr (mul_one a ▸ ha))).continuousAt
      have h₃ : ContinuousAt (fun s : ℝ => dilogI (a * s)) 1 := by
        apply ContinuousAt.comp (f := fun s : ℝ => a * s) (g := dilogI)
        · rw [mul_one]
          exact (hasDerivAt_dilogI ha).continuousAt
        · fun_prop
      exact ((h₁.mul h₂).add h₃).neg.div_const a
    have he := QED.Polylog.ParamHPL.setIntegral_Ioo_deriv zero_lt_one
      (fun _ hs => i4_hasDerivAt_scale_log_prim ha h hs) hi (i4_tendsto_scale_log_prim_zero a)
      (hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio (1 : ℝ))))
    rw [he]
    simp [i4ScaleLogPrim, i4ScaleLogValue, h]

end QED.ThreeLoopE

end
