/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4P2ScaleAtZero
public import QED.ThreeLoopE.SetEMastersI4P2ScaleRatioSq
import QED.ThreeLoopE.SetEMastersI4P1ScaleBasic
import QED.Polylog.ParamHPL

/-!
# Set (e), master I₄: logarithms of the scale at a separated pole

The primitive of the scale logarithm squared vanishes at zero. In the
polarization formula for the mixed scale and affine logarithms only the
affine square can have a nonzero endpoint value there.
-/

@[expose] public section

open MeasureTheory Set Real Filter Topology QED.Polylog

namespace QED.ThreeLoopE

private theorem i4_scale_ne_pole {e s : ℝ} (he : e < 0 ∨ 1 < e) (hs : s ∈ Icc 0 1) :
    s ≠ e := by
  intro h
  rcases he with he | he
  · exact (not_lt.mpr hs.1) (h.symm ▸ he)
  · exact (not_lt.mpr hs.2) (h.symm ▸ he)

private theorem i4_continuousOn_scale_pole_inv {e : ℝ} (he : e < 0 ∨ 1 < e) :
    ContinuousOn (fun s => (s - e)⁻¹) (uIcc 0 1) := by
  rw [uIcc_of_le zero_le_one]
  exact (by fun_prop : ContinuousOn (fun s : ℝ => s - e) (Icc 0 1)).inv₀
    (fun s hs => sub_ne_zero.mpr (i4_scale_ne_pole he hs))

theorem i4_scale_log_sq_nonzero_pole_value {e : ℝ} (he : e < 0 ∨ 1 < e) :
    (∫ s in Ioo (0 : ℝ) 1, log s ^ 2 / (s - e)) = i4LogSqPolePrim e 1 := by
  have he0 := Ne.symm (i4_scale_ne_pole he (show (0 : ℝ) ∈ Icc 0 1 by norm_num))
  have hi : IntervalIntegrable (fun s : ℝ => log s ^ 2) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    simpa only [sq_abs] using ParamHPL.integrableOn_abs_log_pow_Ioo 2
  have h := hi.continuousOn_mul (i4_continuousOn_scale_pole_inv he)
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at h
  have hI : IntegrableOn (fun s => log s ^ 2 / (s - e)) (Ioo 0 1) := by
    simpa only [div_eq_mul_inv, mul_comm] using h
  have hi1 := (i4_hasDerivAt_log_sq_pole_prim zero_lt_one
    (i4_scale_ne_pole he (show (1 : ℝ) ∈ Icc 0 1 by norm_num))).continuousAt
  rw [ParamHPL.setIntegral_Ioo_deriv zero_lt_one
    (fun s hs => i4_hasDerivAt_log_sq_pole_prim hs.1
      (i4_scale_ne_pole he (Ioo_subset_Icc_self hs))) hI
    (i4_tendsto_log_sq_pole_prim_zero he0)
    (hi1.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))), sub_zero]

/-- The definite integral of the scale logarithm times an affine logarithm. -/
noncomputable def i4ScaleMixedLogPoleValue (b e : ℝ) : ℝ :=
  i4LogProductPolePrim 0 1 1 (-b) e 1 - i4LogSqRatioPolePrim 1 (-b) 1 0 e 0 / 2

private theorem i4_ratio_scale_trivial (e : ℝ) :
    i4LogSqRatioPolePrim 0 1 1 0 e = i4LogSqPolePrim e := by
  funext s
  simp [i4LogSqRatioPolePrim]

private theorem i4_ratio_scale_zero {b e : ℝ} (hb : b < 1) (he : e < 0 ∨ 1 < e) :
    Tendsto (i4LogSqRatioPolePrim 0 1 1 (-b) e) (𝓝[>] 0) (𝓝 0) := by
  let v (s : ℝ) := s / (1 - b * s)
  have he0 := Ne.symm (i4_scale_ne_pole he (show (0 : ℝ) ∈ Icc 0 1 by norm_num))
  have hc : ContinuousAt v 0 := by
    unfold v
    exact continuousAt_id.div (by fun_prop) (by simp)
  have ht : Tendsto v (𝓝[>] 0) (𝓝 0) := by
    have e : v 0 = 0 := zero_div _
    have h := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    rwa [e] at h
  have hv : Tendsto v (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨ht, ?_⟩
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (s := Ioi (0 : ℝ)) (Iio_mem_nhds zero_lt_one)] with s h₀ h₁
    exact div_pos h₀ (i4_scale_affine_pos hb ⟨(mem_Ioi.mp h₀).le, (mem_Iio.mp h₁).le⟩)
  by_cases hb0 : b = 0
  · subst b
    rw [neg_zero, i4_ratio_scale_trivial]
    exact i4_tendsto_log_sq_pole_prim_zero he0
  have h₂ : Tendsto (fun s => i4LogSqPolePrim (1 / -b) (v s)) (𝓝[>] 0) (𝓝 0) :=
    (i4_tendsto_log_sq_pole_prim_zero (div_ne_zero one_ne_zero (neg_ne_zero.mpr hb0))).comp hv
  by_cases h : 1 - b * e = 0
  · have hh := h₂.neg
    rw [neg_zero] at hh
    refine hh.congr fun s => ?_
    simp [i4LogSqRatioPolePrim, h, hb0, v, neg_mul, ← sub_eq_add_neg]
  · have he' : e / (1 - b * e) ≠ 0 := div_ne_zero he0 h
    have h₁ := (i4_tendsto_log_sq_pole_prim_zero he').comp hv
    have hh := h₁.sub h₂
    rw [sub_zero] at hh
    refine hh.congr fun s => ?_
    simp [i4LogSqRatioPolePrim, hb0, h, v, neg_mul, ← sub_eq_add_neg]

private theorem i4_mixed_scale_pole_prim_zero {b e : ℝ} (hb : b < 1) (he : e < 0 ∨ 1 < e) :
    Tendsto (i4LogProductPolePrim 0 1 1 (-b) e) (𝓝[>] 0)
      (𝓝 (i4LogSqRatioPolePrim 1 (-b) 1 0 e 0 / 2)) := by
  have e0 := i4_scale_ne_pole he (show (0 : ℝ) ∈ Icc 0 1 by norm_num)
  have h₁ : Tendsto (i4LogSqRatioPolePrim 0 1 1 0 e) (𝓝[>] 0) (𝓝 0) := by
    rw [i4_ratio_scale_trivial]
    exact i4_tendsto_log_sq_pole_prim_zero e0.symm
  have hd : HasDerivAt (i4LogSqRatioPolePrim 1 (-b) 1 0 e)
      (log ((1 + -b * 0) / (1 + 0 * 0)) ^ 2 / (0 - e)) 0 :=
    i4_hasDerivAt_log_sq_ratio_pole (by simp) (by simp) e0
  have h₂ := hd.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have h := ((h₁.add h₂).sub (i4_ratio_scale_zero hb he)).div_const 2
  unfold i4LogProductPolePrim
  simpa only [zero_add, sub_zero, Pi.div_def] using h

theorem i4_scale_mixed_nonzero_pole_value {b e : ℝ} (hb : b < 1) (he : e < 0 ∨ 1 < e) :
    (∫ s in Ioo (0 : ℝ) 1, log s * log (1 - b * s) / (s - e)) =
      i4ScaleMixedLogPoleValue b e := by
  have hlog : ContinuousOn (fun s => log (1 - b * s)) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    exact i4_continuousOn_scale_log hb
  have hi := intervalIntegral.intervalIntegrable_log'.continuousOn_mul
    (hlog.mul (i4_continuousOn_scale_pole_inv he))
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hi
  have hI : IntegrableOn (fun s => log s * log (1 - b * s) / (s - e)) (Ioo 0 1) := by
    simpa only [Pi.mul_apply, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hi
  have hd (s : ℝ) (hs : s ∈ Icc 0 1) (hs0 : 0 < s) :
      HasDerivAt (i4LogProductPolePrim 0 1 1 (-b) e)
        (log s * log (1 - b * s) / (s - e)) s := by
    have hb' : 0 < 1 + -b * s := by
      simpa only [neg_mul, ← sub_eq_add_neg] using i4_scale_affine_pos hb hs
    have hs' : 0 < 0 + 1 * s := by simpa only [one_mul, zero_add] using hs0
    simpa only [one_mul, zero_add, neg_mul, ← sub_eq_add_neg] using
      i4_hasDerivAt_log_product_pole hs' hb' (i4_scale_ne_pole he hs)
  exact ParamHPL.setIntegral_Ioo_deriv zero_lt_one
    (fun s hs => hd s (Ioo_subset_Icc_self hs) hs.1) hI
    (i4_mixed_scale_pole_prim_zero hb he)
    ((hd 1 (by norm_num) one_pos).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)

/-- Product of two normalized affine logarithms integrated at a separated pole. -/
noncomputable def i4ScaleAffineProductValue (a b e : ℝ) : ℝ :=
  i4LogProductPolePrim 1 (-a) 1 (-b) e 1 - i4LogProductPolePrim 1 (-a) 1 (-b) e 0

theorem i4_scale_affine_product_value {a b e : ℝ} (ha : a < 1) (hb : b < 1)
    (he : e < 0 ∨ 1 < e) :
    (∫ s in Ioo (0 : ℝ) 1, log (1 - a * s) * log (1 - b * s) / (s - e)) =
      i4ScaleAffineProductValue a b e := by
  have hc : ContinuousOn (fun s => log (1 - a * s) * log (1 - b * s) / (s - e))
      (Icc 0 1) := by
    exact ((i4_continuousOn_scale_log ha).mul (i4_continuousOn_scale_log hb)).div
      (by fun_prop) (fun s hs => sub_ne_zero.mpr (i4_scale_ne_pole he hs))
  have hd (s : ℝ) (hs : s ∈ Icc 0 1) :
      HasDerivAt (i4LogProductPolePrim 1 (-a) 1 (-b) e)
        (log (1 - a * s) * log (1 - b * s) / (s - e)) s := by
    have h₁ : 0 < 1 + (-a) * s := by
      simpa only [neg_mul, ← sub_eq_add_neg] using i4_scale_affine_pos ha hs
    have h₂ : 0 < 1 + (-b) * s := by
      simpa only [neg_mul, ← sub_eq_add_neg] using i4_scale_affine_pos hb hs
    simpa only [neg_mul, ← sub_eq_add_neg] using
      i4_hasDerivAt_log_product_pole h₁ h₂ (i4_scale_ne_pole he hs)
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
      (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
      (fun s hs => hd s (Ioo_subset_Icc_self hs)) (hc.intervalIntegrable_of_Icc zero_le_one)]
  rfl

end QED.ThreeLoopE

end
