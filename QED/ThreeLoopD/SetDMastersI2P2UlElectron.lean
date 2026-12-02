/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import QED.Polylog.LiN
import QED.ThreeLoopD.SetDMastersI3FValE3
import QED.ThreeLoopE.SetEMastersI4P2MElementary
import QED.Polylog.ParamHPL
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The two electron-line integrals below the discriminant threshold

For `q = t / (1 + t)²`, the quadratic in the argument of the logarithm
factors into two affine terms. Integration yields an elementary function
and a dilogarithmic correction. Dilogarithm inversion reduces the
argument to `-t` in the convergent range of the defining series.
-/

public section

open Set Real MeasureTheory Filter Topology QED.Polylog QED.TwoLoop.UnitXClose
open scoped Interval

namespace QED.ThreeLoopD

/-- Electron-line logarithm on the unit interval. -/
@[expose] noncomputable def i2P2Ul_ell (q z : ℝ) : ℝ := log (1 + q * (1 - z) ^ 2 / z)

/-- The electron-line integral with the discriminant rationalized. -/
@[expose] noncomputable def i2P2Ul_M (t : ℝ) : ℝ :=
  -1 + (t + t⁻¹) * log (1 + t) - t * log t

private noncomputable def i2P2Ul_affPrim (b z : ℝ) : ℝ :=
  (z + b⁻¹) * log (1 + b * z) - z

private theorem i2P2Ul_affPrim_deriv {b z : ℝ} (hb : b ≠ 0) (hz : 1 + b * z ≠ 0) :
    HasDerivAt (i2P2Ul_affPrim b) (log (1 + b * z)) z := by
  have ha := ((hasDerivAt_id' z).const_mul b).const_add 1
  have hl := ha.log hz
  have hp := (((hasDerivAt_id' z).add_const b⁻¹).mul hl).sub (hasDerivAt_id' z)
  convert hp using 1
  · rfl
  · field_simp
    ring

private theorem i2P2Ul_aff_cont {b : ℝ} (hb : 0 < b) :
    ContinuousOn (fun z : ℝ => log (1 + b * z)) (Icc 0 1) := by
  refine (continuousOn_const.add (continuous_const.mul continuous_id).continuousOn).log ?_
  exact fun z hz => (by have := hz.1; positivity : 0 < 1 + b * z).ne'

private theorem i2P2Ul_aff_lint {b : ℝ} (hb : 0 < b) :
    IntervalIntegrable (fun z : ℝ => log (1 + b * z)) volume 0 1 :=
  (i2P2Ul_aff_cont hb).intervalIntegrable_of_Icc zero_le_one

private theorem i2P2Ul_log_aff_lint {b : ℝ} (hb : 0 < b) :
    IntervalIntegrable (fun z : ℝ => -log z * log (1 + b * z)) volume 0 1 :=
  (intervalIntegral.intervalIntegrable_log'.neg).mul_continuousOn
    (by simpa only [uIcc_of_le zero_le_one] using i2P2Ul_aff_cont hb)

private theorem i2P2Ul_integral_aff {b : ℝ} (hb : 0 < b) :
    ∫ z in (0 : ℝ)..1, log (1 + b * z) = i2P2Ul_affPrim b 1 := by
  have hd (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (i2P2Ul_affPrim b) (log (1 + b * z)) z :=
    i2P2Ul_affPrim_deriv hb.ne' (by have := hz.1; positivity)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (by simpa only [uIcc_of_le zero_le_one] using hd) (i2P2Ul_aff_lint hb)
  simpa only [i2P2Ul_affPrim, mul_zero, add_zero, log_one, sub_self, sub_zero] using he

private noncomputable def i2P2Ul_logAffPrim (b z : ℝ) : ℝ :=
  (1 - log z) * i2P2Ul_affPrim b z - z - dilogI (-(b * z)) / b

private theorem i2P2Ul_logAffPrim_deriv {b z : ℝ} (hb : 0 < b) (hz : 0 < z) :
    HasDerivAt (i2P2Ul_logAffPrim b) (-log z * log (1 + b * z)) z := by
  have hB : 0 < 1 + b * z := by positivity
  have hL := i2P2Ul_affPrim_deriv hb.ne' hB.ne'
  have hlog := (hasDerivAt_log hz.ne').const_sub 1
  have hm := (((hasDerivAt_id' z).const_mul b).neg)
  have hd := (hasDerivAt_dilogI_of_ne (by nlinarith [mul_pos hb hz] : -(b * z) < 1)
    (neg_ne_zero.mpr (mul_ne_zero hb.ne' hz.ne'))).comp z hm
  have hp := (((hlog.mul hL).sub (hasDerivAt_id' z)).sub (hd.div_const b))
  convert hp using 1
  · rfl
  · unfold i2P2Ul_affPrim
    rw [show 1 - -(b * z) = 1 + b * z by ring]
    field_simp
    ring

private theorem i2P2Ul_logAffPrim_zero {b : ℝ} (hb : 0 < b) :
    Tendsto (i2P2Ul_logAffPrim b) (𝓝[>] 0) (𝓝 0) := by
  have hl := i2P2Ul_affPrim_deriv hb.ne' (z := 0) (by simp)
  have hval : i2P2Ul_affPrim b 0 = 0 := by simp [i2P2Ul_affPrim]
  have hs := hl.tendsto_slope_zero
  rw [hval] at hs
  simp only [zero_add, sub_zero, mul_zero, add_zero, log_one, smul_eq_mul] at hs
  have hquot : Tendsto (fun z => i2P2Ul_affPrim b z / z) (𝓝[>] 0) (𝓝 0) := by
    refine (hs.mono_left (nhdsWithin_mono _ ?_)).congr (fun z => ?_)
    · exact fun z hz => (show (0 : ℝ) < z from hz).ne'
    · rw [inv_mul_eq_div]
  have h0 : Tendsto (fun z : ℝ => z) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hlog : Tendsto (fun z : ℝ => z * log z) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_mul] using
      (continuous_mul_log.continuousAt (x := (0 : ℝ))).continuousWithinAt.tendsto
  have hd : Tendsto (fun z : ℝ => dilogI (-(b * z))) (𝓝[>] 0) (𝓝 0) := by
    have hc : Tendsto (fun z : ℝ => -(b * z)) (𝓝[>] 0) (𝓝 0) := by
      simpa only [mul_zero, neg_zero] using (h0.const_mul b).neg
    change Tendsto (dilogI ∘ fun z : ℝ => -(b * z)) (𝓝[>] 0) (𝓝 0)
    simpa only [dilogI_zero] using
      ((hasDerivAt_dilogI (show (0 : ℝ) < 1 by norm_num)).continuousAt.tendsto.comp hc)
  have h := ((((h0.sub hlog).mul hquot).sub h0).sub (hd.div_const b))
  simp only [sub_self, zero_mul, zero_div] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z (hz : 0 < z)
  unfold i2P2Ul_logAffPrim
  field_simp

private theorem i2P2Ul_integral_log_aff {b : ℝ} (hb : 0 < b) :
    ∫ z in (0 : ℝ)..1, -log z * log (1 + b * z) =
      i2P2Ul_affPrim b 1 - 1 - dilogI (-b) / b := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one
    (fun z hz => i2P2Ul_logAffPrim_deriv hb hz.1) (i2P2Ul_log_aff_lint hb)
    (i2P2Ul_logAffPrim_zero hb)
    ((i2P2Ul_logAffPrim_deriv hb zero_lt_one).continuousAt.continuousWithinAt.tendsto)]
  simp [i2P2Ul_logAffPrim]

private theorem i2P2Ul_ell_factor {t z : ℝ} (ht : 0 < t) (hz : 0 < z) :
    i2P2Ul_ell (t / (1 + t)^2) z =
      log (t / (1 + t)^2) + log (1 + t * z) + log (1 + t⁻¹ * z) - log z := by
  have he : 1 + (t / (1 + t)^2) * (1 - z)^2 / z =
      (t / (1 + t)^2) * (1 + t * z) * (1 + t⁻¹ * z) / z := by
    field_simp
    ring
  unfold i2P2Ul_ell
  rw [he, log_div (by positivity) hz.ne', log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity)]

private theorem i2P2Ul_M_eq_aff {t : ℝ} (ht : 0 < t) :
    i2P2Ul_M t =
      log (t / (1 + t)^2) + i2P2Ul_affPrim t 1 + i2P2Ul_affPrim t⁻¹ 1 + 1 := by
  have hb : 0 < 1 + t := by positivity
  have hrec : 1 + t⁻¹ = (1 + t) / t := by
    field_simp
    ring
  unfold i2P2Ul_M i2P2Ul_affPrim
  rw [log_div ht.ne' (by positivity), log_pow]
  simp only [mul_one, inv_inv]
  rw [hrec, log_div hb.ne' ht.ne']
  field_simp
  ring

/-- Unweighted electron-line integral at the rationalized argument. -/
theorem integral_i2P2Ul_electron {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∫ z in Ioo (0 : ℝ) 1, i2P2Ul_ell (t / (1 + t)^2) z = i2P2Ul_M t := by
  have h0 := intervalIntegrable_const (c := log (t / (1 + t)^2)) (a := 0) (b := 1) (μ := volume)
  have h1 := i2P2Ul_aff_lint ht.1
  have h2 := i2P2Ul_aff_lint (inv_pos.mpr ht.1)
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_congr_Ioo_of_le zero_le_one
      (fun z hz => i2P2Ul_ell_factor ht.1 hz.1),
    intervalIntegral.integral_sub ((h0.add h1).add h2) intervalIntegral.intervalIntegrable_log',
    intervalIntegral.integral_add (h0.add h1) h2, intervalIntegral.integral_add h0 h1,
    i2P2Ul_integral_aff ht.1, i2P2Ul_integral_aff (inv_pos.mpr ht.1),
    integral_log_from_zero, intervalIntegral.integral_const, i2P2Ul_M_eq_aff ht.1]
  simp

/-- Electron-line integral with the additional logarithmic weight. -/
theorem integral_i2P2Ul_electron_log {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∫ z in Ioo (0 : ℝ) 1, -log z * i2P2Ul_ell (t / (1 + t)^2) z =
      i2P2Ul_M t - 1 + (t - t⁻¹) * Li₂ (-t) + t * π^2 / 6 + t * log t^2 / 2 := by
  let c := log (t / (1 + t)^2)
  have h0 := (intervalIntegral.intervalIntegrable_log' (a := 0) (b := 1)).neg.const_mul c
  have h1 := i2P2Ul_log_aff_lint ht.1
  have h2 := i2P2Ul_log_aff_lint (inv_pos.mpr ht.1)
  have h3 : IntervalIntegrable (fun z : ℝ => log z ^ 2) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 (by
      simpa only [sq_abs] using QED.Polylog.ParamHPL.integrableOn_abs_log_pow_Ioo 2)
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  have he (z : ℝ) (hz : z ∈ Ioo (0 : ℝ) 1) :
      -log z * i2P2Ul_ell (t / (1 + t)^2) z =
        c * -log z + -log z * log (1 + t * z) + -log z * log (1 + t⁻¹ * z) +
          log z ^ 2 := by
    rw [i2P2Ul_ell_factor ht.1 hz.1]
    unfold c
    ring
  rw [intervalIntegral.integral_congr_Ioo_of_le zero_le_one he,
    show (∫ x in (0 : ℝ)..1, c * -log x + -log x * log (1 + t * x) +
          -log x * log (1 + t⁻¹ * x) + log x^2) =
        ∫ x in (0 : ℝ)..1, c * (-log) x + -log x * log (1 + t * x) +
          -log x * log (1 + t⁻¹ * x) + log x^2 from rfl,
    intervalIntegral.integral_add ((h0.add h1).add h2) h3,
    intervalIntegral.integral_add (h0.add h1) h2, intervalIntegral.integral_add h0 h1,
    intervalIntegral.integral_const_mul,
    show (∫ z in (0 : ℝ)..1, (-log) z) = 1 by
      change (∫ z in (0 : ℝ)..1, -log z) = 1
      rw [intervalIntegral.integral_neg, integral_log_from_zero]
      simp,
    i2P2Ul_integral_log_aff ht.1,
    i2P2Ul_integral_log_aff (inv_pos.mpr ht.1), intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, QED.ThreeLoopE.i4P2_integral_log_sq_unit,
    i2P2Ul_M_eq_aff ht.1]
  have hd := i3E_dilogI_inv ht.1
  rw [one_div] at hd
  have heq : dilogI (-t) = Li₂ (-t) := dilogI_eq_Li₂ ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hdi : dilogI (-t⁻¹) = -π ^ 2 / 6 - log t ^ 2 / 2 - Li₂ (-t) := by
    rw [heq] at hd
    linarith
  rw [heq, hdi]
  simp only [div_eq_mul_inv, inv_inv]
  unfold c
  ring

end QED.ThreeLoopD
