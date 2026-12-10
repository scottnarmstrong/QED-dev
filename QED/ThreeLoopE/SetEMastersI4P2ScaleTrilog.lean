/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4P2ScaleLogSq
public import QED.Polylog.ExtraIntegrals
import QED.ThreeLoopE.SetEMastersI4P1ScalePole
import QED.Polylog.ParamHPL
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Set (e), master I₄: endpoints of the real trilogarithm

The integral form agrees with the power series on the unit interval.
A logarithm of the scale times a vanishing affine logarithm then has a
trilogarithmic value under the scale pole.
-/

@[expose] public section

open MeasureTheory Set Real Filter Topology QED.Polylog
open QED.TwoLoop.UnitXClose

namespace QED.ThreeLoopE

@[simp] theorem i4Trilog_zero : i4Trilog 0 = 0 := by simp [i4Trilog]

theorem i4Trilog_eq_Li₃ {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) : i4Trilog x = Li₃ x := by
  have hd : ∀ t ∈ Ioo (-1 : ℝ) 1,
      HasDerivAt (i4Trilog - Li₃) 0 t := by
    intro t ht
    rcases eq_or_ne t 0 with rfl | h
    · simpa only [i4TrilogKernel, ite_true, sub_self] using
        (i4_hasDerivAt_trilog zero_lt_one).sub hasDerivAt_Li₃_zero
    · have hL : |t| < 1 := abs_lt.mpr ht
      simpa only [dilogI_eq_Li₂ ht, sub_self] using
        (i4_hasDerivAt_trilog_of_ne ht.2 h).sub (hasDerivAt_Li₃ hL h)
  have he := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hd t ht).deriv) hx (show (0 : ℝ) ∈ Ioo (-1) 1 by norm_num)
  simpa only [Pi.sub_apply, i4Trilog_zero, Li₃_zero, sub_zero, sub_eq_zero] using he

theorem i4_tendsto_trilog_one : Tendsto i4Trilog (𝓝[<] 1) (𝓝 zeta3) := by
  refine tendsto_Li₃_one_left.congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (s := Iio (1 : ℝ)) (Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 1))]
    with x h₁ h₀
  exact (i4Trilog_eq_Li₃ ⟨h₀, h₁⟩).symm

private noncomputable def i4ScaleLogLogDivPrim (b s : ℝ) : ℝ :=
  -log s * dilogI (b * s) + i4Trilog (b * s)

private theorem i4_hasDerivAt_scale_log_log_div_prim {b s : ℝ} (hb : b < 1) (h0 : b ≠ 0)
    (hs : s ∈ Ioo 0 1) :
    HasDerivAt (i4ScaleLogLogDivPrim b) (log s * log (1 - b * s) / s) s := by
  have hh := i4_scale_mul_lt_one hb (Ioo_subset_Icc_self hs)
  have hg := ((hasDerivAt_id' s).const_mul b)
  have hLi := (hasDerivAt_dilogI_of_ne hh (mul_ne_zero h0 hs.1.ne')).comp s hg
  have hTr := (i4_hasDerivAt_trilog_of_ne hh (mul_ne_zero h0 hs.1.ne')).comp s hg
  have h := ((hasDerivAt_log hs.1.ne').neg.mul hLi).add hTr
  refine h.congr_deriv ?_
  simp only [Function.comp_apply, mul_one, Pi.neg_apply]
  field_simp [hs.1.ne']
  ring

private theorem i4_tendsto_scale_log_log_div_prim_zero (b : ℝ) :
    Tendsto (i4ScaleLogLogDivPrim b) (𝓝[>] 0) (𝓝 0) := by
  have hd := ((hasDerivAt_dilogI (show b * (0 : ℝ) < 1 by simp)).comp 0
    ((hasDerivAt_id' (0 : ℝ)).const_mul b))
  have hD : Tendsto (fun s : ℝ => dilogI (b * s) / s) (𝓝[>] 0) (𝓝 b) := by
    have hh := hd.tendsto_slope_zero_right
    simpa [dilogKer, Function.comp_def, div_eq_mul_inv, mul_comm] using hh
  have hL : Tendsto (fun s : ℝ => s * log s) (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.continuous_mul_log.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have ht := hL.mul hD
  rw [zero_mul] at ht
  have hp : Tendsto (fun s : ℝ => log s * dilogI (b * s)) (𝓝[>] 0) (𝓝 0) := by
    refine ht.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have h : 0 < s := hs
    field_simp
  have hTc : ContinuousAt (fun s : ℝ => i4Trilog (b * s)) 0 := by
    apply ContinuousAt.comp (f := fun s : ℝ => b * s) (g := i4Trilog)
    · rw [mul_zero]
      exact (i4_hasDerivAt_trilog zero_lt_one).continuousAt
    · fun_prop
  have hT := hTc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  simp only [mul_zero, i4Trilog_zero] at hT
  have h := hp.neg.add hT
  simp only [neg_zero, add_zero] at h
  exact h.congr fun s => by unfold i4ScaleLogLogDivPrim; ring

theorem i4_scale_log_log_div_value {b : ℝ} (hb : b < 1) :
    (∫ s in Ioo (0 : ℝ) 1, log s * log (1 - b * s) / s) = i4Trilog b := by
  by_cases h : b = 0
  · subst b
    simp
  let G (s : ℝ) := b * dilogKer (b * s)
  have hc : ContinuousOn G (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    exact (continuousOn_dilogKer.comp (by fun_prop)
      fun s hs => i4_scale_mul_lt_one hb hs).const_mul b
  have hi := intervalIntegral.intervalIntegrable_log'.continuousOn_mul hc
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hi
  have hi' : IntegrableOn (fun s => log s * log (1 - b * s) / s) (Ioo 0 1) := by
    refine hi.congr_fun ?_ measurableSet_Ioo
    intro s hs
    unfold G dilogKer
    dsimp only
    rw [ite_eq_right (mul_ne_zero h hs.1.ne')]
    field_simp [hs.1.ne']
  have hcont : ContinuousAt (i4ScaleLogLogDivPrim b) 1 := by
    have hg : ContinuousAt (fun s : ℝ => b * s) 1 := by fun_prop
    have hLi := (hasDerivAt_dilogI (show b * 1 < 1 by simpa using hb)).continuousAt.comp hg
    have hTr := (i4_hasDerivAt_trilog (show b * 1 < 1 by simpa using hb)).continuousAt.comp hg
    exact ((continuousAt_log one_ne_zero).neg.mul hLi).add hTr
  have h₁ := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))
  rw [show i4ScaleLogLogDivPrim b 1 = i4Trilog b by simp [i4ScaleLogLogDivPrim]] at h₁
  rw [ParamHPL.setIntegral_Ioo_deriv zero_lt_one
    (fun _ hs => i4_hasDerivAt_scale_log_log_div_prim hb h hs)
    hi' (i4_tendsto_scale_log_log_div_prim_zero b) h₁, sub_zero]

end QED.ThreeLoopE

end
