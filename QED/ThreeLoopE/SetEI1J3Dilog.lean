/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TwoLoop.UnitXCloseDilog
import QED.ThreeLoopD.SetDMastersI3FValXInt
import QED.ThreeLoopD.SetDMastersI3FValE3
import QED.Polylog.ExtraIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# The real dilogarithm on the whole line

The function `dilogI x = -∫₀ˣ log |1 - t| / t dt` is the real part of the dilogarithm for every
real `x`, since the real logarithm of a negative number is the logarithm of its absolute value.
This file records continuity on the line, the derivative away from `1`, and the reflection and
Landen identities in the ranges needed for the last photon of the first set (e) master.
-/

public section

open MeasureTheory Set Real Filter Topology
open QED.TwoLoop.UnitXClose (dilogI dilogKer dilogI_zero hasDerivAt_dilogI continuousOn_dilogKer
  intervalIntegrable_dilogKer)

namespace QED.ThreeLoopE

private theorem i1J3_continuousAt_dilogKer {x : ℝ} (hx : x ≠ 1) : ContinuousAt dilogKer x := by
  rcases lt_or_gt_of_ne hx with h | h
  · exact continuousOn_dilogKer.continuousAt (Iio_mem_nhds h)
  · have h0 : x ≠ 0 := by linarith
    have hc : ContinuousAt (fun t : ℝ => log (1 - t) / t) x :=
      ((continuousAt_const.sub continuousAt_id).log (sub_ne_zero.mpr hx.symm)).div
        continuousAt_id h0
    refine hc.congr ?_
    filter_upwards [isOpen_ne.mem_nhds h0] with t ht
    simp [dilogKer, show t ≠ 0 from ht]

private theorem i1J3_intervalIntegrable_half {y : ℝ} (hy : 1 / 2 ≤ y) :
    IntervalIntegrable dilogKer volume (1 / 2) y := by
  have hl : IntervalIntegrable (fun t : ℝ => log (1 - t)) volume (1 / 2) y := by
    have h := (intervalIntegral.intervalIntegrable_log'
      (a := 1 - 1 / 2) (b := 1 - y)).comp_sub_left 1
    simpa using h
  have hc : ContinuousOn (fun t : ℝ => t⁻¹) (uIcc (1 / 2) y) := by
    refine continuousOn_inv₀.mono fun t ht => ?_
    rw [uIcc_of_le hy] at ht
    exact (lt_of_lt_of_le (by norm_num) ht.1).ne'
  refine (hl.mul_continuousOn hc).congr_uIoo fun t ht => ?_
  rw [uIoo_of_le hy] at ht
  have h0 : t ≠ 0 := (lt_trans (by norm_num) ht.1).ne'
  simp [dilogKer, h0, div_eq_mul_inv]

/-- The kernel `log |1 - t| / t` is integrable on every bounded interval. -/
theorem i1J3_intervalIntegrable_dilogKer (x y : ℝ) : IntervalIntegrable dilogKer volume x y := by
  have H (z : ℝ) : IntervalIntegrable dilogKer volume (1 / 2) z := by
    rcases le_total (1 / 2) z with h | h
    · exact i1J3_intervalIntegrable_half h
    · exact intervalIntegrable_dilogKer (by norm_num) (h.trans_lt (by norm_num))
  exact (H x).symm.trans (H y)

/-- The real dilogarithm is continuous on the whole line, including at `1`. -/
theorem i1J3_continuous_dilogI : Continuous dilogI :=
  (intervalIntegral.continuous_primitive i1J3_intervalIntegrable_dilogKer 0).neg

/-- On both sides of `1` the derivative of the real dilogarithm is `-log |1 - x| / x`. -/
theorem i1J3_hasDerivAt_dilogI {x : ℝ} (hx : x ≠ 1) : HasDerivAt dilogI (-dilogKer x) x := by
  have hm : StronglyMeasurableAtFilter dilogKer (𝓝 x) :=
    ContinuousAt.stronglyMeasurableAtFilter isOpen_ne
      (fun _ h => i1J3_continuousAt_dilogKer h) x hx
  exact (intervalIntegral.integral_hasDerivAt_right (i1J3_intervalIntegrable_dilogKer 0 x) hm
    (i1J3_continuousAt_dilogKer hx)).neg

private theorem i1J3_dilogI_one : dilogI 1 = π ^ 2 / 6 := by
  have he : (∫ x in (0 : ℝ)..1, dilogKer x) = ∫ x in (0 : ℝ)..1, log (1 - x) / x := by
    refine intervalIntegral.integral_congr_uIoo fun x hx => ?_
    rw [uIoo_of_le zero_le_one] at hx
    simp [dilogKer, hx.1.ne']
  rw [dilogI, he, QED.Polylog.intervalIntegrable_and_integral_log_one_sub_div.2]
  ring

private noncomputable def i1J3Reflect (x : ℝ) : ℝ :=
  dilogI x + dilogI (1 - x) + log x * log (1 - x)

private theorem i1J3Reflect_deriv {x : ℝ} (h0 : x ≠ 0) (h1 : x ≠ 1) :
    HasDerivAt i1J3Reflect 0 x := by
  have h1' : 1 - x ≠ 0 := sub_ne_zero.mpr h1.symm
  have hs := (hasDerivAt_id' x).const_sub 1
  have hn : 1 - x ≠ 1 := fun h => h0 (by linarith)
  have hd := (i1J3_hasDerivAt_dilogI h1).add ((i1J3_hasDerivAt_dilogI hn).comp x hs)
  refine (hd.add ((hasDerivAt_log h0).mul (hs.log h1'))).congr_deriv ?_
  simp only [dilogKer, h0, h1', ite_false, sub_sub_cancel]
  field_simp
  ring

private theorem i1J3_tendsto_log_mul_log :
    Tendsto (fun x : ℝ => log x * log (1 - x)) (𝓝[≠] 0) (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => log (1 - x) / x) (𝓝[≠] 0) (𝓝 (-1)) :=
    QED.TwoLoop.UnitXClose.tendsto_log_one_sub_div
  have h2 : Tendsto (fun x : ℝ => x * log x) (𝓝[≠] 0) (𝓝 0) := by
    have h := (continuous_mul_log.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    simpa using h
  have h := h2.mul h1
  rw [zero_mul] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx' : x ≠ 0 := hx
  field_simp

private theorem i1J3Reflect_tendsto : Tendsto i1J3Reflect (𝓝[≠] 0) (𝓝 (π ^ 2 / 6)) := by
  have hc : Continuous fun x : ℝ => dilogI x + dilogI (1 - x) :=
    i1J3_continuous_dilogI.add (i1J3_continuous_dilogI.comp (continuous_const.sub continuous_id))
  have h := ((hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))).add
    i1J3_tendsto_log_mul_log
  simp only [sub_zero, dilogI_zero, i1J3_dilogI_one, zero_add, add_zero] at h
  exact h

private theorem i1J3Reflect_eq {s : Set ℝ} (hs : IsOpen s) (hc : IsPreconnected s)
    (h0 : ∀ x ∈ s, x ≠ 0 ∧ x ≠ 1) (hn : (𝓝[s] (0 : ℝ)).NeBot) {x : ℝ} (hx : x ∈ s) :
    i1J3Reflect x = π ^ 2 / 6 := by
  have H (y : ℝ) (hy : y ∈ s) : i1J3Reflect y = i1J3Reflect x :=
    hs.is_const_of_deriv_eq_zero hc
      (fun z hz => (i1J3Reflect_deriv (h0 z hz).1 (h0 z hz).2).differentiableAt
        |>.differentiableWithinAt)
      (fun z hz => (i1J3Reflect_deriv (h0 z hz).1 (h0 z hz).2).deriv) hy hx
  have ht : Tendsto i1J3Reflect (𝓝[s] 0) (𝓝 (π ^ 2 / 6)) :=
    i1J3Reflect_tendsto.mono_left (nhdsWithin_mono _ fun y hy => (h0 y hy).1)
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) ht
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact (H y hy).symm

/-- Reflection for the real dilogarithm at every nonzero `x < 1`, negative `x` included:
`Li₂ x + Re Li₂ (1 - x) = π²/6 - log |x| log (1 - x)`. -/
theorem i1J3_dilogI_reflection {x : ℝ} (h0 : x ≠ 0) (h1 : x < 1) :
    dilogI x + dilogI (1 - x) = π ^ 2 / 6 - log x * log (1 - x) := by
  have H : i1J3Reflect x = π ^ 2 / 6 := by
    rcases lt_or_gt_of_ne h0 with h | h
    · refine i1J3Reflect_eq isOpen_Iio isPreconnected_Iio (fun y hy => ?_) inferInstance
        (show x ∈ Iio 0 from h)
      have hy' : y < 0 := hy
      exact ⟨hy'.ne, by linarith⟩
    · refine i1J3Reflect_eq isOpen_Ioo isPreconnected_Ioo
        (fun y hy => ⟨hy.1.ne', hy.2.ne⟩) ?_ (show x ∈ Ioo 0 1 from ⟨h, h1⟩)
      rw [nhdsWithin_Ioo_eq_nhdsGT zero_lt_one]
      infer_instance
  unfold i1J3Reflect at H
  linarith

private theorem i1J3_landen_lt {x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    dilogI (1 - 1 / x) + dilogI (1 - x) = -(log x ^ 2) / 2 := by
  have h := QED.ThreeLoopD.i3X_dilogI_landen (x := 1 - x) ⟨by linarith, by linarith⟩
  rw [sub_sub_cancel] at h
  have he : 1 - 1 / x = -((1 - x) / x) := by field_simp; ring
  rw [he, h]
  ring

/-- Landen's identity for a positive ratio: `Li₂ (1 - 1/x) + Li₂ (1 - x) = -log² x / 2`. -/
theorem i1J3_dilogI_landen {x : ℝ} (hx : 0 < x) :
    dilogI (1 - 1 / x) + dilogI (1 - x) = -(log x ^ 2) / 2 := by
  rcases lt_trichotomy x 1 with h | rfl | h
  · exact i1J3_landen_lt hx h
  · simp
  · have H := i1J3_landen_lt (one_div_pos.mpr hx) ((div_lt_one hx).mpr h)
    rw [one_div_one_div, one_div x, log_inv] at H
    rw [one_div]
    linear_combination H

end QED.ThreeLoopE
