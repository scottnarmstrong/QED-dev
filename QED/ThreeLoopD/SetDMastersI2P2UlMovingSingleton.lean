/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI2P2UlMovingConnection
import QED.Polylog.ParamHPL
import QED.Polylog.ExtraIntegrals

/-!
# Single moving letters and the fixed endpoint values

The primitive of a single nonzero letter is an affine logarithm.
This gives the fixed weight-two endpoint used in the deletion system.
-/

public section

open Set Real Filter Topology MeasureTheory

namespace QED.ThreeLoopD

theorem i2P2Ul_moveG_zero_letter (t v : ℝ) :
    i2P2Ul_moveG [.zero] t v = log v := by
  norm_num [i2P2Ul_moveG,i2P2Ul_moveZero,Nat.factorial]

private theorem hasDerivAt_i2P2Ul_singleton_log {a : I2UlLetter}
    (ha : a ≠ .zero) {t v : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun y => log (1-y/i2P2Ul_letter a t)) (i2P2Ul_moveKer a t v) v := by
  let A := i2P2Ul_letter a t
  have hA : A ≠ 0 := i2P2Ul_letter_ne ha ht
  have hV : v-A ≠ 0 := i2P2Ul_moveKer_ne ht hv
  have h : 1-v/A ≠ 0 := by
    rw [show 1-v/A = (A-v)/A by rw [sub_div,div_self hA]]
    exact div_ne_zero (sub_ne_zero.mpr (sub_ne_zero.mp hV).symm) hA
  have d := (((hasDerivAt_id' v).div_const A).const_sub 1).log h
  refine d.congr_deriv ?_
  change -(1/A)/(1-v/A) = (v-A)⁻¹
  have hV' : A-v ≠ 0 := sub_ne_zero.mpr (sub_ne_zero.mp hV).symm
  field_simp [hA, hV, hV']
  ring

theorem i2P2Ul_moveG_singleton {a : I2UlLetter} (ha : a ≠ .zero)
    {t v : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) 1) :
    i2P2Ul_moveG [a] t v = log (1-v/i2P2Ul_letter a t) := by
  have hg (y : ℝ) (hy : y ∈ Ioo (0:ℝ) 1) :
      HasDerivAt (i2P2Ul_moveG [a] t) (i2P2Ul_moveKer a t y) y := by
    simpa only [i2P2Ul_moveG_nil,mul_one] using hasDerivAt_i2P2Ul_moveG_upper a [] ht hy
  have hz : i2P2Ul_moveZero [a] = false := by simp [i2P2Ul_moveZero,ha]
  have hc : ContinuousAt (fun y => log (1-y/i2P2Ul_letter a t)) 0 := by
    apply ContinuousAt.log (continuousAt_const.sub (continuousAt_id.div_const _))
    simp
  have hl := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  simp only [zero_div,sub_zero,log_one] at hl
  exact QED.Polylog.ParamHPL.eqOn_of_hasDerivAt_of_tendsto_left zero_lt_one hg
    (fun _ hy => hasDerivAt_i2P2Ul_singleton_log ha ht hy)
    (tendsto_i2P2Ul_moveG_zero hz ht) hl hv

theorem i2P2Ul_moveG_00_end (t : ℝ) : i2P2Ul_moveG [.zero,.zero] t 1 = 0 := by
  norm_num [i2P2Ul_moveG,i2P2Ul_moveZero,Nat.factorial]

theorem i2P2Ul_moveG_01_end {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    i2P2Ul_moveG [.zero,.one] t 1 = -(π^2/6) := by
  rw [i2P2Ul_moveG_cons_of_false (by decide : i2P2Ul_moveZero [.zero,.one] = false)]
  have he (v : ℝ) (hv : v ∈ Ioo (0:ℝ) 1) :
      i2P2Ul_moveKer .zero t v*i2P2Ul_moveG [.one] t v = log (1-v)/v := by
    rw [i2P2Ul_moveKer_fixed.1, i2P2Ul_moveG_singleton (by decide) ht hv, i2P2Ul_letter,
      div_one]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioo he, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one]
  exact QED.Polylog.intervalIntegrable_and_integral_log_one_sub_div.2

end QED.ThreeLoopD
