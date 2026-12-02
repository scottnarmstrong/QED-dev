/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI5C2Angular
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Off-diagonal derivative of the angular correction

The real parameter integrals for the degree-two angular correction give its
derivative in the logarithm parameter below the coincidence point.
-/

public section

open Set Filter Topology MeasureTheory

namespace QED.ThreeLoopD

private noncomputable def i5C2LogSlope (x : ℝ) : ℝ :=
  dslope Real.log 1 (1 + x ^ 2)

private theorem continuousOn_i5C2LogSlope {b : ℝ} :
    ContinuousOn i5C2LogSlope (Icc 0 b) := by
  have hc : ContinuousOn (dslope Real.log 1) (Ioi (0 : ℝ)) :=
    (continuousOn_dslope (Ioi_mem_nhds zero_lt_one)).2
      ⟨fun _ hx => (Real.continuousAt_log (ne_of_gt hx)).continuousWithinAt,
        (Real.hasDerivAt_log one_ne_zero).differentiableAt⟩
  refine hc.comp (f := fun x => 1 + x ^ 2) ?_ ?_
  · fun_prop
  · intro x _
    exact show 0 < 1 + x ^ 2 by positivity

private theorem i5C2LogSlope_eq {x : ℝ} (hx : 0 < x) :
    i5C2LogSlope x = Real.log (1 + x ^ 2) / x ^ 2 := by
  unfold i5C2LogSlope
  rw [dslope_of_ne _ (by have := sq_pos_of_pos hx; linarith), slope_def_field,
    Real.log_one, sub_zero, add_sub_cancel_left]

private noncomputable def i5C2WCont (j : ℝ) : ℝ :=
  -2 * Real.log 2 + (1 + j ^ 2) * i5C2LogSlope j

private noncomputable def i5C2JDiagCont (j : ℝ) : ℝ :=
  -1 + (1 + j ^ 2) * i5C2LogSlope j

private theorem i5C2WCont_eq {j : ℝ} (hj : 0 < j) : i5C2WCont j = i5C2AngularW j := by
  unfold i5C2WCont i5C2AngularW
  rw [i5C2LogSlope_eq hj]
  ring

private theorem i5C2JDiagCont_eq {j : ℝ} (hj : 0 < j) :
    i5C2JDiagCont j = i5C2AngularJ j j := by
  unfold i5C2JDiagCont i5C2AngularJ
  rw [i5C2LogSlope_eq hj, neg_div, div_self hj.ne']
  ring

private theorem continuousOn_i5C2AngularAB {k b : ℝ} (hb : b < k) (hk : 0 < k) :
    ContinuousOn (i5C2AngularA k) (Icc 0 b) ∧
    ContinuousOn (i5C2AngularB k) (Icc 0 b) := by
  have hd : ∀ j ∈ Icc (0 : ℝ) b, (k - j) * (1 + j * k) ≠ 0 := by
    intro j hj
    have hj0 := hj.1
    exact mul_ne_zero (sub_pos.mpr (hj.2.trans_lt hb)).ne' (by positivity)
  exact ⟨ContinuousOn.div (by fun_prop) (by fun_prop) hd,
    ContinuousOn.div (by fun_prop) (by fun_prop) hd⟩

private theorem continuousOn_i5C2AngularJ {k b : ℝ} (hk : 0 < k) :
    ContinuousOn (i5C2AngularJ k) (Icc 0 b) := by
  refine (by fun_prop : ContinuousOn (fun j => -j / k) (Icc 0 b)).add
    (continuousOn_const.mul (Real.continuousOn_log.comp (by fun_prop) ?_))
  intro j hj
  have hj0 := hj.1
  exact show 1 + k * j ≠ 0 by positivity

private noncomputable def i5C2AngularJIntegrand (k j : ℝ) : ℝ :=
  i5C2AngularA k j * i5C2AngularJ k j + i5C2AngularB k j * i5C2JDiagCont j

private noncomputable def i5C2AngularWIntegrand (k j : ℝ) : ℝ :=
  i5C2AngularA k j * i5C2AngularW k + i5C2AngularB k j * i5C2WCont j

private theorem continuousOn_i5C2AngularIntegrands {k b : ℝ} (hk : 0 < k) (hb : b < k) :
    ContinuousOn (i5C2AngularJIntegrand k) (Icc 0 b) ∧
    ContinuousOn (i5C2AngularWIntegrand k) (Icc 0 b) := by
  obtain ⟨hA, hB⟩ := continuousOn_i5C2AngularAB hb hk
  have hL : ContinuousOn (fun j => (1 + j ^ 2) * i5C2LogSlope j) (Icc 0 b) :=
    (by fun_prop : ContinuousOn (fun j : ℝ => 1 + j ^ 2) (Icc 0 b)).mul
      continuousOn_i5C2LogSlope
  exact ⟨(hA.mul (continuousOn_i5C2AngularJ hk)).add (hB.mul (continuousOn_const.add hL)),
    (hA.mul continuousOn_const).add (hB.mul (continuousOn_const.add hL))⟩

private theorem i5C2AngularCorrection_eq {k a : ℝ} (ha : 0 ≤ a) :
    i5C2AngularCorrection k a =
      2 * (∫ j in (0 : ℝ)..a, i5C2AngularJIntegrand k j) +
      2 * (∫ j in (0 : ℝ)..a, i5C2AngularWIntegrand k j) + i5C2AngularW2 k := by
  simp only [i5C2AngularCorrection, intervalIntegral.integral_of_le ha,
    integral_Ioc_eq_integral_Ioo]
  congr 3
  · apply setIntegral_congr_fun measurableSet_Ioo
    intro j hj
    simp only [i5C2AngularJIntegrand, i5C2JDiagCont_eq hj.1]
  · apply setIntegral_congr_fun measurableSet_Ioo
    intro j hj
    simp only [i5C2AngularWIntegrand, i5C2WCont_eq hj.1]

private theorem hasDerivAt_i5C2ParamPrimitive {f : ℝ → ℝ} {a b : ℝ}
    (ha : a ∈ Ioo 0 b) (hf : ContinuousOn f (Icc 0 b)) :
    HasDerivAt (fun x => ∫ t in (0 : ℝ)..x, f t) (f a) a := by
  have hc := hf.mono (Ioo_subset_Icc_self (a := 0) (b := b))
  apply intervalIntegral.integral_hasDerivAt_right
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ha.1.le]
    exact hf.mono (Icc_subset_Icc_right ha.2.le)
  · exact ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo hc a ha
  · exact hc.continuousAt (isOpen_Ioo.mem_nhds ha)

/-- Derivative of the angular correction strictly below coincidence. -/
theorem hasDerivAt_i5C2AngularCorrection {k a : ℝ} (hk : k ∈ Ioo 0 1)
    (ha : a ∈ Ioo 0 k) :
    HasDerivAt (i5C2AngularCorrection k)
      (2 * (i5C2AngularA k a * (i5C2AngularJ k a + i5C2AngularW k) +
        i5C2AngularB k a * (i5C2AngularJ a a + i5C2AngularW a))) a := by
  obtain ⟨b, hab, hbk⟩ := exists_between ha.2
  obtain ⟨hj, hw⟩ := continuousOn_i5C2AngularIntegrands hk.1 hbk
  have hdj := hasDerivAt_i5C2ParamPrimitive ⟨ha.1, hab⟩ hj
  have hdw := hasDerivAt_i5C2ParamPrimitive ⟨ha.1, hab⟩ hw
  have hd := ((hdj.const_mul 2).add (hdw.const_mul 2)).add_const (i5C2AngularW2 k)
  refine (hd.congr_deriv ?_).congr_of_eventuallyEq ?_
  · simp only [i5C2AngularJIntegrand, i5C2AngularWIntegrand,
      i5C2JDiagCont_eq ha.1, i5C2WCont_eq ha.1]
    ring
  · filter_upwards [Ioi_mem_nhds ha.1] with x hx using i5C2AngularCorrection_eq hx.le

private theorem tendsto_i5C2ParamPrimitive_zero {f : ℝ → ℝ} {b : ℝ}
    (hb : 0 < b) (hf : ContinuousOn f (Icc 0 b)) :
    Tendsto (fun x => ∫ t in (0 : ℝ)..x, f t) (𝓝[>] 0) (𝓝 0) := by
  have hi : IntervalIntegrable f volume 0 b := by
    apply ContinuousOn.intervalIntegrable
    rwa [uIcc_of_le hb.le]
  have hc := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := 0) (b := b)
    (by rw [uIcc_of_le hb.le]; exact (intervalIntegrable_iff_integrableOn_Icc_of_le hb.le).1 hi)
  rw [uIcc_of_le hb.le] at hc
  have ht := (hc 0 ⟨le_rfl, hb.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGT hb)
  simpa only [ContinuousWithinAt, intervalIntegral.integral_same] using ht

/-- At zero logarithm parameter only the squared angular-weight moment remains. -/
theorem tendsto_i5C2AngularCorrection_zero {k : ℝ} (hk : k ∈ Ioo 0 1) :
    Tendsto (i5C2AngularCorrection k) (𝓝[>] 0) (𝓝 (i5C2AngularW2 k)) := by
  obtain ⟨b, hb, hbk⟩ := exists_between hk.1
  obtain ⟨hj, hw⟩ := continuousOn_i5C2AngularIntegrands hk.1 hbk
  have htj := (tendsto_i5C2ParamPrimitive_zero hb hj).const_mul 2
  have htw := (tendsto_i5C2ParamPrimitive_zero hb hw).const_mul 2
  have ht := (htj.add htw).add_const (i5C2AngularW2 k)
  simp only [mul_zero, add_zero, zero_add] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx using (i5C2AngularCorrection_eq hx.le).symm

end QED.ThreeLoopD
