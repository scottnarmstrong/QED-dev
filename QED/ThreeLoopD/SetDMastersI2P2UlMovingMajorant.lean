/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import QED.Polylog.LiCalculus
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-!
# An integrable majorant for the moving-letter primitives

The derivative of the majorant controls a primitive step with either
fixed singular kernel. The majorant itself is integrable on the
full interval and vanishes at zero.
-/

public section

open Set Real MeasureTheory Filter Topology
open scoped Interval

namespace QED.ThreeLoopD

/-- Majorant for the moving-letter primitives at an interior upper endpoint. -/
@[expose] noncomputable def i2P2Ul_moveP (v : ℝ) : ℝ := sqrt v/sqrt (1-v)

/-- Derivative of the primitive majorant. -/
@[expose] noncomputable def i2P2Ul_moveP' (v : ℝ) : ℝ :=
  i2P2Ul_moveP v*(1/v+1/(1-v))/2

theorem i2P2Ul_moveP_pos {v : ℝ} (hv : v ∈ Ioo (0:ℝ) 1) : 0 < i2P2Ul_moveP v :=
  div_pos (sqrt_pos.2 hv.1) (sqrt_pos.2 (sub_pos.mpr hv.2))

theorem i2P2Ul_moveP'_nonneg {v : ℝ} (hv : v ∈ Ioo (0:ℝ) 1) : 0 ≤ i2P2Ul_moveP' v := by
  have h := (i2P2Ul_moveP_pos hv).le
  have hv1 := sub_pos.mpr hv.2
  unfold i2P2Ul_moveP'
  exact div_nonneg (mul_nonneg h (add_nonneg (one_div_nonneg.mpr hv.1.le)
    (one_div_nonneg.mpr hv1.le))) two_pos.le

theorem hasDerivAt_i2P2Ul_moveP {v : ℝ} (hv : v ∈ Ioo (0:ℝ) 1) :
    HasDerivAt i2P2Ul_moveP (i2P2Ul_moveP' v) v := by
  have h0 := hv.1
  have h1 := sub_pos.mpr hv.2
  have s0 := sqrt_pos.2 h0
  have s1 := sqrt_pos.2 h1
  have d0 := hasDerivAt_sqrt h0.ne'
  have d1 := (hasDerivAt_sqrt h1.ne').comp v ((hasDerivAt_id' v).const_sub 1)
  refine (d0.div d1 s1.ne').congr_deriv ?_
  let a := sqrt v
  let b := sqrt (1-v)
  change (1/(2*a)*b-a*(1/(2*b)*(-1)))/b^2 = a/b*(1/v+1/(1-v))/2
  have ea : a^2 = v := sq_sqrt h0.le
  have eb : b^2 = 1-v := sq_sqrt h1.le
  rw [← eb, ← ea]
  field_simp [show a ≠ 0 from s0.ne',show b ≠ 0 from s1.ne']
  ring

private theorem i2P2Ul_moveP_continuousAt {v : ℝ} (hv : v < 1) :
    ContinuousAt i2P2Ul_moveP v := by
  unfold i2P2Ul_moveP
  have hc : ContinuousAt (fun x : ℝ => sqrt (1-x)) v :=
    continuous_sqrt.continuousAt.comp (continuousAt_const.sub continuousAt_id)
  exact continuous_sqrt.continuousAt.div hc (sqrt_pos.2 (sub_pos.mpr hv)).ne'

theorem tendsto_i2P2Ul_moveP_zero : Tendsto i2P2Ul_moveP (𝓝[>] 0) (𝓝 0) := by
  have hc := i2P2Ul_moveP_continuousAt (v := 0) zero_lt_one
  simpa [i2P2Ul_moveP] using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))

theorem tendsto_i2P2Ul_one_sub_moveP_one :
    Tendsto (fun v => (1-v)*i2P2Ul_moveP v) (𝓝[<] 1) (𝓝 0) := by
  have ht : Tendsto (fun v : ℝ => sqrt v*sqrt (1-v)) (𝓝[<] 1) (𝓝 0) := by
    have hc : ContinuousAt (fun v : ℝ => sqrt v*sqrt (1-v)) 1 := by fun_prop
    simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio (1:ℝ)))
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with v (hv : v < 1)
  have h := sub_pos.mpr hv
  let b := sqrt (1-v)
  change sqrt v*b = (1-v)*(sqrt v/b)
  have eb : b^2 = 1-v := sq_sqrt h.le
  rw [← eb]
  field_simp [show b ≠ 0 from (sqrt_pos.2 h).ne']

theorem integrableOn_i2P2Ul_moveP : IntegrableOn i2P2Ul_moveP (Ioo 0 1) := by
  have h := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
    (by norm_num : -1 < (-(1/2):ℝ))
  have hi := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1
    (by simpa using (h.comp_sub_left 1).symm :
      IntervalIntegrable (fun v : ℝ => (1-v)^(-(1/2):ℝ)) volume 0 1)
  have hm : Measurable i2P2Ul_moveP := by unfold i2P2Ul_moveP; fun_prop
  refine hi.mono' hm.aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioo (fun v hv => ?_))
  have hv1 := sub_pos.mpr hv.2
  rw [Real.norm_eq_abs, abs_of_nonneg (i2P2Ul_moveP_pos hv).le,
    rpow_neg hv1.le, ← sqrt_eq_rpow, i2P2Ul_moveP, ← one_div]
  exact div_le_div_of_nonneg_right ((sqrt_le_one).2 hv.2.le) (sqrt_nonneg _)

theorem integral_i2P2Ul_moveP' {b : ℝ} (hb : b ∈ Ioo (0:ℝ) 1) :
    IntegrableOn i2P2Ul_moveP' (Ioo 0 b) ∧ (∫ v in Ioo 0 b, i2P2Ul_moveP' v) = i2P2Ul_moveP b := by
  have hc := i2P2Ul_moveP_continuousAt hb.2
  have hi := QED.Polylog.intervalIntegrable_and_integral_eq_of_nonneg' hb.1
    (fun v hv => hasDerivAt_i2P2Ul_moveP ⟨hv.1,hv.2.trans hb.2⟩)
    (fun v hv => i2P2Ul_moveP'_nonneg ⟨hv.1,hv.2.trans hb.2⟩)
    tendsto_i2P2Ul_moveP_zero (hc.tendsto.mono_left nhdsWithin_le_nhds)
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hb.1.le,
    intervalIntegral.integral_of_le hb.1.le, integral_Ioc_eq_integral_Ioo, sub_zero] at hi
  exact hi

theorem i2P2Ul_moveP'_dom {v : ℝ} (hv : v ∈ Ioo (0:ℝ) 1) :
    (1/sqrt v)*(1/(1-v)) ≤ 2*i2P2Ul_moveP' v := by
  have h0 := sqrt_pos.2 hv.1
  have h1 := sub_pos.mpr hv.2
  have h2 := sqrt_pos.2 h1
  have hs : sqrt (1-v) ≤ 1 := sqrt_le_one.2 (by linarith [hv.1])
  have he : 2*i2P2Ul_moveP' v = (1/sqrt v)*(1/(1-v))*(1/sqrt (1-v)) := by
    unfold i2P2Ul_moveP' i2P2Ul_moveP
    have hh : 1/v+1/(1-v) = 1/(v*(1-v)) := by
      field_simp [hv.1.ne',h1.ne']
      ring
    rw [hh]
    let a := sqrt v
    let b := sqrt (1-v)
    change 2*(a/b*(1/(v*(1-v)))/2) = (1/a)*(1/(1-v))*(1/b)
    have ea : a^2 = v := sq_sqrt hv.1.le
    rw [← ea]
    field_simp [show a ≠ 0 from h0.ne',show b ≠ 0 from h2.ne',h1.ne']
  rw [he]
  exact le_mul_of_one_le_right (by positivity) ((one_le_div h2).2 hs)

end QED.ThreeLoopD
