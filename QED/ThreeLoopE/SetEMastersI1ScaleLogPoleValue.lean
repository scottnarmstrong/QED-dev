/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI1BoundaryLogs
public import QED.TwoLoop.UnitXCloseDilog
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Scale-first simple-pole value with its asymptotic term removed

The affine logarithm at a simple pole has a logarithmic-square
primitive and a dilogarithm term. Subtracting the primitive at a
unit pole removes its infinite-scale polynomial in the logarithm.
-/

public section

open Real Filter Topology Set MeasureTheory
open QED.TwoLoop.UnitXClose (dilogI dilogKer hasDerivAt_dilogI)

namespace QED.ThreeLoopE

/-- The subtracted logarithm at one scale pole. -/
@[expose] noncomputable def i1ScaleRegularLogPole (w b x : ℝ) : ℝ :=
  log (1+w*x)/(x+b)-(log (1+x)+log w)/(1+x)

/-- Primitive after removing the unit-pole asymptotic term. -/
@[expose] noncomputable def i1ScaleRegularLogPolePrim (w b x : ℝ) : ℝ :=
  (log (x+b)^2-log (1+x)^2)/2 + log w*(log (x+b)-log (1+x)) +
    dilogI (-(1/w-b)/(x+b))

/-- The dilogarithm argument is below its cut for every nonnegative scale. -/
theorem hasDerivAt_i1ScaleRegularLogPolePrim {w b x : ℝ}
    (hw : 0 < w) (hb : 0 < b) (hx : 0 ≤ x) :
    HasDerivAt (i1ScaleRegularLogPolePrim w b) (i1ScaleRegularLogPole w b x) x := by
  let c := 1/w-b
  let f (t : ℝ) := -c/(t+b)
  have hxb := add_pos_of_nonneg_of_pos hx hb
  have hx1 := add_pos_of_pos_of_nonneg zero_lt_one hx
  have hwa : 0 < 1/w := one_div_pos.mpr hw
  have Ef : 1-f x = (x+1/w)/(x+b) := by
    unfold f c
    field_simp [hxb.ne']
    ring
  have hf₁ : f x < 1 := by
    have H := div_pos (add_pos_of_nonneg_of_pos hx hwa) hxb
    rw [← Ef] at H
    exact sub_pos.mp H
  have hA := (hasDerivAt_id' x).add_const b
  have hB := (hasDerivAt_id' x).const_add 1
  have hF : HasDerivAt f (c/(x+b)^2) x := by
    refine ((hasDerivAt_const x (-c)).fun_div hA hxb.ne').congr_deriv ?_
    ring
  have hD : HasDerivAt (fun t => dilogI (f t)) (log (1-f x)/(x+b)) x := by
    refine ((hasDerivAt_dilogI hf₁).comp x hF).congr_deriv ?_
    by_cases hc : c = 0
    · simp [f,hc]
    · have hfc : f x ≠ 0 := div_ne_zero (neg_ne_zero.mpr hc) hxb.ne'
      rw [dilogKer,ite_eq_right hfc]
      unfold f
      field_simp [hc,hxb.ne']
  have hL := hA.log hxb.ne'
  have hM := hB.log hx1.ne'
  have H := ((((hL.pow 2).sub (hM.pow 2)).div_const 2).add
    ((hL.sub hM).const_mul (log w))).add hD
  refine H.congr_deriv ?_
  unfold i1ScaleRegularLogPole
  rw [Ef,log_div (add_pos_of_nonneg_of_pos hx hwa).ne' hxb.ne']
  have e : log (1+w*x) = log w+log (x+1/w) := by
    rw [show 1+w*x = w*(x+1/w) by field_simp [hw.ne']; ring,
      log_mul hw.ne' (add_pos_of_nonneg_of_pos hx hwa).ne']
  rw [e]
  ring

/-- The finite endpoint at zero. -/
theorem i1ScaleRegularLogPolePrim_zero (w b : ℝ) (hb : b ≠ 0) :
    i1ScaleRegularLogPolePrim w b 0 =
      log b^2/2+log w*log b+dilogI (1-1/(w*b)) := by
  have e : -(1/w-b)/b = 1-1/(w*b) := by
    rw [neg_sub,sub_div,div_self hb,div_div]
  simp only [i1ScaleRegularLogPolePrim,zero_add,add_zero,e,log_one,zero_pow (by decide : 2 ≠ 0),
    sub_zero]

/-- The subtracted primitive vanishes at infinite scale. -/
theorem tendsto_i1ScaleRegularLogPolePrim_atTop {w b : ℝ} (hb : 0 < b) :
    Tendsto (i1ScaleRegularLogPolePrim w b) atTop (𝓝 0) := by
  let f (c t : ℝ) := log (1+c*t)
  have hf (c : ℝ) :
      Tendsto (f c) (𝓝[>] 0) (𝓝 0) ∧
        Tendsto (fun t => f c t*log t) (𝓝[>] 0) (𝓝 0) := by
    have H := tendsto_i1BoundaryLogModel (F := fun t => 1+c*t) (n := 0)
      ((((hasDerivAt_id' (0 : ℝ)).const_mul c).const_add 1).differentiableAt)
      (by norm_num) (Eventually.of_forall fun t => by simp)
    simpa [f,i1BoundaryLogModel] using H
  have E {x c : ℝ} (hx : 0 < x) (hc : 0 < c) : log (x+c) = f c x⁻¹-log x⁻¹ := by
    have h₁ : 0 < 1+c*x⁻¹ := by positivity
    have h₂ : x+c = x*(1+c*x⁻¹) := by field_simp [hx.ne']
    rw [h₂,log_mul hx.ne' h₁.ne',log_inv]
    unfold f
    ring
  have hL : Tendsto (fun x : ℝ => log (x+b)-log (1+x)) atTop (𝓝 0) := by
    have H := ((hf b).1.sub (hf 1).1).comp
      (tendsto_inv_atTop_nhdsGT_zero (𝕜 := ℝ))
    simp only [sub_self] at H
    refine H.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    dsimp only [Function.comp_apply]
    rw [add_comm 1 x,E hx hb,E hx (show (0 : ℝ) < 1 from zero_lt_one)]
    ring
  have hSq : Tendsto (fun x : ℝ => log (x+b)^2-log (1+x)^2) atTop (𝓝 0) := by
    have H := ((((hf b).1.pow 2).sub ((hf 1).1.pow 2)).sub
      (((hf b).2.sub (hf 1).2).const_mul 2)).comp
      (tendsto_inv_atTop_nhdsGT_zero (𝕜 := ℝ))
    simp only [zero_pow (by decide : 2 ≠ 0),sub_self,mul_zero] at H
    refine H.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    dsimp only [Function.comp_apply]
    rw [add_comm 1 x,E hx hb,E hx (show (0 : ℝ) < 1 from zero_lt_one)]
    ring
  have harg : Tendsto (fun x : ℝ => -(1/w-b)/(x+b)) atTop (𝓝 0) := by
    have H := (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp
      (tendsto_atTop_add_const_right atTop b tendsto_id)
    simpa [Function.comp_def,div_eq_mul_inv] using H.const_mul (-(1/w-b))
  have hD := (hasDerivAt_dilogI (show (0 : ℝ) < 1 by norm_num)).continuousAt.tendsto.comp harg
  have hZ : dilogI 0 = 0 := by simp [dilogI]
  unfold i1ScaleRegularLogPolePrim
  simpa only [zero_div,mul_zero,zero_add,hZ,Function.comp_def] using
    ((hSq.div_const 2).add (hL.const_mul (log w))).add hD

/-- The subtracted scale integral has the stated finite cutoff limit. -/
theorem tendsto_i1ScaleRegularLogPole_integral {w b : ℝ}
    (hw : 0 < w) (hb : 0 < b) :
    Tendsto (fun R : ℝ => ∫ x in (0 : ℝ)..R, i1ScaleRegularLogPole w b x) atTop
      (𝓝 (-(log b^2/2+log w*log b+dilogI (1-1/(w*b))))) := by
  have H := (tendsto_i1ScaleRegularLogPolePrim_atTop (w := w) hb).sub_const
    (i1ScaleRegularLogPolePrim w b 0)
  rw [zero_sub,i1ScaleRegularLogPolePrim_zero w b hb.ne'] at H
  refine H.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
  have hnon (x : ℝ) (hx : x ∈ uIcc (0 : ℝ) R) : 0 ≤ x := by
    rw [uIcc_of_le hR] at hx
    exact hx.1
  have hc : ContinuousOn (i1ScaleRegularLogPole w b) (uIcc 0 R) := by
    intro x hx
    have hx₀ := hnon x hx
    have hxb := (add_pos_of_nonneg_of_pos hx₀ hb).ne'
    have h1x := (add_pos_of_pos_of_nonneg zero_lt_one hx₀).ne'
    have hwx := (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hw.le hx₀)).ne'
    apply ContinuousAt.continuousWithinAt
    unfold i1ScaleRegularLogPole
    fun_prop (disch := assumption)
  rw [← i1ScaleRegularLogPolePrim_zero w b hb.ne']
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => hasDerivAt_i1ScaleRegularLogPolePrim hw hb (hnon x hx))
    hc.intervalIntegrable).symm

end QED.ThreeLoopE
