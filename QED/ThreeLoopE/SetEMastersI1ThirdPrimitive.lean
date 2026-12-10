/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI1SecondPrimitive
public import QED.TwoLoop.UnitXCloseDilog
import QED.ThreeLoopD.SetDMastersI3FValE3
import QED.ThreeLoopD.SetDMastersI3FValPhoton
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Primitives for the last photon

For a pole outside the positive ray, use the reciprocal dilogarithm argument.
For a removable pole on the ray, subtract the constant and linear terms of
the logarithm before integrating. The centered primitives are smooth at the
pole.
-/

public section

open Real Filter Topology
open QED.TwoLoop.UnitXClose (dilogI dilogKer hasDerivAt_dilogI)

namespace QED.ThreeLoopE

/-- A primitive of log(p x + q) / x on a positive ray. -/
@[expose] noncomputable def i1ThirdReciprocalPrim (p q x : ℝ) : ℝ :=
  log p * log x + log x ^ 2 / 2 + dilogI (-(q / (p * x)))

/-- A primitive of log(p x + q) / x², including the coincident affine root. -/
@[expose] noncomputable def i1ThirdDoublePrim (p q x : ℝ) : ℝ :=
  if q = 0 then -(log (p * x) + 1) / x
  else -log (p * x + q) / x + p / q * (log x - log (p * x + q))

/-- The smooth primitive of the centered first-order logarithmic quotient. -/
@[expose] noncomputable def i1ThirdCenteredOne (k x : ℝ) : ℝ :=
  -dilogI (-(k * x))

/-- The smooth primitive of the centered second-order logarithmic quotient. -/
@[expose] noncomputable def i1ThirdCenteredTwo (k x : ℝ) : ℝ :=
  k * (1 - i1LogSlope (k * x) - log (1 + k * x))

private theorem i1Third_log_arg {p x : ℝ} (hp : p ≠ 0) (hx : x ≠ 0) (q : ℝ) :
    1 - -(q / (p * x)) = (p * x + q) / (p * x) := by
  field_simp
  ring

/-- Differentiate the reciprocal primitive throughout the positive domain of its logarithm. -/
theorem hasDerivAt_i1ThirdReciprocalPrim {p q x : ℝ} (hp : 0 < p) (hx : 0 < x)
    (hL : 0 < p * x + q) :
    HasDerivAt (i1ThirdReciprocalPrim p q) (log (p * x + q) / x) x := by
  have hx' := hx.ne'
  have hp' := hp.ne'
  have harg := i1Third_log_arg hp' hx' q
  have hdom : -(q / (p * x)) < 1 := by
    have H := div_pos hL (mul_pos hp hx)
    linarith
  have hX := hasDerivAt_id' x
  have hg : HasDerivAt (fun x => -(q / (p * x))) (q / (p * x ^ 2)) x := by
    refine (((hasDerivAt_const x q).div (hX.const_mul p) (mul_ne_zero hp' hx')).neg).congr_deriv ?_
    simp only [mul_one, zero_mul, zero_sub, neg_div, neg_neg]
    field_simp
  have h1 := (hasDerivAt_log hx').const_mul (log p)
  have h2 := ((hasDerivAt_log hx').pow 2).div_const 2
  have h3 := QED.ThreeLoopD.i3E_hasDerivAt_dilogI_comp hg hdom
  refine ((h1.add h2).add h3).congr_deriv ?_
  by_cases hq : q = 0
  · rw [hq]
    simp only [zero_div, mul_zero, add_zero, log_mul hp' hx']
    ring
  · have hn : -(q / (p * x)) ≠ 0 := neg_ne_zero.mpr (div_ne_zero hq (mul_ne_zero hp' hx'))
    simp only [dilogKer, ite_eq_right hn]
    rw [harg, log_div hL.ne' (mul_ne_zero hp' hx'), log_mul hp' hx']
    field_simp
    ring

/-- Differentiate the second-order pole primitive, with the coincident-root case included. -/
theorem hasDerivAt_i1ThirdDoublePrim {p q x : ℝ} (hx : x ≠ 0) (hL : p * x + q ≠ 0) :
    HasDerivAt (i1ThirdDoublePrim p q) (log (p * x + q) / x ^ 2) x := by
  have hX := hasDerivAt_id' x
  unfold i1ThirdDoublePrim
  by_cases hq : q = 0
  · subst q
    have hpx : p * x ≠ 0 := by simpa only [add_zero] using hL
    have hp : p ≠ 0 := (mul_ne_zero_iff.mp hpx).1
    have hl := ((hX.const_mul p).log hpx).add_const 1
    simp only [add_zero]
    refine (hl.neg.div hX hx).congr_deriv ?_
    simp only [Pi.neg_apply, mul_one]
    field_simp
    ring
  · simp only [hq, ↓reduceIte]
    have hl := ((hX.const_mul p).add_const q).log hL
    have hr := ((hasDerivAt_log hx).sub hl).const_mul (p / q)
    refine ((hl.neg.div hX hx).add hr).congr_deriv ?_
    simp only [Pi.neg_apply, mul_one]
    have hL' : x * p + q ≠ 0 := by simpa only [mul_comm] using hL
    field_simp [hL']
    ring

/-- The centered quotient for a simple pole, taking its limit at the pole. -/
@[expose] noncomputable def i1ThirdCenteredDensityOne (k x : ℝ) : ℝ :=
  if x = 0 then k else log (1 + k * x) / x

/-- The centered quotient for a double pole, taking its limit at the pole. -/
@[expose] noncomputable def i1ThirdCenteredDensityTwo (k x : ℝ) : ℝ :=
  if x = 0 then -k ^ 2 / 2 else (log (1 + k * x) - k * x) / x ^ 2

/-- Differentiate the centered primitive through the simple pole. -/
theorem hasDerivAt_i1ThirdCenteredOne {k x : ℝ} (h : 0 < 1 + k * x) :
    HasDerivAt (i1ThirdCenteredOne k) (i1ThirdCenteredDensityOne k x) x := by
  have hdom : -(k * x) < 1 := by linarith
  have hX := ((hasDerivAt_id' x).const_mul k).neg
  have hD := QED.ThreeLoopD.i3E_hasDerivAt_dilogI_comp hX hdom
  refine hD.neg.congr_deriv ?_
  rcases eq_or_ne x 0 with rfl | hx
  · simp [i1ThirdCenteredDensityOne, dilogKer]
  · by_cases hk : k = 0
    · simp [hk, i1ThirdCenteredDensityOne, hx]
    · have hnx : -(k*x) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero hk hx)
      simp only [Pi.neg_apply, i1ThirdCenteredDensityOne, ite_eq_right hx, dilogKer,
        ite_eq_right hnx, mul_one, sub_neg_eq_add]
      field_simp

private theorem hasDerivAt_i1LogSlope_zero : HasDerivAt i1LogSlope (-(1 / 2) : ℝ) 0 := by
  have hp := hasFPowerSeriesAt_log_one_add
  have hs := hp.has_fpower_series_dslope_fslope
  have h := hs.hasDerivAt
  refine h.congr_deriv ?_
  change (FormalMultilinearSeries.ofScalars ℝ (fun n ↦ -(-1 : ℝ) ^ n / n)).fslope.coeff 1 = _
  norm_num [FormalMultilinearSeries.coeff_fslope, FormalMultilinearSeries.coeff_ofScalars]

private theorem i1ThirdCenteredTwo_eq {k x : ℝ} (hx : x ≠ 0) :
    i1ThirdCenteredTwo k x =
      -(log (1 + k * x) - k*x) / x - k * log (1 + k * x) := by
  by_cases hk : k = 0
  · simp [i1ThirdCenteredTwo, hk]
  · rw [i1ThirdCenteredTwo, i1LogSlope, dslope_of_ne _ (mul_ne_zero hk hx)]
    simp only [slope_def_field, sub_zero, add_zero, log_one]
    field_simp
    ring

/-- Differentiate the centered primitive through the double pole. -/
theorem hasDerivAt_i1ThirdCenteredTwo {k x : ℝ} (h : 0 < 1 + k * x) :
    HasDerivAt (i1ThirdCenteredTwo k) (i1ThirdCenteredDensityTwo k x) x := by
  have hX := hasDerivAt_id' x
  have hK := hX.const_mul k
  have hlog := (hK.const_add 1).log h.ne'
  rcases eq_or_ne x 0 with rfl | hx
  · have hz : (fun t : ℝ => k * t) 0 = 0 := mul_zero k
    have hS := hasDerivAt_i1LogSlope_zero
    rw [← hz] at hS
    have H := (((hS.comp 0 hK).const_sub 1).sub hlog).const_mul k
    refine H.congr_deriv ?_
    simp only [i1ThirdCenteredDensityTwo, eq_self, ↓reduceIte,
      mul_one, mul_zero, add_zero, div_one]
    ring
  · have H := (((hlog.sub hK).neg.div hX hx).sub (hlog.const_mul k))
    refine (H.congr_deriv ?_).congr_of_eventuallyEq ?_
    · simp only [i1ThirdCenteredDensityTwo, ite_eq_right hx, Pi.neg_apply, Pi.sub_apply, mul_one]
      field_simp [h.ne']
      ring
    · filter_upwards [continuousAt_id.eventually_ne hx] with y hy
      exact i1ThirdCenteredTwo_eq hy

/-- The two logarithmic terms shared by the simple poles at infinity. -/
@[expose] noncomputable def i1ThirdLogBaseline (p x : ℝ) : ℝ :=
  log p * log x + log x ^ 2 / 2

/-- After subtracting its logarithmic terms the reciprocal primitive tends to zero. -/
theorem tendsto_i1ThirdReciprocalPrim {p : ℝ} (hp : 0 < p) (q : ℝ) :
    Tendsto (fun x => i1ThirdReciprocalPrim p q x - i1ThirdLogBaseline p x) atTop (𝓝 0) := by
  have ht : Tendsto (fun x : ℝ => p * x) atTop atTop := tendsto_id.const_mul_atTop hp
  have hz : Tendsto (fun x => -(q / (p*x))) atTop (𝓝 0) := by
    simpa only [neg_zero] using ((tendsto_const_nhds (x := q)).div_atTop ht).neg
  have h := QED.ThreeLoopD.i3E_tendsto_dilogI hz
  refine h.congr fun x => ?_
  unfold i1ThirdReciprocalPrim i1ThirdLogBaseline
  ring

/-- The centered simple primitive has a finite remainder at infinity. -/
theorem tendsto_i1ThirdCenteredOne {p : ℝ} (hp : 0 < p) :
    Tendsto (fun x => i1ThirdCenteredOne p x - i1ThirdLogBaseline p x)
      atTop (𝓝 (π ^ 2 / 6 + log p ^ 2 / 2)) := by
  have ht : Tendsto (fun x : ℝ => p * x) atTop atTop := tendsto_id.const_mul_atTop hp
  have hz : Tendsto (fun x => -(1 / (p*x))) atTop (𝓝 0) := by
    simpa only [neg_zero] using ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop ht).neg
  have hi := QED.ThreeLoopD.i3E_tendsto_dilogI hz
  have hh := hi.add_const (π ^ 2 / 6 + log p ^ 2 / 2)
  rw [zero_add] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have h := QED.ThreeLoopD.i3E_dilogI_inv (mul_pos hp hx)
  rw [log_mul hp.ne' hx.ne'] at h
  unfold i1ThirdCenteredOne i1ThirdLogBaseline
  linear_combination h

/-- The double pole contributes only a constant at infinity. -/
theorem tendsto_i1ThirdDoublePrim {p : ℝ} (hp : 0 < p) (q : ℝ) :
    Tendsto (i1ThirdDoublePrim p q) atTop (𝓝 (-(p / q * log p))) := by
  by_cases hq : q = 0
  · subst q
    have hg := QED.ThreeLoopD.i3V_tendsto_log_div (β := 0) (δ := 0) hp one_pos
    have ht := (tendsto_inv_atTop_zero : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0))
    have hh := (hg.add ht).neg
    simp only [add_zero, neg_zero, div_zero, zero_mul] at hh ⊢
    refine hh.congr fun x => ?_
    unfold i1ThirdDoublePrim
    simp only [one_mul, ↓reduceIte, eq_self]
    ring
  · have hg := QED.ThreeLoopD.i3V_tendsto_log_div (β := q) (δ := 0) hp one_pos
    have hR := QED.ThreeLoopD.i3V_tendsto_ratio (α := p) (β := q) (δ := 0) one_pos
    simp only [div_one] at hR
    have hl := (continuousAt_log hp.ne').tendsto.comp hR
    have hh := hg.neg.sub (hl.const_mul (p / q))
    simp only [neg_zero, zero_sub] at hh
    refine hh.congr' ?_
    filter_upwards [eventually_gt_atTop (max 0 (-q/p))] with x hx
    have hx0 : 0 < x := (le_max_left _ _).trans_lt hx
    have hL : 0 < p*x+q := by
      have := (div_lt_iff₀ hp).mp ((le_max_right _ _).trans_lt hx)
      linarith
    simp only [i1ThirdDoublePrim, hq, ↓reduceIte, one_mul, add_zero, Function.comp_apply,
      log_div hL.ne' hx0.ne']
    ring

/-- After its logarithmic term is added back, the centered double primitive has a finite limit. -/
theorem tendsto_i1ThirdCenteredTwo {p : ℝ} (hp : 0 < p) :
    Tendsto (fun x => i1ThirdCenteredTwo p x + p * log x)
      atTop (𝓝 (p * (1 - log p))) := by
  have hg := QED.ThreeLoopD.i3V_tendsto_log_div (β := 1) (δ := 0) hp hp
  have hR := QED.ThreeLoopD.i3V_tendsto_ratio (α := p) (β := 1) (δ := 0) one_pos
  simp only [div_one] at hR
  have hl := (continuousAt_log hp.ne').tendsto.comp hR
  have hh := ((hg.const_sub 1).sub hl).const_mul p
  simp only [sub_zero] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have ht := mul_pos hp hx
  unfold i1ThirdCenteredTwo i1LogSlope
  rw [dslope_of_ne _ ht.ne']
  simp only [one_mul, add_zero, Function.comp_apply, slope_def_field, sub_zero, log_one,
    log_div (add_pos ht one_pos).ne' hx.ne']
  rw [add_comm (p * x) 1]
  ring

end QED.ThreeLoopE
