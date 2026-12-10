/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.HPLValues5
public import QED.ThreeLoopE.SetEMastersLaurent
import QED.Polylog.ExtraIntegrals
import QED.Polylog.LiCalculus

/-!
# A one-variable moment with the target weight-five value

Two leading zero letters in an iterated integral give a squared logarithm
in its definite integral. The resulting moments reduce to the ordinary
weight-five harmonic polylogarithms evaluated in
`QED/Polylog/HPLValues5.lean`.
-/

public section

open Real Set Filter Topology MeasureTheory
open QED.Polylog QED.Polylog.HPL QED.Polylog.HPL.Letter

namespace QED.ThreeLoopE

private theorem i1WeightFive_negLog_le {x : ℝ} (hx : x ∈ Ico (1/2 : ℝ) 1) :
    |log x| ≤ 2*(1-x) := by
  have hp : 0 < x := (by norm_num : (0 : ℝ) < 1/2).trans_le hx.1
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at h
  have he : x⁻¹-1 = (1-x)/x := by field_simp
  rw [abs_of_nonpos (log_nonpos hp.le hx.2.le)]
  calc
    -log x ≤ (1-x)/x := he ▸ h
    _ ≤ 2*(1-x) := by
      apply (div_le_iff₀ hp).mpr
      nlinarith [mul_nonneg (sub_nonneg.mpr hx.2.le) (sub_nonneg.mpr hx.1)]

private theorem tendsto_i1WeightFive_log_hpl_one (w : List Letter) :
    Tendsto (fun x => log x * hpl w x) (𝓝[<] 1) (𝓝 0) := by
  obtain ⟨C,hC,h⟩ := abs_hpl_le_one_sub_rpow w (ε := 1/2) (by norm_num)
  have H := (tendsto_rpow_nhdsGT_zero (r := 1/2) (by norm_num)).comp
    tendsto_one_sub_nhdsLT_one
  have HT : Tendsto (fun x : ℝ => (2*C)*(1-x)^(1/2 : ℝ)) (𝓝[<] 1) (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using H.const_mul (2*C)
  refine squeeze_zero_norm' ?_ HT
  filter_upwards [Ico_mem_nhdsLT (show (1/2 : ℝ) < 1 by norm_num)] with x hx
  have hp : 0 < 1-x := sub_pos.mpr hx.2
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  calc
    |log x| * |hpl w x| ≤ (2*(1-x))*(C*(1-x)^(-(1/2) : ℝ)) :=
      mul_le_mul (i1WeightFive_negLog_le hx) (h x hx) (abs_nonneg _)
        (mul_nonneg (by norm_num) hp.le)
    _ = (2*C)*(1-x)^(1/2 : ℝ) := by
      rw [show (1/2 : ℝ) = 1 + -(1/2) by norm_num, Real.rpow_add hp, Real.rpow_one]
      ring_nf

private noncomputable def i1WeightFivePrim (a : Letter) (x : ℝ) : ℝ :=
  log x^2/2 * hpl [a,zero,one] x -
    log x * hpl [zero,a,zero,one] x + hpl [zero,zero,a,zero,one] x

private theorem hasDerivAt_i1WeightFivePrim (a : Letter) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (i1WeightFivePrim a) (log x^2/2 * a.kernel x * Li₂ x) x := by
  have h := Real.hasDerivAt_log hx.1.ne'
  have hB := hasDerivAt_hpl_cons a [zero,one] hx
  have hC := hasDerivAt_hpl_cons zero [a,zero,one] hx
  have hD := hasDerivAt_hpl_cons zero [zero,a,zero,one] hx
  exact (((h.pow 2).div_const 2).mul hB |>.sub (h.mul hC) |>.add hD).congr_deriv (by
    simp only [kernel_zero, hpl_zero_one hx, Li_two, Pi.pow_apply]
    ring)

private theorem tendsto_i1WeightFivePrim_zero (a : Letter) :
    Tendsto (i1WeightFivePrim a) (𝓝[>] 0) (𝓝 0) := by
  have hB := tendsto_hpl_mul_hpl_zero (u := [zero,zero]) (v := [a,zero,one]) (by simp [AllZero])
  have hC := tendsto_hpl_mul_hpl_zero (u := [zero]) (v := [zero,a,zero,one]) (by simp [AllZero])
  have hD := tendsto_hpl_zero (w := [zero,zero,a,zero,one]) (by simp [AllZero])
  have H := (hB.sub hC).add hD
  simp only [hpl_zero_zero, hpl_zero, sub_zero, add_zero] at H
  exact H

private theorem tendsto_i1WeightFivePrim_one (a : Letter) :
    Tendsto (i1WeightFivePrim a) (𝓝[<] 1) (𝓝 (hpl [zero,zero,a,zero,one] 1)) := by
  have hl : Tendsto (fun x : ℝ => log x) (𝓝[<] 1) (𝓝 0) := by
    simpa only [log_one] using ((continuousAt_log one_ne_zero).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Iio 1)))
  have hB := (hl.div_const 2).mul (tendsto_i1WeightFive_log_hpl_one [a,zero,one])
  have hC := tendsto_i1WeightFive_log_hpl_one [zero,a,zero,one]
  have hD := tendsto_hpl_one (show Letter.zero ≠ Letter.one by decide) [zero,a,zero,one]
  have H := (hB.sub hC).add hD
  simp only [mul_zero, sub_zero, zero_add] at H
  apply H.congr
  intro x
  unfold i1WeightFivePrim
  ring

private theorem i1WeightFive_Li₂_nonneg {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : 0 ≤ Li₂ x := by
  rw [← Li₂_zero]
  exact monotoneOn_Li₂ ⟨by norm_num, by norm_num⟩ ⟨by linarith [hx.1], hx.2.le⟩ hx.1.le

/-- Two logarithmic moments of the dilogarithm are ordinary weight-five HPLs. -/
theorem i1WeightFiveMoment (a : Letter) :
    IntervalIntegrable (fun x => log x^2/2 * a.kernel x * Li₂ x) volume 0 1 ∧
      (∫ x in (0 : ℝ)..1, log x^2/2 * a.kernel x * Li₂ x) = hpl [zero,zero,a,zero,one] 1 := by
  have H := intervalIntegrable_and_integral_eq_of_nonneg' zero_lt_one
    (fun x hx => hasDerivAt_i1WeightFivePrim a hx) ?_
    (tendsto_i1WeightFivePrim_zero a) (tendsto_i1WeightFivePrim_one a)
  · simpa only [sub_zero] using H
  · intro x hx
    refine mul_nonneg (mul_nonneg (by positivity) ?_) (i1WeightFive_Li₂_nonneg hx)
    have hx0 := hx.1
    have hx1 := sub_pos.mpr hx.2
    cases a <;> simp only [kernel_zero, kernel_one, kernel_negOne] <;> positivity

/-- The weighted moment has the real part of the target constant with the period sign. -/
theorem i1WeightFiveMoment_eq_setELaurentI1 :
    -((∫ x in (0 : ℝ)..1, log x^2 * Li₂ x *
      ((2*(1-x))⁻¹+(4*x)⁻¹)) : ℝ) = (setELaurentI1 0).re := by
  obtain ⟨h0,v0⟩ := i1WeightFiveMoment zero
  obtain ⟨h1,v1⟩ := i1WeightFiveMoment one
  have he (x : ℝ) : log x^2 * Li₂ x * ((2*(1-x))⁻¹+(4*x)⁻¹) =
      log x^2/2 * one.kernel x * Li₂ x +
        (1/2) * (log x^2/2 * zero.kernel x * Li₂ x) := by
    simp only [kernel_zero, kernel_one]
    rw [mul_inv, mul_inv]
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_add h1 (h0.const_mul (1/2)),
    intervalIntegral.integral_const_mul, v0, v1, hpl_zero_zero_zero_zero_one_at_one,
    hpl_zero_zero_one_zero_one_at_one]
  simp [setELaurentI1, Complex.mul_re, ← Complex.ofReal_pow]
  ring

end QED.ThreeLoopE
