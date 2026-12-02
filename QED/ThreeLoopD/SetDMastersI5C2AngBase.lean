/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI5C2AngPower
import QED.Polylog.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Base values of the diagonal angular moments

The carrier with one resolvent tends to the carrier without a resolvent
at zero. The evaluations of the three angular weight moments then give
the initial values for the diagonal angular differential equations.
-/

public section

open Set Real MeasureTheory Filter Topology
open QED.Polylog

namespace QED.ThreeLoopD

/-- The angular weight moment of degree two at zero. -/
@[expose] noncomputable def i5C2AngularW20 : ℝ := 4 * log 2 ^ 2 + π ^ 2 / 3 - 2 - 4 * log 2

theorem i5C2_tendsto_sq_zero : Tendsto (fun k : ℝ => k ^ 2) (𝓝[>] 0) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
  · have hc : ContinuousAt (fun k : ℝ => k ^ 2) 0 := by fun_prop
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0)] using hc.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  · filter_upwards [self_mem_nhdsWithin] with x hx using sq_pos_of_pos hx

theorem i5C2_tendsto_log_one_add_div :
    Tendsto (fun q : ℝ => log (1 + q) / q) (𝓝[>] 0) (𝓝 1) := by
  have hd : HasDerivAt (fun q : ℝ => log (1 + q)) 1 0 := by
    have h := ((hasDerivAt_id' (0 : ℝ)).const_add 1).log (by simp)
    simpa using h
  have h := hd.tendsto_slope_zero_right
  apply h.congr'
  filter_upwards [] with x
  simp only [zero_add, add_zero, log_one, sub_zero, smul_eq_mul, div_eq_mul_inv, mul_comm]

theorem i5C2_tendsto_Li₂_neg_div :
    Tendsto (fun q : ℝ => Li₂ (-q) / q) (𝓝[>] 0) (𝓝 (-1)) := by
  have hd : HasDerivAt (fun q : ℝ => Li₂ (-q)) (-1) 0 := by
    have h := hasDerivAt_Li₂_zero.comp_of_eq 0 (hasDerivAt_neg (0 : ℝ)) (by simp)
    simpa only [mul_neg, mul_one, Function.comp_def] using h
  have h := hd.tendsto_slope_zero_right
  apply h.congr'
  filter_upwards [] with x
  simp only [zero_add, neg_zero, Li₂_zero, sub_zero, smul_eq_mul, div_eq_mul_inv, mul_comm]

theorem i5C2_tendsto_AngularW_zero :
    Tendsto i5C2AngularW (𝓝[>] 0) (𝓝 (1 - 2 * log 2)) := by
  have h : Tendsto (fun k : ℝ => 1 + k ^ 2) (𝓝[>] 0) (𝓝 1) := by
    have hc : ContinuousAt (fun k : ℝ => 1 + k ^ 2) 0 := by fun_prop
    simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have ht := (h.mul (i5C2_tendsto_log_one_add_div.comp i5C2_tendsto_sq_zero))
    |>.const_add (-2 * log 2)
  have hval : -2 * log 2 + 1 * 1 = 1 - 2 * log 2 := by ring
  rw [hval] at ht
  apply ht.congr'
  filter_upwards [] with x
  unfold i5C2AngularW
  simp only [Function.comp_def]
  ring

theorem i5C2_tendsto_AngularW2_zero :
    Tendsto i5C2AngularW2 (𝓝[>] 0) (𝓝 i5C2AngularW20) := by
  let c := 4 * log 2 ^ 2 + π ^ 2 / 3
  have h1 : Tendsto (fun q : ℝ => log (1 + q)) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun q : ℝ => log (1 + q)) 0 :=
      (continuousAt_const.add continuousAt_id).log (by simp)
    simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have h2 : Tendsto (fun q : ℝ => 1 + q) (𝓝[>] 0) (𝓝 1) := by
    have hc : ContinuousAt (fun q : ℝ => 1 + q) 0 := by fun_prop
    simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hA := (i5C2_tendsto_Li₂_neg_div.add (h1.mul i5C2_tendsto_log_one_add_div)).sub
    (i5C2_tendsto_log_one_add_div.const_mul (2 * log 2))
  have h := ((h2.mul hA).const_mul 2).const_add c
  have hval : c + 2 * (1 * ((-1 : ℝ) + 0 * 1 - 2 * log 2 * 1)) = i5C2AngularW20 := by
    unfold c i5C2AngularW20
    ring
  rw [hval] at h
  apply (h.comp i5C2_tendsto_sq_zero).congr'
  filter_upwards [] with x
  unfold i5C2AngularW2 c
  simp only [Function.comp_def]
  ring

private theorem i5C2_Dk_zero (z : ℝ) : i5Dk 0 z = 1 := by simp [i5Dk]

private theorem i5C2_angularPower_base_eq (n m : ℕ) :
    i5C2AngularPower 0 n m =
      ∫ z in Ioo (-1 : ℝ) 1, ((√(1 - z ^ 2) * log (1 - z ^ 2) ^ n : ℝ) : ℂ) := by
  simp only [i5C2AngularPower, i5C2AngDensity, i5C2AngLog, i5C2_Dk_zero, Complex.log_one,
    zero_add, one_pow, div_one, Complex.ofReal_mul, Complex.ofReal_pow]

private theorem i5C2_tendsto_carrier_zero {f : ℝ → ℂ} (hf : Continuous f) :
    Tendsto (fun k => ∫ z in Ioo (-1 : ℝ) 1, f z / i5Dk k z) (𝓝[>] 0)
      (𝓝 (∫ z in Ioo (-1 : ℝ) 1, f z)) := by
  let μ := volume.restrict (Ioo (-1 : ℝ) 1)
  have hs : ∀ᶠ k in 𝓝[>] (0 : ℝ), k ∈ Ioc (0 : ℝ) (1 / 2) := Ioc_mem_nhdsGT (by norm_num)
  have hsq (k : ℝ) (hk : k ∈ Ioc (0 : ℝ) (1 / 2)) : k ^ 2 < 1 := by
    nlinarith [hk.1, hk.2]
  have hF : ∀ᶠ k in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (fun z => f z / i5Dk k z) μ := by
    filter_upwards [hs] with k hk using (hf.div (by unfold i5Dk; fun_prop)
      (i5Dk_ne_zero (hsq k hk))).aestronglyMeasurable
  have hb : ∀ᶠ k in 𝓝[>] (0 : ℝ), ∀ᵐ z ∂μ, ‖f z / i5Dk k z‖ ≤ 2 * ‖f z‖ := by
    filter_upwards [hs] with k hk
    exact ae_of_all _ fun z => by
      have h := Complex.re_le_norm (i5Dk k z)
      rw [re_i5Dk] at h
      have hD : 1 / 2 ≤ ‖i5Dk k z‖ := by nlinarith [hk.1, hk.2]
      rw [norm_div, div_le_iff₀ (lt_of_lt_of_le (by norm_num) hD)]
      have hm := mul_le_mul_of_nonneg_left hD (norm_nonneg (f z))
      nlinarith
  have hl : ∀ᵐ z ∂μ, Tendsto (fun k => f z / i5Dk k z) (𝓝[>] 0) (𝓝 (f z)) := by
    exact ae_of_all _ fun z => by
      have hc : ContinuousAt (fun k => f z / i5Dk k z) 0 :=
        continuousAt_const.div (by unfold i5Dk; fun_prop) (by simp [i5C2_Dk_zero])
      simpa only [i5C2_Dk_zero, div_one] using hc.tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
  have hi : IntegrableOn (fun z => 2 * ‖f z‖) (Ioo (-1 : ℝ) 1) :=
    ((hf.integrableOn_Icc.mono_set Ioo_subset_Icc_self).norm.const_mul 2)
  exact MeasureTheory.tendsto_integral_filter_of_dominated_convergence _ hF hb hi hl

private theorem i5C2_weight_carrier_val {f : ℝ → ℂ} (hf : Continuous f)
    {g : ℝ → ℂ} {b : ℂ} (hg : Tendsto g (𝓝[>] 0) (𝓝 b))
    (he : ∀ k ∈ Ioo (0 : ℝ) 1, (∫ z in Ioo (-1 : ℝ) 1, f z / i5Dk k z) = g k) :
    (∫ z in Ioo (-1 : ℝ) 1, f z) = b := by
  apply tendsto_nhds_unique (i5C2_tendsto_carrier_zero hf)
  apply hg.congr'
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with k hk using (he k hk).symm

theorem i5C2_angularPower_zero_zero (m : ℕ) :
    i5C2AngularPower 0 0 m = (Real.pi : ℂ) / 2 := by
  rw [i5C2_angularPower_base_eq]
  simp only [pow_zero, mul_one]
  exact i5C2_weight_carrier_val (by fun_prop) tendsto_const_nhds
    (fun k hk => i5_integral_angD hk)

theorem i5C2_angularPower_one_zero (m : ℕ) :
    i5C2AngularPower 0 1 m = ((Real.pi / 2 * (1 - 2 * Real.log 2) : ℝ) : ℂ) := by
  rw [i5C2_angularPower_base_eq]
  simp only [pow_one]
  exact i5C2_weight_carrier_val (Complex.continuous_ofReal.comp continuous_i5SqLog)
    (Filter.tendsto_ofReal_iff.2 (i5C2_tendsto_AngularW_zero.const_mul (π / 2)))
    (fun k hk => i5_integral_angLogW hk)

private theorem i5C2_sqLog_cont_for_base :
    Continuous fun z : ℝ => √(1 - z ^ 2) * log (1 - z ^ 2) ^ 2 := by
  have he (u : ℝ) : √u * log u ^ 2 = 16 * (√(√u) * log (√(√u))) ^ 2 := by
    rcases le_or_gt 0 u with hu | hu
    · rw [Real.log_sqrt (Real.sqrt_nonneg u), Real.log_sqrt hu, mul_pow,
        Real.sq_sqrt (Real.sqrt_nonneg u)]
      ring
    · rw [Real.sqrt_eq_zero_of_nonpos hu.le, Real.sqrt_zero]
      ring
  simp_rw [he]
  exact ((Real.continuous_mul_log.comp (by fun_prop :
    Continuous fun z : ℝ => √(√(1 - z ^ 2)))).pow 2).const_mul 16

theorem i5C2_angularPower_two_zero (m : ℕ) :
    i5C2AngularPower 0 2 m = ((Real.pi / 2 * i5C2AngularW20 : ℝ) : ℂ) := by
  rw [i5C2_angularPower_base_eq]
  exact i5C2_weight_carrier_val (Complex.continuous_ofReal.comp i5C2_sqLog_cont_for_base)
    (Filter.tendsto_ofReal_iff.2 (i5C2_tendsto_AngularW2_zero.const_mul (π / 2)))
    (fun k hk => integral_i5C2_angular_weight_sq hk)

end QED.ThreeLoopD
