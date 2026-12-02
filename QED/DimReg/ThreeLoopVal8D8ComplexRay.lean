/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.TwoLoopBridgeSchwingerProj
import QED.DimReg.BetaPrimeNested
import QED.DimReg.CubeMellin
import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# The Schwinger ray with a complex rate

For positive real part of the rate, the ray is holomorphic in that rate.
The real positive scaling formula fixes its value on the half-plane.
-/

public section

open MeasureTheory Set Filter Metric Topology Complex

namespace QED.DimReg

/-- Absolute integrability depends only on the real part of the rate. -/
theorem d8_integrableOn_complex_ray {a Z : ℂ} (ha : 0 < a.re) (hZ : 0 < Z.re) :
    IntegrableOn (fun r : ℝ => (r : ℂ) ^ (a - 1) * exp (-Z * (r : ℂ))) (Ioi 0) := by
  have H := SchwingerProj.integrableOn_ray ha hZ
  refine H.norm.mono' (by fun_prop) (ae_restrict_of_forall_mem measurableSet_Ioi fun r _ => ?_)
  rw [norm_mul, norm_mul, norm_exp, norm_exp]
  simp [mul_re]

private noncomputable def d8RayFun (a Z : ℂ) : ℂ :=
  ∫ r in Ioi (0 : ℝ), (r : ℂ) ^ (a - 1) * exp (-Z * (r : ℂ))

private theorem d8RayFun_analytic {a Z : ℂ} (ha : 0 < a.re) (hZ : 0 < Z.re) :
    AnalyticAt ℂ (d8RayFun a) Z := by
  let S : Set ℂ := {z | 0 < z.re}
  have hS : IsOpen S := isOpen_lt continuous_const continuous_re
  apply DifferentiableOn.analyticAt (s := S) ?_ (hS.mem_nhds hZ)
  intro w hw
  change 0 < w.re at hw
  let R := w.re / 2
  have hR : 0 < R := half_pos hw
  have hre : ∀ z ∈ ball w R, R ≤ z.re := by
    intro z hz
    rw [mem_ball, dist_eq_norm] at hz
    have H := (abs_re_le_norm (z - w)).trans_lt hz
    rw [sub_re, abs_sub_lt_iff] at H
    dsimp [R] at H ⊢
    linarith [H.2]
  have hB := (SchwingerProj.integrableOn_ray ha hR).norm
  apply DifferentiableAt.differentiableWithinAt
  unfold d8RayFun
  refine differentiableAt_integral_of_holomorphic (R := R) hR hB
    (fun z hz => (d8_integrableOn_complex_ray ha (hR.trans_le (hre z hz))).aestronglyMeasurable)
    ?_ ?_
  · refine ae_restrict_of_forall_mem measurableSet_Ioi fun r hr z hz => ?_
    rw [norm_mul, norm_mul, norm_exp, norm_exp]
    simp only [neg_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
    have h := mul_le_mul_of_nonneg_right (hre z hz) hr.le
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (norm_nonneg _)
  · exact ae_restrict_of_forall_mem measurableSet_Ioi fun r _ => by
      exact (show Differentiable ℂ (fun z => (r : ℂ) ^ (a - 1) * exp (-z * (r : ℂ))) by
        fun_prop).differentiableOn

/-- The Gamma ray with a rate in the open right half-plane. -/
theorem d8_integral_complex_ray {a Z : ℂ} (ha : 0 < a.re) (hZ : 0 < Z.re) :
    (∫ r in Ioi (0 : ℝ), (r : ℂ) ^ (a - 1) * exp (-Z * (r : ℂ))) = Z ^ (-a) * Gamma a := by
  let S : Set ℂ := {z | 0 < z.re}
  have hS : IsOpen S := isOpen_lt continuous_const continuous_re
  have hf : AnalyticOnNhd ℂ (d8RayFun a) S := fun _ hz => d8RayFun_analytic ha hz
  have hg : AnalyticOnNhd ℂ (fun z => z ^ (-a) * Gamma a) S := by
    intro w hw
    apply DifferentiableOn.analyticAt (s := S) ?_ (hS.mem_nhds hw)
    intro z hz
    exact (((differentiableAt_id (𝕜 := ℂ) (x := z)).cpow_const
      (Complex.mem_slitPlane_iff.mpr (Or.inl hz))).mul_const _).differentiableWithinAt
  have ht : Tendsto (fun r : ℝ => (r : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝[≠] (1 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa only [ofReal_one] using
        (continuous_ofReal.continuousAt (x := (1 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r hr
      have h : (1 : ℝ) < r := hr
      simp only [mem_compl_iff, mem_singleton_iff, ← ofReal_one, ofReal_inj]
      exact h.ne'
  have he : ∃ᶠ z in 𝓝[≠] (1 : ℂ), d8RayFun a z = z ^ (-a) * Gamma a := by
    apply ht.frequently
    apply Eventually.frequently
    filter_upwards [self_mem_nhdsWithin] with r hr
    change 1 < r at hr
    unfold d8RayFun
    simpa only [ofReal_mul, neg_mul] using SchwingerProj.integral_ray ha (zero_lt_one.trans hr)
  exact hf.eqOn_of_preconnected_of_frequently_eq hg (convex_halfSpace_re_gt _).isPreconnected
    (show (1 : ℂ) ∈ S by norm_num [S]) he hZ

end QED.DimReg
