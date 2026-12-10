/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI1BoundaryLogs
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Logarithmic growth at zero radial scale

The anchored primitive supplies one power of the scale. This power
suppresses products of logarithms of affine photon coefficients.
-/

public section

open Set Filter Topology Real

namespace QED.ThreeLoopE

private theorem tendsto_i1SmallScale_id : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
  tendsto_id.mono_left nhdsWithin_le_nhds

private theorem tendsto_i1SmallScale_mul_log :
    Tendsto (fun t : ℝ => t*log t) (𝓝[>] 0) (𝓝 0) := by
  simpa only [Real.rpow_one,mul_comm] using tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one

private theorem tendsto_i1SmallScale_mul_log_sq :
    Tendsto (fun t : ℝ => t*log t^2) (𝓝[>] 0) (𝓝 0) := by
  have H := (isLittleO_abs_log_rpow_rpow_nhdsGT_zero (s := -1) 2
    (by norm_num)).tendsto_div_nhds_zero
  refine H.congr' ?_
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0)] with t _
  change |log t| ^ (2 : ℝ) / t ^ (-1 : ℝ) = t*log t^2
  rw [Real.rpow_neg_one, div_inv_eq_mul, Real.rpow_two,
    sq_abs, mul_comm]

/-- A factor of the scale suppresses any product of affine leading logarithms. -/
theorem tendsto_i1SmallScale_logModel_mul (m n : ℤ) (c d : ℝ) :
    Tendsto (fun t => t*(i1BoundaryLogModel m c t*i1BoundaryLogModel n d t))
      (𝓝[>] 0) (𝓝 0) := by
  have h₀ := tendsto_i1SmallScale_id.const_mul (log c*log d)
  have h₁ := tendsto_i1SmallScale_mul_log.const_mul ((m : ℝ)*log d+(n : ℝ)*log c)
  have h₂ := tendsto_i1SmallScale_mul_log_sq.const_mul ((m : ℝ)*(n : ℝ))
  have H := (h₀.add h₁).add h₂
  simp only [mul_zero,add_zero] at H
  refine H.congr ?_
  intro t
  unfold i1BoundaryLogModel
  ring

/-- The same suppression holds for the original logarithms of smooth monomial factorizations. -/
theorem tendsto_i1SmallScale_logProduct {F G f g : ℝ → ℝ} (m n : ℤ)
    (hf : DifferentiableAt ℝ f 0) (hg : DifferentiableAt ℝ g 0)
    (hf₀ : 0 < f 0) (hg₀ : 0 < g 0)
    (hF : ∀ᶠ t in 𝓝[>] 0, F t = t^m*f t) (hG : ∀ᶠ t in 𝓝[>] 0, G t = t^n*g t) :
    Tendsto (fun t => t*(log (F t)*log (G t))) (𝓝[>] 0) (𝓝 0) := by
  have hFM := tendsto_i1BoundaryLogModel hf hf₀ hF
  have hGM := tendsto_i1BoundaryLogModel hg hg₀ hG
  have he := tendsto_i1BoundaryLogProduct hFM.1 hGM.1 hFM.2 hGM.2
  have H := (tendsto_i1SmallScale_id.mul he).add
    (tendsto_i1SmallScale_logModel_mul m n (f 0) (g 0))
  simp only [zero_mul,add_zero] at H
  exact H.congr fun t => by ring

end QED.ThreeLoopE
