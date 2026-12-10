/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4P1OuterFiniteDilog
import QED.ThreeLoopE.SetEMastersI4P1OuterHPLExpansion
import QED.Polylog.ExtraIntegrals
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Set (e), master I₄: trilogarithms in endpoint expansions

From the left, the trilogarithm has a finite limiting derivative at one.
For a negative unbounded argument, inversion leaves a cubic
polynomial in the logarithm and a regular reciprocal argument.
-/

public section

open Set Real Filter Topology Polynomial QED.Polylog QED.TwoLoop.UnitXClose

namespace QED.ThreeLoopE

private theorem i4_trilog_slope_at_one :
    Tendsto (fun u => (i4Trilog (1 - u) - zeta3) / u) (𝓝[>] 0) (𝓝 (-π ^ 2 / 6)) := by
  let G := fun u : ℝ => -(dilogI (1 - u) / (1 - u))
  have hD₁ : ∀ᶠ u in 𝓝[>] 0, HasDerivAt (fun u => i4Trilog (1 - u) - zeta3) (G u) u := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with u hu
    have hu0 := (sub_pos.mpr hu.2).ne'
    have h := ((i4_hasDerivAt_trilog_of_ne (sub_lt_self 1 hu.1) hu0).comp u
      ((hasDerivAt_id' u).const_sub 1)).sub_const zeta3
    simpa only [G, mul_neg_one, Function.comp_def] using h
  have hF := (i4_tendsto_trilog_one.comp i4_tendsto_sub_to_one).sub_const zeta3
  have hL : Tendsto dilogI (𝓝[<] 1) (𝓝 (π ^ 2 / 6)) := by
    refine tendsto_Li₂_one_left.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 1)] with t ht
    exact (dilogI_eq_Li₂ ht).symm
  have ht : Tendsto (fun u : ℝ => 1 - u) (𝓝[>] 0) (𝓝 1) :=
    i4_tendsto_sub_to_one.mono_right nhdsWithin_le_nhds
  have hG := ((hL.comp i4_tendsto_sub_to_one).div ht one_ne_zero).neg
  exact HasDerivAt.lhopital_zero_nhdsGT hD₁ (Eventually.of_forall hasDerivAt_id')
    (Eventually.of_forall fun _ => one_ne_zero)
    (by simpa only [sub_self, Function.comp_def] using hF)
    (tendsto_id.mono_left nhdsWithin_le_nhds)
    (by simpa only [G, div_one, neg_div, Function.comp_def, Pi.div_apply] using hG)

theorem i4_outer_trilog_expansion_regular {f : ℝ → ℝ}
    (hd : DifferentiableAt ℝ f 0) (h1 : f 0 < 1) :
    I4OuterLogExpansion (𝓝[>] 0) (fun u => i4Trilog (f u)) (C (i4Trilog (f 0))) :=
  i4_outer_log_expansion_of_differentiable ((i4_hasDerivAt_trilog h1).differentiableAt.comp 0 hd)

theorem i4_outer_trilog_expansion_one {f : ℝ → ℝ}
    (hd : DifferentiableAt ℝ f 0) (h1 : f 0 = 1)
    (hf : ∀ᶠ u in 𝓝[>] 0, f u < 1) :
    I4OuterLogExpansion (𝓝[>] 0) (fun u => i4Trilog (f u)) (C zeta3) := by
  let g : ℝ → ℝ := fun u => 1 - f u
  have hg0 : g 0 = 0 := by simp [g, h1]
  have hgD : HasDerivAt g (-deriv f 0) 0 :=
    hd.hasDerivAt.const_sub 1
  have hg : Tendsto g (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.2
    refine ⟨?_, hf.mono fun u hu => sub_pos.mpr hu⟩
    simpa only [hg0] using hgD.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  have hSlope : Tendsto (fun u => g u / u) (𝓝[>] 0) (𝓝 (-deriv f 0)) := by
    refine hgD.tendsto_slope_zero_right.congr fun u => ?_
    simp only [zero_add, sub_zero, hg0, smul_eq_mul, div_eq_mul_inv]
    ring
  apply i4_outer_log_expansion_of_div_tendsto
  refine ((i4_trilog_slope_at_one.comp hg).mul hSlope).congr' ?_
  filter_upwards [hf] with u hu
  simp only [Function.comp_apply, g, sub_sub_cancel]
  rw [← mul_div_assoc, div_mul_cancel₀ _ (sub_pos.mpr hu).ne']

theorem i4_outer_trilog_expansion_large_neg {f g : ℝ → ℝ} {P : Polynomial ℝ}
    (hg : DifferentiableAt ℝ g 0) (hg0 : g 0 = 0)
    (hf : ∀ᶠ u in 𝓝[>] 0, f u < 0 ∧ g u = 1 / f u)
    (hl : I4OuterLogExpansion (𝓝[>] 0) (fun u => log (f u)) P) :
    I4OuterLogExpansion (𝓝[>] 0) (fun u => i4Trilog (f u))
      (C (-π ^ 2 / 6) * P - C (1 / 6) * P ^ 3) := by
  have hI := i4_outer_trilog_expansion_regular hg (by simp [hg0])
  rw [hg0, i4Trilog_zero, map_zero] at hI
  have H := i4_outer_log_expansion_add (i4_outer_log_expansion_sub
    (i4_outer_log_expansion_mul_const hl (-π ^ 2 / 6))
    (i4_outer_log_expansion_mul_const (i4_outer_log_expansion_pow hl 3) (1 / 6))) hI
  rw [add_zero] at H
  refine i4_outer_log_expansion_congr H ?_
  filter_upwards [hf] with u hu
  have hh := i4_outer_trilog_inv_neg (neg_pos.mpr hu.1)
  rw [neg_neg, div_neg, neg_neg, log_neg_eq_log, ← hu.2] at hh
  linarith

end QED.ThreeLoopE

end
