/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4P1OuterFiniteAnalytic
public import QED.ThreeLoopE.SetEMastersI4OuterMappedGap

/-!
# Set (e), master I₄: initial finite parts in the harmonic coordinate

The half-ray map changes the logarithm by a smooth term with value
zero at the origin. A logarithmic expansion keeps its polynomial
under the coordinate change.
-/

@[expose] public section

open Set Real Filter Topology Polynomial

namespace QED.ThreeLoopE

private theorem i4_outer_half_map_tendsto_zero :
    Tendsto i4OuterHalfMap (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have H : ContinuousAt (fun x : ℝ => x / (1 + x)) 0 :=
      continuousAt_id.div (continuousAt_const.add continuousAt_id) (by norm_num)
    change Tendsto (fun x : ℝ => x / (1 + x)) (𝓝[>] 0) (𝓝 0)
    simpa only [zero_div] using H.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
    exact (i4_outer_half_map_mem hx).1

private theorem i4_outer_half_map_log_sub :
    I4OuterLogExpansion (𝓝[>] 0) (fun x => log (i4OuterHalfMap x)) X := by
  have H : DifferentiableAt ℝ (fun x : ℝ => log (1 + x)) 0 := by
    exact (Real.differentiableAt_log (x := 1 + (0 : ℝ)) (by norm_num)).comp 0
      (by fun_prop)
  have h := i4_outer_log_expansion_sub (i4_outer_log_expansion_log (𝓝[>] 0))
    (i4_outer_log_expansion_of_differentiable H)
  simp only [add_zero, log_one, map_zero, sub_zero] at h
  refine i4_outer_log_expansion_congr h ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
  rw [i4OuterHalfMap, log_div hx.1.ne' (add_pos zero_lt_one hx.1).ne']

private theorem i4_outer_half_map_log_ratio :
    Tendsto (fun x => log x / log (i4OuterHalfMap x)) (𝓝[>] 0) (𝓝 1) := by
  have hL : Tendsto (fun x : ℝ => log (1 + x)) (𝓝[>] 0) (𝓝 0) := by
    have H : ContinuousAt (fun x : ℝ => log (1 + x)) 0 :=
      (continuousAt_const.add continuousAt_id).log (by norm_num)
    simpa only [add_zero, log_one] using H.tendsto.mono_left nhdsWithin_le_nhds
  have hI : Tendsto (fun x : ℝ => (log x)⁻¹) (𝓝[>] 0) (𝓝 0) :=
    tendsto_inv_atBot_zero.comp tendsto_log_nhdsGT_zero
  have H : Tendsto (fun x => log (i4OuterHalfMap x) / log x) (𝓝[>] 0) (𝓝 1) := by
    refine (by simpa only [zero_mul, sub_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub (hL.mul hI) :
      Tendsto (fun x => 1 - log (1 + x) * (log x)⁻¹) (𝓝[>] 0) (𝓝 1)).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
    rw [i4OuterHalfMap, log_div hx.1.ne' (add_pos zero_lt_one hx.1).ne',
      sub_div, div_self (log_neg hx.1 hx.2).ne, div_eq_mul_inv]
  simpa only [Function.comp_def, inv_div, inv_one] using H.inv₀ one_ne_zero

private theorem i4_outer_half_map_log_eval (P : Polynomial ℝ) :
    I4OuterLogExpansion (𝓝[>] 0) (fun x => P.eval (log (i4OuterHalfMap x))) P := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq =>
    simpa only [eval_add] using i4_outer_log_expansion_add hp hq
  | monomial n a =>
    simpa only [eval_monomial, C_mul_X_pow_eq_monomial] using
      i4_outer_log_expansion_mul_const (i4_outer_log_expansion_pow i4_outer_half_map_log_sub n) a

theorem i4_outer_log_expansion_half_map {F : ℝ → ℝ} {P : Polynomial ℝ}
    (h : I4OuterLogExpansion (𝓝[>] 0) F P) :
    I4OuterLogExpansion (𝓝[>] 0) (fun x => F (i4OuterHalfMap x)) P := by
  let R (x : ℝ) := F (i4OuterHalfMap x) - P.eval (log (i4OuterHalfMap x))
  have hR : I4OuterLogExpansion (𝓝[>] 0) R 0 := by
    intro n
    simp only [eval_zero, sub_zero]
    have H := ((h n).comp i4_outer_half_map_tendsto_zero).mul
      (i4_outer_half_map_log_ratio.pow n)
    rw [zero_mul] at H
    refine H.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
    have hZ := i4_outer_half_map_mem hx
    have hn : log (i4OuterHalfMap x) ≠ 0 := (log_neg hZ.1 (hZ.2.trans (by norm_num))).ne
    simp only [Function.comp_def, R, div_pow]
    field_simp [hn]
  refine i4_outer_log_expansion_congr
    (by simpa only [zero_add] using i4_outer_log_expansion_add hR (i4_outer_half_map_log_eval P)) ?_
  exact Eventually.of_forall fun x => sub_add_cancel _ _

end QED.ThreeLoopE

end
