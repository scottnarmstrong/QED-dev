/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4OuterTangentPure

/-!
# Set (e), master I₄: rescaling the endpoint distance

Changing the distance to the endpoint by a fixed positive scale
translates the logarithmic expansion polynomial. The rescaled
finite part is the evaluation of that polynomial at the shift.
-/

@[expose] public section

open Set Real Filter Topology Polynomial

namespace QED.ThreeLoopE

private theorem i4_endpoint_rescale_tendsto {d : ℝ} (hd : 0 < d) :
    Tendsto (fun u : ℝ => u / d) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have H : ContinuousAt (fun u : ℝ => u / d) 0 := continuousAt_id.div_const d
    simpa only [zero_div] using H.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact div_pos hx hd

private theorem i4_outer_rescale_remainder {F : ℝ → ℝ}
    (h : ∀ n : ℕ, Tendsto (fun x => F x * log x ^ n) (𝓝[>] 0) (𝓝 0))
    (P : Polynomial ℝ) :
    Tendsto (fun x => F x * P.eval (log x)) (𝓝[>] 0) (𝓝 0) := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq =>
    simpa only [← mul_add, eval_add, add_zero] using hp.add hq
  | monomial n a =>
    simpa only [mul_zero, eval_monomial, mul_left_comm] using (h n).const_mul a

theorem i4_outer_log_expansion_rescale {F : ℝ → ℝ} {P : Polynomial ℝ}
    (hP : I4OuterLogExpansion (𝓝[>] 0) F P) {d : ℝ} (hd : 0 < d) :
    I4OuterLogExpansion (𝓝[>] 0) (fun u => F (u / d)) (P.comp (X - C (log d))) := by
  intro n
  let R (x : ℝ) := F x - P.eval (log x)
  let Q : Polynomial ℝ := (X + C (log d)) ^ n
  have H := (i4_outer_rescale_remainder (F := R) hP Q).comp (i4_endpoint_rescale_tendsto hd)
  refine H.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  simp only [Function.comp_apply, R, Q, eval_pow, eval_add, eval_sub, eval_X, eval_C,
    eval_comp, log_div hx.ne' hd.ne', sub_add_cancel]

theorem i4_outer_rescaled_log_constant_coeff (P : Polynomial ℝ) (d : ℝ) :
    (P.comp (X - C (log d))).coeff 0 = P.eval (-log d) := by
  rw [coeff_zero_eq_eval_zero, eval_comp]
  simp

end QED.ThreeLoopE

end
