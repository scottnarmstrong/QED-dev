/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4P1OuterFinitePart
public import Mathlib.Analysis.Calculus.Deriv.Basic
import QED.ThreeLoopE.SetEMastersI4P1OuterHPLRate
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Set (e), master I₄: closure of endpoint expansions

A function differentiable at the endpoint has a constant logarithmic
expansion. This is the base case for the finite combinations of
logarithms and polylogarithms in the primitive.
-/

public section

open Set Real Filter Topology Polynomial

namespace QED.ThreeLoopE

theorem i4_outer_log_expansion_of_div_tendsto {F : ℝ → ℝ} {a b : ℝ}
    (hF : Tendsto (fun x => (F x - a) / x) (𝓝[>] 0) (𝓝 b)) :
    I4OuterLogExpansion (𝓝[>] 0) F (C a) := by
  intro n
  have h := hF.mul (i4_tendsto_rpow_mul_log_pow 1 one_pos n)
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  rw [eval_C, rpow_one, ← mul_assoc, div_mul_cancel₀ _ hx.ne']

theorem i4_outer_log_expansion_of_deriv {F : ℝ → ℝ} {a : ℝ}
    (hF : HasDerivAt F a 0) : I4OuterLogExpansion (𝓝[>] 0) F (C (F 0)) := by
  apply i4_outer_log_expansion_of_div_tendsto
  refine hF.tendsto_slope_zero_right.congr fun x => ?_
  simp only [zero_add, smul_eq_mul, div_eq_mul_inv]
  ring

theorem i4_outer_log_expansion_of_differentiable {F : ℝ → ℝ}
    (hF : DifferentiableAt ℝ F 0) : I4OuterLogExpansion (𝓝[>] 0) F (C (F 0)) :=
  i4_outer_log_expansion_of_deriv hF.hasDerivAt

theorem i4_outer_log_expansion_tendsto {F : ℝ → ℝ} {a : ℝ} {l : Filter ℝ}
    (hF : I4OuterLogExpansion l F (C a)) : Tendsto F l (𝓝 a) := by
  have h : Tendsto (fun x => F x - a) l (𝓝 0) :=
    by simpa only [eval_C, pow_zero, mul_one] using hF 0
  simpa only [zero_add, sub_add_cancel] using h.add_const a

theorem i4_outer_log_expansion_mul_const {F : ℝ → ℝ} {l : Filter ℝ} {P : Polynomial ℝ}
    (hF : I4OuterLogExpansion l F P) (c : ℝ) :
    I4OuterLogExpansion l (fun x => c * F x) (C c * P) :=
  i4_outer_log_expansion_mul (i4_outer_log_expansion_const l c) hF

theorem i4_outer_log_expansion_pow {F : ℝ → ℝ} {l : Filter ℝ} {P : Polynomial ℝ}
    (hF : I4OuterLogExpansion l F P) (n : ℕ) :
    I4OuterLogExpansion l (fun x => F x ^ n) (P ^ n) := by
  induction n with
  | zero => simpa only [pow_zero, map_one] using i4_outer_log_expansion_const l 1
  | succ n ih => simpa only [pow_succ] using i4_outer_log_expansion_mul ih hF

theorem i4_outer_log_expansion_sum {α : Type*} {l : Filter ℝ} (s : List α)
    (F : α → ℝ → ℝ) (P : α → Polynomial ℝ)
    (h : ∀ a ∈ s, I4OuterLogExpansion l (F a) (P a)) :
    I4OuterLogExpansion l (fun x => (s.map fun a => F a x).sum) (s.map P).sum := by
  induction s with
  | nil => simpa only [List.map_nil, List.sum_nil, map_zero] using
      i4_outer_log_expansion_const l 0
  | cons a s ih =>
    exact i4_outer_log_expansion_add (h a (by simp))
      (ih (fun b hb => h b (List.mem_cons_of_mem _ hb)))

end QED.ThreeLoopE

end
