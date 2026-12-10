/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4P2OuterHPL
public import QED.Polylog.Zeta5
import QED.ThreeLoopE.SetEMastersI4P1OuterHPLExpansion
import QED.Polylog.HPLValuesTrailing
import QED.Polylog.HPLValues3
import QED.Polylog.ExtraIntegrals
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Set (e), master I₄: the quadratic harmonic primitive at one

Shuffle regularization converts the leading-one words to a
polynomial in the endpoint logarithm. Its positive powers cancel.
The constant coefficient is a weight-five harmonic endpoint value.
-/

public section

open Set Real Filter Topology Polynomial QED.Polylog QED.Polylog.HPL

namespace QED.ThreeLoopE

open Letter

private noncomputable def i4P2HPLPrimAtOne : Polynomial ℝ :=
  (i4P2HPLTerms.map fun (a, b, c, w) => C (a + b + c) * i4OuterHPLPolynomial w).sum

private theorem i4_p2_hpl_expansion :
    I4OuterLogExpansion (𝓝[>] 0) (fun u => i4P2HPLPrim (1 - u)) i4P2HPLPrimAtOne := by
  apply i4_outer_log_expansion_sum i4P2HPLTerms
  intro t _
  obtain ⟨a, b, c, w⟩ := t
  have hd : DifferentiableAt ℝ (fun u : ℝ => a * (1 - u) + b + c * (1 - u)⁻¹) 0 := by
    fun_prop (disch := norm_num)
  have h := i4_outer_log_expansion_of_differentiable hd
  simp only [sub_zero, inv_one, mul_one] at h
  exact i4_outer_log_expansion_mul h (i4_outer_hpl_expansion_one w)

private theorem i4_p2_hpl_polynomial_one :
    i4P2HPLPrimAtOne = C (-5 * π ^ 2 * zeta3 - 41 * π ^ 4 / 30 +
      132 * zeta5 - 36 * zeta3 + 17 * π ^ 2) := by
  apply Polynomial.funext
  intro t
  norm_num [i4P2HPLPrimAtOne, i4P2HPLTerms, i4OuterHPLPolynomial, regExpandWord, splitOnes,
    regExpand, insertOne, shuffle_cons_cons, shuffle_nil_left, shuffle_nil_right,
    eval_add, eval_mul, eval_C, eval_pow, eval_neg, eval_X]
  simp only [hpl_negOne_zero_at_one,
    hpl_zero_at_one,
    hpl_zero_negOne_at_one,
    hpl_zero_negOne_negOne_at_one,
    hpl_zero_negOne_negOne_negOne_at_one,
    hpl_zero_negOne_negOne_negOne_one_at_one,
    hpl_zero_negOne_negOne_one_at_one,
    hpl_zero_negOne_negOne_one_negOne_at_one,
    hpl_zero_negOne_negOne_one_one_at_one,
    hpl_zero_negOne_negOne_one_zero_at_one,
    hpl_zero_negOne_negOne_zero_at_one,
    hpl_zero_negOne_negOne_zero_one_at_one,
    hpl_zero_negOne_one_at_one,
    hpl_zero_negOne_one_negOne_at_one,
    hpl_zero_negOne_one_negOne_negOne_at_one,
    hpl_zero_negOne_one_negOne_one_at_one,
    hpl_zero_negOne_one_negOne_zero_at_one,
    hpl_zero_negOne_one_one_at_one,
    hpl_zero_negOne_one_one_negOne_at_one,
    hpl_zero_negOne_one_one_one_at_one,
    hpl_zero_negOne_one_one_zero_at_one,
    hpl_zero_negOne_one_zero_at_one,
    hpl_zero_negOne_one_zero_negOne_at_one,
    hpl_zero_negOne_one_zero_one_at_one,
    hpl_zero_negOne_one_zero_zero_at_one,
    hpl_zero_negOne_zero_at_one,
    hpl_zero_negOne_zero_negOne_at_one,
    hpl_zero_negOne_zero_negOne_one_at_one,
    hpl_zero_negOne_zero_one_at_one,
    hpl_zero_negOne_zero_one_negOne_at_one,
    hpl_zero_negOne_zero_one_one_at_one,
    hpl_zero_negOne_zero_one_zero_at_one,
    hpl_zero_negOne_zero_zero_at_one,
    hpl_zero_negOne_zero_zero_one_at_one,
    hpl_zero_one_at_one,
    hpl_zero_one_negOne_at_one,
    hpl_zero_one_negOne_negOne_at_one,
    hpl_zero_one_negOne_negOne_negOne_at_one,
    hpl_zero_one_negOne_negOne_one_at_one,
    hpl_zero_one_negOne_negOne_zero_at_one,
    hpl_zero_one_negOne_one_at_one,
    hpl_zero_one_negOne_one_negOne_at_one,
    hpl_zero_one_negOne_one_one_at_one,
    hpl_zero_one_negOne_one_zero_at_one,
    hpl_zero_one_negOne_zero_at_one,
    hpl_zero_one_negOne_zero_negOne_at_one,
    hpl_zero_one_negOne_zero_one_at_one,
    hpl_zero_one_negOne_zero_zero_at_one,
    hpl_zero_one_one_at_one,
    hpl_zero_one_one_negOne_at_one,
    hpl_zero_one_one_negOne_negOne_at_one,
    hpl_zero_one_one_negOne_one_at_one,
    hpl_zero_one_one_negOne_zero_at_one,
    hpl_zero_one_one_one_negOne_at_one,
    hpl_zero_one_one_one_zero_at_one,
    hpl_zero_one_one_zero_at_one,
    hpl_zero_one_one_zero_negOne_at_one,
    hpl_zero_one_one_zero_one_at_one,
    hpl_zero_one_one_zero_zero_at_one,
    hpl_zero_one_zero_at_one,
    hpl_zero_one_zero_negOne_at_one,
    hpl_zero_one_zero_negOne_negOne_at_one,
    hpl_zero_one_zero_negOne_one_at_one,
    hpl_zero_one_zero_negOne_zero_at_one,
    hpl_zero_one_zero_one_at_one,
    hpl_zero_one_zero_one_negOne_at_one,
    hpl_zero_one_zero_one_one_at_one,
    hpl_zero_one_zero_one_zero_at_one,
    hpl_zero_one_zero_zero_at_one,
    hpl_zero_one_zero_zero_negOne_at_one,
    hpl_zero_one_zero_zero_one_at_one,
    hpl_zero_one_zero_zero_zero_at_one,
    hpl_zero_zero_at_one,
    hpl_zero_zero_negOne_at_one,
    hpl_zero_zero_negOne_negOne_at_one,
    hpl_zero_zero_negOne_negOne_negOne_at_one,
    hpl_zero_zero_negOne_negOne_one_at_one,
    hpl_zero_zero_negOne_negOne_zero_at_one,
    hpl_zero_zero_negOne_one_at_one,
    hpl_zero_zero_negOne_one_negOne_at_one,
    hpl_zero_zero_negOne_one_one_at_one,
    hpl_zero_zero_negOne_one_zero_at_one,
    hpl_zero_zero_negOne_zero_at_one,
    hpl_zero_zero_negOne_zero_negOne_at_one,
    hpl_zero_zero_negOne_zero_one_at_one,
    hpl_zero_zero_negOne_zero_zero_at_one,
    hpl_zero_zero_one_at_one,
    hpl_zero_zero_one_negOne_at_one,
    hpl_zero_zero_one_negOne_negOne_at_one,
    hpl_zero_zero_one_negOne_one_at_one,
    hpl_zero_zero_one_negOne_zero_at_one,
    hpl_zero_zero_one_one_at_one,
    hpl_zero_zero_one_one_negOne_at_one,
    hpl_zero_zero_one_one_one_at_one,
    hpl_zero_zero_one_one_zero_at_one,
    hpl_zero_zero_one_zero_at_one,
    hpl_zero_zero_one_zero_negOne_at_one,
    hpl_zero_zero_one_zero_one_at_one,
    hpl_zero_zero_one_zero_zero_at_one,
    hpl_zero_zero_zero_at_one,
    hpl_zero_zero_zero_negOne_at_one,
    hpl_zero_zero_zero_negOne_negOne_at_one,
    hpl_zero_zero_zero_negOne_one_at_one,
    hpl_zero_zero_zero_negOne_zero_at_one,
    hpl_zero_zero_zero_one_at_one,
    hpl_zero_zero_zero_one_negOne_at_one,
    hpl_zero_zero_zero_one_one_at_one,
    hpl_zero_zero_zero_one_zero_at_one,
    hpl_zero_zero_zero_zero_at_one,
    hpl_zero_zero_zero_zero_negOne_at_one,
    hpl_zero_zero_zero_zero_one_at_one]
  ring

theorem i4_tendsto_p2_hpl_prim_one :
    Tendsto i4P2HPLPrim (𝓝[<] 1)
      (𝓝 (-5 * π ^ 2 * zeta3 - 41 * π ^ 4 / 30 + 132 * zeta5 - 36 * zeta3 + 17 * π ^ 2)) := by
  have h := i4_p2_hpl_expansion
  rw [i4_p2_hpl_polynomial_one] at h
  refine ((i4_outer_log_expansion_tendsto h).comp tendsto_one_sub_nhdsLT_one).congr fun x => ?_
  simp only [Function.comp_apply, sub_sub_cancel]

end QED.ThreeLoopE

end
