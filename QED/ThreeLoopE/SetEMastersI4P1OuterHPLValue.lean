/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4P1OuterHPL
import QED.ThreeLoopE.SetEMastersI4P1OuterHPLExpansion
import QED.ThreeLoopE.SetEMastersI4P1OuterHPLZero
import QED.Polylog.ExtraIntegrals
import QED.Polylog.HPLValuesTrailing
import QED.Polylog.HPLValues3
import QED.Polylog.HPLValues4
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Set (e), master I₄: the linear harmonic primitive at one

The positive powers of the endpoint logarithm cancel under shuffle
regularization. The constant term reduces to zeta values using the
weight-four harmonic endpoint identities.
-/

public section

open MeasureTheory Set Real Filter Topology Polynomial QED.Polylog QED.Polylog.HPL

namespace QED.ThreeLoopE

open Letter

private noncomputable def i4P1HPLPrimAtOne : Polynomial ℝ :=
  C (π ^ 2 / 2)
    + C (-8) * i4OuterHPLPolynomial [zero, zero, zero, negOne]
    + C (2) * i4OuterHPLPolynomial [zero, zero, negOne, zero]
    + C (8) * i4OuterHPLPolynomial [zero, zero, negOne, negOne]
    + C (-6) * i4OuterHPLPolynomial [zero, zero, one, zero]
    + C (6) * i4OuterHPLPolynomial [zero, negOne, zero]
    + C (-12) * i4OuterHPLPolynomial [zero, negOne, negOne]
    + C (-π ^ 2 / 3) * i4OuterHPLPolynomial [zero, one]
    + C (-2) * i4OuterHPLPolynomial [zero, one, zero, zero]
    + C (4) * i4OuterHPLPolynomial [zero, one, zero, negOne]
    + C (-2 * zeta3 + π ^ 2) * i4OuterHPLPolynomial [one]
    + C (6) * i4OuterHPLPolynomial [one, zero, zero]
    + C (6) * i4OuterHPLPolynomial [one, zero, zero, zero]
    + C (-4) * i4OuterHPLPolynomial [one, zero, zero, negOne]
    + C (-12) * i4OuterHPLPolynomial [one, zero, negOne]
    + C (-8) * i4OuterHPLPolynomial [one, zero, negOne, zero]
    + C (16) * i4OuterHPLPolynomial [one, zero, negOne, negOne]
    + C (-2 * π ^ 2 / 3) * i4OuterHPLPolynomial [one, one]
    + C (-4) * i4OuterHPLPolynomial [one, one, zero, zero]
    + C (8) * i4OuterHPLPolynomial [one, one, zero, negOne]

private theorem i4_p1_hpl_expansion :
    I4OuterLogExpansion (𝓝[>] 0) (fun u => i4P1HPLPrim (1 - u)) i4P1HPLPrimAtOne := by
  let l := 𝓝[>] (0 : ℝ)
  have hc : I4OuterLogExpansion l (fun u => π ^ 2 / 2 * (1 - u)) (C (π ^ 2 / 2)) := by
    have H := (hasDerivAt_id' (0 : ℝ)).const_sub 1
    have h := i4_outer_log_expansion_of_deriv (H.const_mul (π ^ 2 / 2))
    simpa only [sub_zero, mul_one] using h
  have H (w : List Letter) (c : ℝ) :=
    i4_outer_log_expansion_mul_const (i4_outer_hpl_expansion_one w) c
  have hd {f : ℝ → ℝ} (hf : DifferentiableAt ℝ f 0) (h0 : f 0 = 0)
      (w : List Letter) : I4OuterLogExpansion l (fun u => f u * hpl w (1 - u)) 0 := by
    have h := i4_outer_log_expansion_of_differentiable hf
    rw [h0, map_zero] at h
    simpa only [zero_mul] using i4_outer_log_expansion_mul h (i4_outer_hpl_expansion_one w)
  have h1 := H [zero, zero, zero, negOne] (-8)
  have h2 := H [zero, zero, negOne, zero] (2)
  have h3 := H [zero, zero, negOne, negOne] (8)
  have h4 := H [zero, zero, one, zero] (-6)
  have h5 := hd (f := fun u => 6 * ((1 - u) - 1))
    (by fun_prop (disch := norm_num)) (by norm_num) [zero, negOne]
  have h6 := H [zero, negOne, zero] (6)
  have h7 := H [zero, negOne, negOne] (-12)
  have h8 := H [zero, one] (-π ^ 2 / 3)
  have h9 := H [zero, one, zero, zero] (-2)
  have h10 := H [zero, one, zero, negOne] (4)
  have h11 := hd (f := fun u => 3 * ((1 - u) - (1 - u)⁻¹))
    (by fun_prop (disch := norm_num)) (by norm_num) [negOne, zero]
  have h12 := hd (f := fun u => -6 * ((1 - u) - (1 - u)⁻¹))
    (by fun_prop (disch := norm_num)) (by norm_num) [negOne, negOne]
  have h13 := H [one] (-2 * zeta3 + π ^ 2)
  have h14 := hd (f := fun u => 3 * ((1 - u) - 2 + (1 - u)⁻¹))
    (by fun_prop (disch := norm_num)) (by norm_num) [one, zero]
  have h15 := H [one, zero, zero] (6)
  have h16 := H [one, zero, zero, zero] (6)
  have h17 := H [one, zero, zero, negOne] (-4)
  have h18 := H [one, zero, negOne] (-12)
  have h19 := H [one, zero, negOne, zero] (-8)
  have h20 := H [one, zero, negOne, negOne] (16)
  have h21 := H [one, one] (-2 * π ^ 2 / 3)
  have h22 := H [one, one, zero, zero] (-4)
  have h23 := H [one, one, zero, negOne] (8)
  have G2 := i4_outer_log_expansion_add (i4_outer_log_expansion_add hc h1) h2
  have G4 := i4_outer_log_expansion_add (i4_outer_log_expansion_add G2 h3) h4
  have G6 := i4_outer_log_expansion_add (i4_outer_log_expansion_add G4 h5) h6
  have G8 := i4_outer_log_expansion_add (i4_outer_log_expansion_add G6 h7) h8
  have G10 := i4_outer_log_expansion_add (i4_outer_log_expansion_add G8 h9) h10
  have G12 := i4_outer_log_expansion_add (i4_outer_log_expansion_add G10 h11) h12
  have G14 := i4_outer_log_expansion_add (i4_outer_log_expansion_add G12 h13) h14
  have G16 := i4_outer_log_expansion_add (i4_outer_log_expansion_add G14 h15) h16
  have G18 := i4_outer_log_expansion_add (i4_outer_log_expansion_add G16 h17) h18
  have G20 := i4_outer_log_expansion_add (i4_outer_log_expansion_add G18 h19) h20
  have G22 := i4_outer_log_expansion_add (i4_outer_log_expansion_add G20 h21) h22
  have h := i4_outer_log_expansion_add G22 h23
  simpa only [i4P1HPLPrim, i4P1HPLPrimAtOne, add_zero] using h

private theorem i4_p1_hpl_at_one_const :
    i4P1HPLPrimAtOne = C (3 * zeta3 - 7 * π ^ 4 / 60 + π ^ 2 / 2) := by
  apply Polynomial.funext
  intro t
  norm_num [i4P1HPLPrimAtOne, i4OuterHPLPolynomial, regExpandWord, splitOnes, regExpand,
    insertOne, shuffle_cons_cons, shuffle_nil_left, shuffle_nil_right, eval_add, eval_mul,
    eval_C, eval_pow, eval_neg, eval_X]
  simp only [hpl_zero_negOne_at_one,
    hpl_zero_negOne_negOne_at_one,
    hpl_zero_negOne_negOne_one_at_one,
    hpl_zero_negOne_one_at_one,
    hpl_zero_negOne_one_negOne_at_one,
    hpl_zero_negOne_one_one_at_one,
    hpl_zero_negOne_one_zero_at_one,
    hpl_zero_negOne_zero_at_one,
    hpl_zero_negOne_zero_one_at_one,
    hpl_zero_one_at_one,
    hpl_zero_one_negOne_at_one,
    hpl_zero_one_negOne_negOne_at_one,
    hpl_zero_one_negOne_one_at_one,
    hpl_zero_one_negOne_zero_at_one,
    hpl_zero_one_one_negOne_at_one,
    hpl_zero_one_one_zero_at_one,
    hpl_zero_one_zero_at_one,
    hpl_zero_one_zero_negOne_at_one,
    hpl_zero_one_zero_one_at_one,
    hpl_zero_one_zero_zero_at_one,
    hpl_zero_zero_at_one,
    hpl_zero_zero_negOne_at_one,
    hpl_zero_zero_negOne_negOne_at_one,
    hpl_zero_zero_negOne_one_at_one,
    hpl_zero_zero_negOne_zero_at_one,
    hpl_zero_zero_one_at_one,
    hpl_zero_zero_one_negOne_at_one,
    hpl_zero_zero_one_one_at_one,
    hpl_zero_zero_one_zero_at_one,
    hpl_zero_zero_zero_at_one,
    hpl_zero_zero_zero_negOne_at_one,
    hpl_zero_zero_zero_one_at_one]
  ring

theorem i4_tendsto_p1_hpl_prim_one :
    Tendsto i4P1HPLPrim (𝓝[<] 1) (𝓝 (3 * zeta3 - 7 * π ^ 4 / 60 + π ^ 2 / 2)) := by
  have h := i4_p1_hpl_expansion
  rw [i4_p1_hpl_at_one_const] at h
  refine ((i4_outer_log_expansion_tendsto h).comp QED.Polylog.tendsto_one_sub_nhdsLT_one).congr
    fun x => ?_
  simp only [Function.comp_apply, sub_sub_cancel]

theorem i4_integral_p1_hpl_density (hi : IntegrableOn i4P1HPLDensity (Ioo 0 1)) :
    (∫ x in Ioo (0 : ℝ) 1, i4P1HPLDensity x) = 3 * zeta3 - 7 * π ^ 4 / 60 + π ^ 2 / 2 := by
  have hI := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 hi
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one
      (fun _ hx => i4_hasDerivAt_p1_hpl_prim hx) hI i4_tendsto_p1_hpl_prim_zero
      i4_tendsto_p1_hpl_prim_one, sub_zero]

end QED.ThreeLoopE

end
