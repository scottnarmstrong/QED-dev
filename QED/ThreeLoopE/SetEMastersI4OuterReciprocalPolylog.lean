/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4OuterReciprocalFactor
import QED.ThreeLoopE.SetEMastersI4P2ScaleTrilog
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Set (e), master I₄: factored polylogarithms as reciprocal words

If an argument and its complement are factored in the reciprocal
alphabet, their logarithmic derivatives determine the dilogarithm
and trilogarithm expansions. The local finite part gives the initial
constant in each expansion.
-/

@[expose] public section

open Set Real Filter Topology Polynomial QED.TwoLoop.UnitXClose

namespace QED.ThreeLoopE

variable {α : Type*} [DecidableEq α]

/-- Weights of the negative logarithmic derivative. -/
def i4ReciprocalNegativeWeights (u : List (ℤ × α)) : List (ℝ × α) :=
  (i4ReciprocalFactorWeights u).map fun q => (-q.1, q.2)

/-- The reciprocal word expansion of a factored dilogarithm. -/
noncomputable def i4ReciprocalDilogSum (r : α → ℝ) (a b : α)
    (c d : ℝ) (u v : List (ℤ × α)) : I4ReciprocalSum α :=
  i4ReciprocalWithInitial
    ((i4OuterDilogFactorPolynomial c (i4ReciprocalFactors r a b u) 0 1).coeff 0)
    (i4ReciprocalNegativeWeights u) (i4ReciprocalLogSum r a b d v)

/-- The reciprocal word expansion of a factored trilogarithm. -/
noncomputable def i4ReciprocalTrilogSum (r : α → ℝ) (a b : α)
    (c d : ℝ) (u v : List (ℤ × α)) : I4ReciprocalSum α :=
  i4ReciprocalWithInitial
    ((i4OuterTrilogFactorPolynomial c (i4ReciprocalFactors r a b u) 0 1).coeff 0)
    (i4ReciprocalFactorWeights u) (i4ReciprocalDilogSum r a b c d u v)

variable {r : α → ℝ} {a b : α}

omit [DecidableEq α] in
private theorem i4_reciprocal_neg_pole_sum (u : List (ℤ × α)) (x : ℝ) :
    ((i4ReciprocalNegativeWeights u).map fun q => q.1 * i4ReciprocalKernel r a b q.2 x).sum =
      -i4OuterPoleSum (i4OuterFactorPowers (i4ReciprocalFactors r a b u)) x := by
  rw [i4_reciprocal_factor_pole_sum]
  simp only [i4ReciprocalNegativeWeights, List.map_map, Function.comp_def, neg_mul]
  let K := fun (q : ℝ × α) => q.1 * i4ReciprocalKernel r a b q.2 x
  change ((i4ReciprocalFactorWeights u).map fun q => -K q).sum =
    -((i4ReciprocalFactorWeights u).map K).sum
  simpa only [neg_one_mul] using
    (List.sum_map_mul_left (l := i4ReciprocalFactorWeights u) (f := K) (-1))

theorem i4_reciprocal_dilog_sum_eq (hinj : Function.Injective r) (hab : a ≠ b)
    (hno : ∀ e, i4ReciprocalCoordinate r a b e ∉ Ioo 0 1)
    {c d : ℝ} (hc : c ≠ 0) (hd : d ≠ 0) (u v : List (ℤ × α))
    (hcomp : ∀ t ∈ Ioo (0 : ℝ) 1, 1 - i4OuterFactor c (i4ReciprocalFactors r a b u) t =
      i4OuterFactor d (i4ReciprocalFactors r a b v) t) {x : ℝ} (hx : x ∈ Ioo 0 1) :
    i4RealDilog (i4OuterFactor c (i4ReciprocalFactors r a b u) x) =
      (i4ReciprocalDilogSum r a b c d u v).value r a b x := by
  let A := i4ReciprocalFactors r a b u
  let B := i4ReciprocalFactors r a b v
  let V := i4ReciprocalLogSum r a b d v
  let W := i4ReciprocalDilogSum r a b c d u v
  have hL : I4OuterLogExpansion (𝓝[>] 0) (fun t => log (1 - i4OuterFactor c A (0 + 1 * t)))
      (i4OuterLogFactorPolynomial d B 0 1) := by
    refine i4_outer_log_expansion_congr
      (i4_outer_log_expansion_factor (c := d) (e := 0) (s := 1) hd one_ne_zero B) ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    simpa only [zero_add, one_mul] using congrArg log (hcomp t ht).symm
  have hD : I4OuterLogExpansion (𝓝[>] 0) (fun t => i4RealDilog (i4OuterFactor c A t))
      (i4OuterDilogFactorPolynomial c A 0 1) :=
    i4_outer_log_expansion_congr (i4_outer_dilog_factor_expansion hc one_ne_zero A hL)
      (Eventually.of_forall fun _ => by simp only [one_mul, zero_add])
  refine i4_outer_eq_of_deriv_of_constant_coeff (f := fun t => i4RealDilog (i4OuterFactor c A t))
    (g := W.value r a b) (d := fun t =>
      -i4OuterPoleSum (i4OuterFactorPowers A) t * log (1 - i4OuterFactor c A t))
    ?_ ?_ hD (i4_reciprocal_sum_expansion hinj hab hno W) ?_ hx
  · intro t ht
    have hne : i4OuterFactor c A t ≠ 0 :=
      i4_outer_factor_ne_zero hc (i4_reciprocal_factors_ne hno ht u)
    have hne' := i4_outer_factor_ne_zero hd (i4_reciprocal_factors_ne hno ht v)
    have h1 : i4OuterFactor c A t ≠ 1 := fun h =>
      hne' (by rw [← hcomp t ht, h, sub_self])
    have h := (i4_hasDerivAt_real_dilog h1 hne).comp t
      (i4_hasDerivAt_outer_factor (C := c) (i4_reciprocal_factors_ne hno ht u))
    refine h.congr_deriv ?_
    change (-log (1 - i4OuterFactor c A t) / i4OuterFactor c A t) *
      (i4OuterFactor c A t * _) = _
    field_simp [hne]
  · intro t ht
    have h := i4_reciprocal_with_initial_hasDerivAt hinj hab hno
      ((i4OuterDilogFactorPolynomial c A 0 1).coeff 0) (i4ReciprocalNegativeWeights u) V ht
    refine h.congr_deriv ?_
    rw [i4_reciprocal_neg_pole_sum, ← i4_reciprocal_log_sum_eq hinj hab hno hd v ht, hcomp t ht]
  · change _ = ((i4ReciprocalWithInitial _ _ V).initialPolynomial a).coeff 0
    rw [i4_reciprocal_with_initial_coeff]

theorem i4_reciprocal_trilog_sum_eq (hinj : Function.Injective r) (hab : a ≠ b)
    (hno : ∀ e, i4ReciprocalCoordinate r a b e ∉ Ioo 0 1)
    {c d : ℝ} (hc : c ≠ 0) (hd : d ≠ 0) (u v : List (ℤ × α))
    (hcomp : ∀ t ∈ Ioo (0 : ℝ) 1, 1 - i4OuterFactor c (i4ReciprocalFactors r a b u) t =
      i4OuterFactor d (i4ReciprocalFactors r a b v) t)
    (hlt : ∀ t ∈ Ioo (0 : ℝ) 1, i4OuterFactor c (i4ReciprocalFactors r a b u) t < 1)
    {x : ℝ} (hx : x ∈ Ioo 0 1) : i4Trilog (i4OuterFactor c (i4ReciprocalFactors r a b u) x) =
      (i4ReciprocalTrilogSum r a b c d u v).value r a b x := by
  let A := i4ReciprocalFactors r a b u
  let V := i4ReciprocalDilogSum r a b c d u v
  let W := i4ReciprocalTrilogSum r a b c d u v
  have hLt : ∀ᶠ t in 𝓝[>] (0 : ℝ), i4OuterFactor c A (0 + 1 * t) < 1 := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    simpa only [zero_add, one_mul] using hlt t ht
  have hT : I4OuterLogExpansion (𝓝[>] 0) (fun t => i4Trilog (i4OuterFactor c A t))
      (i4OuterTrilogFactorPolynomial c A 0 1) :=
    i4_outer_log_expansion_congr (i4_outer_trilog_factor_expansion hc one_ne_zero A hLt)
      (Eventually.of_forall fun _ => by simp only [one_mul, zero_add])
  refine i4_outer_eq_of_deriv_of_constant_coeff (f := fun t => i4Trilog (i4OuterFactor c A t))
    (g := W.value r a b) (d := fun t =>
      i4OuterPoleSum (i4OuterFactorPowers A) t * i4RealDilog (i4OuterFactor c A t))
    ?_ ?_ hT (i4_reciprocal_sum_expansion hinj hab hno W) ?_ hx
  · intro t ht
    have ht' : i4OuterFactor c A t < 1 := hlt t ht
    have hne : i4OuterFactor c A t ≠ 0 :=
      i4_outer_factor_ne_zero hc (i4_reciprocal_factors_ne hno ht u)
    have h := (i4_hasDerivAt_trilog_of_ne ht' hne).comp t
      (i4_hasDerivAt_outer_factor (C := c) (i4_reciprocal_factors_ne hno ht u))
    refine h.congr_deriv ?_
    change (dilogI (i4OuterFactor c A t) / i4OuterFactor c A t) *
      (i4OuterFactor c A t * _) = _
    rw [i4RealDilog, ite_eq_left ht']
    field_simp [hne]
  · intro t ht
    have h := i4_reciprocal_with_initial_hasDerivAt hinj hab hno
      ((i4OuterTrilogFactorPolynomial c A 0 1).coeff 0) (i4ReciprocalFactorWeights u) V ht
    refine h.congr_deriv ?_
    rw [← i4_reciprocal_factor_pole_sum,
      ← i4_reciprocal_dilog_sum_eq hinj hab hno hc hd u v hcomp ht]
  · change _ = ((i4ReciprocalWithInitial _ _ V).initialPolynomial a).coeff 0
    rw [i4_reciprocal_with_initial_coeff]

end QED.ThreeLoopE

end
