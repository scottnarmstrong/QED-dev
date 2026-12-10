/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4OuterExactP1Combine

/-!
# Set (e), master I₄: discarding cancelled weighted atoms

A combined coefficient that is a zero rational function contributes
zero to the finite part of either endpoint.
-/

@[expose] public section

open Polynomial

namespace QED.ThreeLoopE

/-- Test whether the coefficient is a rational function with zero numerator. -/
def i4ExactP1CoefficientZero : I4ExactFiniteValue → Bool
  | .rational f => f.zeroTest
  | _ => false

private theorem i4_exact_p1_coefficient_zero_sound (y : ℝ) {F : I4ExactFiniteValue}
    (h : i4ExactP1CoefficientZero F = true) : F.value y = 0 := by
  cases F with
  | rational f => exact i4_exact_rational_value_zero f y h
  | _ => exact False.elim (Bool.noConfusion h)

/-- Remove weighted atoms whose combined coefficient is identically zero. -/
def i4ExactP1Prune (u : List I4ExactP1Term) : List I4ExactP1Term :=
  u.filter fun q => !(i4ExactP1CoefficientZero q.1)

theorem i4_exact_p1_prune_value (y : ℝ) (g : I4OuterWeight × I4OuterAtom → ℝ)
    (u : List I4ExactP1Term) :
    i4ExactP1WeightedSum y g (i4ExactP1Prune u) = i4ExactP1WeightedSum y g u := by
  induction u with
  | nil => rfl
  | cons q u ih =>
    cases hq : i4ExactP1CoefficientZero q.1 with
    | false =>
      simpa only [i4ExactP1Prune, List.filter_cons, hq, Bool.not_false, ite_true,
        i4ExactP1WeightedSum, List.map_cons, List.sum_cons] using
        congrArg (fun x => q.1.value y * g q.2 + x) ih
    | true =>
      simp only [i4ExactP1Prune, List.filter_cons, hq, Bool.not_true,
        Bool.false_eq_true, ite_false,
        i4ExactP1WeightedSum, List.map_cons, List.sum_cons,
        i4_exact_p1_coefficient_zero_sound y hq, zero_mul, zero_add] at ih ⊢
      exact ih

theorem i4_exact_p1_combined_endpoint {y : ℝ} (hy : 0 < y) (j : I4OuterSector)
    {e s : I4ExactRational} (hs : s.value y = 1 ∨ s.value y = -1)
    {u : List I4ExactP1Term}
    (hu : i4ExactP1CoefficientListsEqual (i4ExactP1CombineAtoms (i4ExactP1Terms j)) u = true)
    {F : List I4ExactFiniteValue} {size count : ℕ}
    (h : List.Forall₂ (fun v A => i4ExactP1CheckGroup e s v A = true)
      (i4ExactChunks size count (i4ExactP1Prune u)) F) :
    (i4P1OuterPrimPolynomial j (y / (1 + 2 * y)) (e.value y) (s.value y)).coeff 0 =
      (i4ExactFiniteListSum F).value y := by
  rw [i4_p1_outer_prim_finite _ _ _ _ hs, ← i4_exact_p1_terms_sound hy, List.map_map]
  let g := fun q : I4OuterWeight × I4OuterAtom =>
    i4OuterAtomFinite q.1 q.2 (y / (1 + 2 * y)) (e.value y) (s.value y)
  change i4ExactP1WeightedSum y g (i4ExactP1Terms j) = _
  rw [i4_exact_p1_normalize_weighted_sum hy j g
    (i4_exact_p1_coefficient_lists_equal_sound hu), ← i4_exact_p1_prune_value]
  have H := i4_exact_p1_group_list_sound hy hs h
  rw [i4_exact_chunks_flatten] at H
  exact H

end QED.ThreeLoopE

end
