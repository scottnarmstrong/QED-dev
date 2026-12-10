/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4OuterExactP1ChunkSizes
public import QED.ThreeLoopE.SetEMastersI4OuterExactP1FactorCheck

/-!
# Set (e), master I₄: assembling factored and ordinary endpoint certificates

The two polynomial checkers establish the same real equality on
each group. The result is independent of the chosen checker and
of the sizes of the consecutive groups.
-/

@[expose] public section

open Polynomial

namespace QED.ThreeLoopE

private theorem i4_exact_p1_factor_group_list_sound {y : ℝ} (hy : 0 < y)
    {e s : I4ExactRational} (hs : s.value y = 1 ∨ s.value y = -1)
    {U : List (List I4ExactP1Term)} {F : List I4ExactFiniteValue}
    (h : List.Forall₂ (fun u A => i4ExactP1CheckGroup e s u A = true ∨
      i4ExactP1CheckFactorGroup e s u A = true) U F) :
    (U.flatten.map fun q => q.1.value y *
      i4OuterAtomFinite q.2.1 q.2.2 (y / (1 + 2 * y)) (e.value y) (s.value y)).sum =
      (i4ExactFiniteListSum F).value y := by
  induction h with
  | nil => simp [i4ExactFiniteListSum]
  | cons h _ ih =>
    rw [List.flatten_cons, List.map_append, List.sum_append, ih]
    rcases h with h | h
    · rw [i4_exact_p1_group_sound hy hs h]
      rfl
    · rw [i4_exact_p1_factor_group_sound hy hs h]
      rfl

theorem i4_exact_p1_combined_factor_endpoint {y : ℝ} (hy : 0 < y) (j : I4OuterSector)
    {e s : I4ExactRational} (hs : s.value y = 1 ∨ s.value y = -1)
    {u : List I4ExactP1Term}
    (hu : i4ExactP1CoefficientListsEqual (i4ExactP1CombineAtoms (i4ExactP1Terms j)) u = true)
    {F : List I4ExactFiniteValue} {ns : List ℕ}
    (h : List.Forall₂ (fun v A => i4ExactP1CheckGroup e s v A = true ∨
      i4ExactP1CheckFactorGroup e s v A = true)
      (i4ExactChunksBy ns (i4ExactP1Prune u)) F) :
    (i4P1OuterPrimPolynomial j (y / (1 + 2 * y)) (e.value y) (s.value y)).coeff 0 =
      (i4ExactFiniteListSum F).value y := by
  rw [i4_p1_outer_prim_finite _ _ _ _ hs, ← i4_exact_p1_terms_sound hy, List.map_map]
  let g := fun q : I4OuterWeight × I4OuterAtom =>
    i4OuterAtomFinite q.1 q.2 (y / (1 + 2 * y)) (e.value y) (s.value y)
  change i4ExactP1WeightedSum y g (i4ExactP1Terms j) = _
  rw [i4_exact_p1_normalize_weighted_sum hy j g
    (i4_exact_p1_coefficient_lists_equal_sound hu), ← i4_exact_p1_prune_value]
  have H := i4_exact_p1_factor_group_list_sound hy hs h
  rw [i4_exact_chunks_by_flatten] at H
  exact H

end QED.ThreeLoopE

end
