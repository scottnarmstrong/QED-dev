/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4OuterExactP1Prune

/-!
# Set (e), master I₄: endpoint groups with prescribed lengths

Some atoms have larger finite-part expressions than others. The
group lengths can vary while the final sum still covers each atom
of the original primitive exactly once.
-/

@[expose] public section

open Polynomial

namespace QED.ThreeLoopE

/-- Split by prescribed consecutive lengths and keep the remaining terms together. -/
def i4ExactChunksBy {α : Type*} : List ℕ → List α → List (List α)
  | [], u => [u]
  | n :: ns, u => u.take n :: i4ExactChunksBy ns (u.drop n)

theorem i4_exact_chunks_by_flatten {α : Type*} (ns : List ℕ) (u : List α) :
    (i4ExactChunksBy ns u).flatten = u := by
  induction ns generalizing u with
  | nil => simp [i4ExactChunksBy]
  | cons n ns ih =>
    simp only [i4ExactChunksBy, List.flatten_cons, ih, List.take_append_drop]

theorem i4_exact_p1_combined_endpoint_by {y : ℝ} (hy : 0 < y) (j : I4OuterSector)
    {e s : I4ExactRational} (hs : s.value y = 1 ∨ s.value y = -1)
    {u : List I4ExactP1Term}
    (hu : i4ExactP1CoefficientListsEqual (i4ExactP1CombineAtoms (i4ExactP1Terms j)) u = true)
    {F : List I4ExactFiniteValue} {ns : List ℕ}
    (h : List.Forall₂ (fun v A => i4ExactP1CheckGroup e s v A = true)
      (i4ExactChunksBy ns (i4ExactP1Prune u)) F) :
    (i4P1OuterPrimPolynomial j (y / (1 + 2 * y)) (e.value y) (s.value y)).coeff 0 =
      (i4ExactFiniteListSum F).value y := by
  rw [i4_p1_outer_prim_finite _ _ _ _ hs, ← i4_exact_p1_terms_sound hy, List.map_map]
  let g := fun q : I4OuterWeight × I4OuterAtom =>
    i4OuterAtomFinite q.1 q.2 (y / (1 + 2 * y)) (e.value y) (s.value y)
  change i4ExactP1WeightedSum y g (i4ExactP1Terms j) = _
  rw [i4_exact_p1_normalize_weighted_sum hy j g
    (i4_exact_p1_coefficient_lists_equal_sound hu), ← i4_exact_p1_prune_value]
  have H := i4_exact_p1_group_list_sound hy hs h
  rw [i4_exact_chunks_by_flatten] at H
  exact H

end QED.ThreeLoopE

end
