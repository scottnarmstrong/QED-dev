/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4OuterExactP1Common
public import QED.ThreeLoopE.SetEMastersI4OuterExactRaySum

/-!
# Set (e), master I₄: checking endpoint coefficients in bounded lists

Each comparison covers a consecutive group of weighted atoms.
Concatenating the groups recovers the original primitive, so the
sum of the scalar certificates has the same endpoint value.
-/

@[expose] public section

open Polynomial

namespace QED.ThreeLoopE

variable {α : Type*}

/-- Consecutive groups of the prescribed size, leaving the last group intact. -/
def i4ExactChunks (size : ℕ) : ℕ → List α → List (List α)
  | 0, u => [u]
  | k + 1, u => u.take size :: i4ExactChunks size k (u.drop size)

theorem i4_exact_chunks_flatten (size k : ℕ) (u : List α) :
    (i4ExactChunks size k u).flatten = u := by
  induction k generalizing u with
  | zero => simp [i4ExactChunks]
  | succ k ih =>
    simp only [i4ExactChunks, List.flatten_cons, ih, List.take_append_drop]

/-- Checked finite value of one weighted atom. -/
def i4ExactP1TermValue (e s : I4ExactRational) (q : I4ExactP1Term) :
    Option I4ExactFiniteValue :=
  (i4ExactAtomValue q.2.1 q.2.2 e s).map (.mul q.1)

/-- Check one group against its collected finite expression. -/
def i4ExactP1CheckGroup (e s : I4ExactRational) (u : List I4ExactP1Term)
    (F : I4ExactFiniteValue) : Bool :=
  match i4ExactSum (i4ExactP1TermValue e s) u with
  | some A => i4ExactFiniteEqual i4ExactP1FastResolve i4ExactP1Common A F
  | none => false

private theorem i4_exact_p1_term_value_sound {y : ℝ} (hy : 0 < y)
    {e s : I4ExactRational} (hs : s.value y = 1 ∨ s.value y = -1)
    (q : I4ExactP1Term) (F : I4ExactFiniteValue)
    (h : i4ExactP1TermValue e s q = some F) :
    q.1.value y * i4OuterAtomFinite q.2.1 q.2.2 (y / (1 + 2 * y)) (e.value y) (s.value y) =
      F.value y := by
  obtain ⟨A, hA, hF⟩ := Option.map_eq_some_iff.mp h
  rw [← hF]
  simp only [I4ExactFiniteValue.value, i4_exact_atom_value_sound hy hs hA]

theorem i4_exact_p1_group_sound {y : ℝ} (hy : 0 < y) {e s : I4ExactRational}
    (hs : s.value y = 1 ∨ s.value y = -1) {u : List I4ExactP1Term}
    {F : I4ExactFiniteValue} (h : i4ExactP1CheckGroup e s u F = true) :
    (u.map fun q => q.1.value y *
      i4OuterAtomFinite q.2.1 q.2.2 (y / (1 + 2 * y)) (e.value y) (s.value y)).sum =
      F.value y := by
  unfold i4ExactP1CheckGroup at h
  split at h
  next A hA =>
    exact (i4_exact_sum_sound (i4_exact_p1_term_value_sound hy hs) hA).trans
      (i4_exact_p1_equal_sound hy h)
  next => contradiction

theorem i4_exact_p1_group_list_sound {y : ℝ} (hy : 0 < y) {e s : I4ExactRational}
    (hs : s.value y = 1 ∨ s.value y = -1) {U : List (List I4ExactP1Term)}
    {F : List I4ExactFiniteValue}
    (h : List.Forall₂ (fun u A => i4ExactP1CheckGroup e s u A = true) U F) :
    (U.flatten.map fun q => q.1.value y *
      i4OuterAtomFinite q.2.1 q.2.2 (y / (1 + 2 * y)) (e.value y) (s.value y)).sum =
      (i4ExactFiniteListSum F).value y := by
  induction h with
  | nil => simp [i4ExactFiniteListSum]
  | cons h _ ih =>
    rw [List.flatten_cons, List.map_append, List.sum_append, i4_exact_p1_group_sound hy hs h, ih]
    rfl

theorem i4_exact_p1_endpoint_group_list_sound {y : ℝ} (hy : 0 < y) (j : I4OuterSector)
    {e s : I4ExactRational} (hs : s.value y = 1 ∨ s.value y = -1)
    {F : List I4ExactFiniteValue} {size count : ℕ}
    (h : List.Forall₂ (fun u A => i4ExactP1CheckGroup e s u A = true)
      (i4ExactChunks size count (i4ExactP1Terms j)) F) :
    (i4P1OuterPrimPolynomial j (y / (1 + 2 * y)) (e.value y) (s.value y)).coeff 0 =
      (i4ExactFiniteListSum F).value y := by
  rw [i4_p1_outer_prim_finite _ _ _ _ hs, ← i4_exact_p1_terms_sound hy, List.map_map]
  have H := i4_exact_p1_group_list_sound hy hs h
  rw [i4_exact_chunks_flatten] at H
  exact H

end QED.ThreeLoopE

end
