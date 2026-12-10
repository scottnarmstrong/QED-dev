/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4OuterExactP1Chunks
public import QED.ThreeLoopE.SetEMastersI4OuterSectorGPL

/-!
# Set (e), master I₄: combining repeated weighted atoms

Collecting coefficients before evaluating the primitives computes the
finite part of each distinct weighted atom once per endpoint.
-/

@[expose] public section

namespace QED.ThreeLoopE

deriving instance DecidableEq for I4OuterArg
deriving instance DecidableEq for I4OuterWeight
deriving instance DecidableEq for I4OuterAtom

/-- Add an atom to the list, adding its coefficient if the atom is already present. -/
def i4ExactP1InsertAtom (q : I4ExactP1Term) : List I4ExactP1Term → List I4ExactP1Term
  | [] => [q]
  | p :: u =>
    if q.2 = p.2 then (.add q.1 p.1, q.2) :: u else p :: i4ExactP1InsertAtom q u

/-- Add the coefficients of repeated weighted atoms. -/
def i4ExactP1CombineAtoms : List I4ExactP1Term → List I4ExactP1Term
  | [] => []
  | q :: u => i4ExactP1InsertAtom q (i4ExactP1CombineAtoms u)

/-- Sum weighted atoms with the indicated interpretation of their transcendental factors. -/
noncomputable def i4ExactP1WeightedSum (y : ℝ) (g : I4OuterWeight × I4OuterAtom → ℝ)
    (u : List I4ExactP1Term) : ℝ :=
  (u.map fun q => q.1.value y * g q.2).sum

private theorem i4_exact_p1_insert_atom_value (y : ℝ) (g : I4OuterWeight × I4OuterAtom → ℝ)
    (q : I4ExactP1Term) (u : List I4ExactP1Term) :
    i4ExactP1WeightedSum y g (i4ExactP1InsertAtom q u) =
      q.1.value y * g q.2 + i4ExactP1WeightedSum y g u := by
  induction u with
  | nil => simp [i4ExactP1InsertAtom, i4ExactP1WeightedSum]
  | cons p u ih =>
    by_cases h : q.2 = p.2
    · rw [i4ExactP1InsertAtom, ite_eq_left h]
      simp only [i4ExactP1WeightedSum,
        List.map_cons, List.sum_cons, I4ExactFiniteValue.value, h, add_mul, add_assoc]
    · simp only [i4ExactP1InsertAtom, ite_eq_right h, i4ExactP1WeightedSum,
        List.map_cons, List.sum_cons] at ih ⊢
      rw [ih, add_left_comm]

theorem i4_exact_p1_combine_atoms_value (y : ℝ) (g : I4OuterWeight × I4OuterAtom → ℝ)
    (u : List I4ExactP1Term) :
    i4ExactP1WeightedSum y g (i4ExactP1CombineAtoms u) = i4ExactP1WeightedSum y g u := by
  induction u with
  | nil => rfl
  | cons q u ih =>
    rw [i4ExactP1CombineAtoms, i4_exact_p1_insert_atom_value, ih]
    rfl

/-- A coefficient replacement check keeps the weighted atom fixed. -/
def i4ExactP1CoefficientEqual (q p : I4ExactP1Term) : Bool :=
  if q.2 = p.2 then i4ExactFiniteEqual i4ExactP1FastResolve i4ExactP1Common q.1 p.1 else false

theorem i4_exact_p1_coefficient_list_value {y : ℝ} (hy : 0 < y)
    (g : I4OuterWeight × I4OuterAtom → ℝ) {u v : List I4ExactP1Term}
    (h : List.Forall₂ (fun q p => i4ExactP1CoefficientEqual q p = true) u v) :
    i4ExactP1WeightedSum y g u = i4ExactP1WeightedSum y g v := by
  induction h with
  | nil => rfl
  | @cons q p _ _ h _ ih =>
    unfold i4ExactP1CoefficientEqual at h
    split at h
    next ht =>
      simp only [i4ExactP1WeightedSum, List.map_cons, List.sum_cons] at ih ⊢
      rw [i4_exact_p1_equal_sound hy h, ht, ih]
    next => contradiction

theorem i4_exact_p1_normalize_weighted_sum {y : ℝ} (hy : 0 < y) (j : I4OuterSector)
    (g : I4OuterWeight × I4OuterAtom → ℝ) {v : List I4ExactP1Term}
    (h : List.Forall₂ (fun q p => i4ExactP1CoefficientEqual q p = true)
      (i4ExactP1CombineAtoms (i4ExactP1Terms j)) v) :
    i4ExactP1WeightedSum y g (i4ExactP1Terms j) = i4ExactP1WeightedSum y g v := by
  rw [← i4_exact_p1_combine_atoms_value]
  exact i4_exact_p1_coefficient_list_value hy g h

/-- Check each coefficient replacement and the length of the list. -/
def i4ExactP1CoefficientListsEqual : List I4ExactP1Term → List I4ExactP1Term → Bool
  | [], [] => true
  | q :: u, p :: v => i4ExactP1CoefficientEqual q p && i4ExactP1CoefficientListsEqual u v
  | _, _ => false

theorem i4_exact_p1_coefficient_lists_equal_sound {u v : List I4ExactP1Term}
    (h : i4ExactP1CoefficientListsEqual u v = true) :
    List.Forall₂ (fun q p => i4ExactP1CoefficientEqual q p = true) u v := by
  induction u generalizing v with
  | nil => cases v with
    | nil => exact List.Forall₂.nil
    | cons => exact False.elim (Bool.noConfusion h)
  | cons q u ih => cases v with
    | nil => exact False.elim (Bool.noConfusion h)
    | cons p v =>
      simp only [i4ExactP1CoefficientListsEqual, Bool.and_eq_true] at h
      obtain ⟨hp, hv⟩ := h
      exact List.Forall₂.cons hp (ih hv)

end QED.ThreeLoopE

end
