/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Rat.Cast.CharZero

/-!
# Collection of rational weighted terms

Sorting leaves a weighted sum unchanged. Terms with equal keys can
then be added and zero weights removed. The collection procedure is
computable and its correctness is independent of the key order.
-/

public section

namespace QED.ThreeLoopD

/-- Prepend an entry to a collected list, adding the weight of an equal first key. -/
@[expose] def i5C2CollectHead {α : Type} [DecidableEq α] (p : ℚ × α) :
    List (ℚ × α) → List (ℚ × α)
  | [] => if p.1 = 0 then [] else [p]
  | q :: L =>
    if p.2 = q.2 then
      if p.1 + q.1 = 0 then L else (p.1 + q.1, p.2) :: L
    else if p.1 = 0 then q :: L else p :: q :: L

/-- Insert an item by its numeric key using structural recursion. -/
@[expose] def i5C2OrderInsert {α : Type} (key : α → ℕ) (p : α) : List α → List α
  | [] => [p]
  | q :: L => if key p ≤ key q then p :: q :: L else q :: i5C2OrderInsert key p L

/-- Sort a finite list using key insertion. -/
@[expose] def i5C2OrderSort {α : Type} (key : α → ℕ) (L : List α) : List α :=
  L.foldr (i5C2OrderInsert key) []

private theorem i5C2_orderInsert_perm {α : Type} (key : α → ℕ) (p : α) (L : List α) :
    List.Perm (i5C2OrderInsert key p L) (p :: L) := by
  induction L with
  | nil => exact List.Perm.refl _
  | cons q L ih =>
    simp only [i5C2OrderInsert]
    split
    · exact List.Perm.refl _
    · exact (ih.cons q).trans (List.Perm.swap p q L)

theorem i5C2_orderSort_perm {α : Type} (key : α → ℕ) (L : List α) :
    List.Perm (i5C2OrderSort key L) L := by
  induction L with
  | nil => exact List.Perm.refl _
  | cons p L ih =>
    exact (i5C2_orderInsert_perm key p (i5C2OrderSort key L)).trans (ih.cons p)

/-- Sort by a numeric key and collect adjacent equal keys. -/
@[expose] def i5C2Normalize {α : Type} [DecidableEq α] (key : α → ℕ)
    (L : List (ℚ × α)) : List (ℚ × α) :=
  (i5C2OrderSort (fun p => key p.2) L).foldr i5C2CollectHead []

/-- Specialization of a rational weighted sum. -/
@[expose] noncomputable def i5C2EvalSum {α : Type} (F : α → ℂ)
    (L : List (ℚ × α)) : ℂ :=
  (L.map fun p => (p.1 : ℂ) * F p.2).sum

theorem i5C2_evalSum_append {α : Type} (F : α → ℂ) (L M : List (ℚ × α)) :
    i5C2EvalSum F (L ++ M) = i5C2EvalSum F L + i5C2EvalSum F M := by
  simp only [i5C2EvalSum, List.map_append, List.sum_append]

private theorem i5C2_evalSum_collectHead {α : Type} [DecidableEq α]
    (F : α → ℂ) (p : ℚ × α) (L : List (ℚ × α)) :
    i5C2EvalSum F (i5C2CollectHead p L) = (p.1 : ℂ) * F p.2 + i5C2EvalSum F L := by
  cases L with
  | nil =>
    simp only [i5C2CollectHead]
    split <;> simp_all [i5C2EvalSum]
  | cons q L =>
    simp only [i5C2CollectHead]
    split
    · rename_i h
      by_cases hz : p.1 + q.1 = 0
      · have he := congrArg (fun c : ℚ => (c : ℂ)) hz
        push_cast at he
        simp only [hz, ite_eq_left, i5C2EvalSum, List.map_cons, List.sum_cons, ← h]
        rw [← add_assoc, ← add_mul, he, zero_mul, zero_add]
      · simp only [hz, ite_false, i5C2EvalSum, List.map_cons, List.sum_cons,
          Rat.cast_add, ← h, add_mul, add_assoc]
    · rename_i h
      by_cases hz : p.1 = 0 <;> simp [hz, i5C2EvalSum]

private theorem i5C2_evalSum_foldr_collect {α : Type} [DecidableEq α]
    (F : α → ℂ) (L : List (ℚ × α)) :
    i5C2EvalSum F (L.foldr i5C2CollectHead []) = i5C2EvalSum F L := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    rw [List.foldr_cons, i5C2_evalSum_collectHead, ih]
    rfl

theorem i5C2_evalSum_normalize {α : Type} [DecidableEq α]
    (F : α → ℂ) (key : α → ℕ) (L : List (ℚ × α)) :
    i5C2EvalSum F (i5C2Normalize key L) = i5C2EvalSum F L := by
  rw [i5C2Normalize, i5C2_evalSum_foldr_collect]
  exact ((i5C2_orderSort_perm _ L).map (fun p => (p.1 : ℂ) * F p.2)).sum_eq

end QED.ThreeLoopD
