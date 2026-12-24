/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Merging the sorted parts of a list

`joinK` merges lists by a key. Its result is a permutation of the join of the lists
(`joinK_perm`), for every key, so the kernel can compare a sorted literal with the join of its
parts.
-/

@[expose] public section

namespace QED.ThreeLoopE.SetEGauss

variable {β : Type}

/-- Merge two lists by the first component. -/
noncomputable def mrgK : List (ℕ × β) → List (ℕ × β) → List (ℕ × β) :=
  List.rec (fun r => r) fun a l ih r =>
    List.rec (a :: l) (fun b r' ih' => bif Nat.ble a.1 b.1 then a :: ih (b :: r') else b :: ih') r

theorem mrgK_perm (l r : List (ℕ × β)) : (mrgK l r).Perm (l ++ r) := by
  induction l generalizing r with
  | nil => exact .refl _
  | cons a l ih =>
    induction r with
    | nil => rw [List.append_nil]; exact .refl _
    | cons b r ih' =>
      have h : mrgK (a :: l) (b :: r) =
          bif Nat.ble a.1 b.1 then a :: mrgK l (b :: r) else b :: mrgK (a :: l) r := rfl
      rw [h]
      cases Nat.ble a.1 b.1
      · exact (ih'.cons b).trans List.perm_middle.symm
      · exact (ih _).cons a

/-- Merge neighbours. -/
noncomputable def prsK : List (List (ℕ × β)) → List (List (ℕ × β))
  | a :: b :: s => mrgK a b :: prsK s
  | s => s

theorem prsK_perm : ∀ s : List (List (ℕ × β)), (prsK s).flatten.Perm s.flatten
  | [] => .refl _
  | [_] => .refl _
  | a :: b :: s => by
    rw [prsK, List.flatten_cons, List.flatten_cons, List.flatten_cons, ← List.append_assoc]
    exact (mrgK_perm a b).append (prsK_perm s)

/-- Merge all lists, in `n` rounds. -/
noncomputable def joinK : ℕ → List (List (ℕ × β)) → List (ℕ × β)
  | 0, s => s.flatten
  | n + 1, s => joinK n (prsK s)

theorem joinK_perm : ∀ (n : ℕ) (s : List (List (ℕ × β))), (joinK n s).Perm s.flatten
  | 0, _ => .refl _
  | n + 1, s => (joinK_perm n _).trans (prsK_perm s)

/-- The join of the parts `s`, sorted by the key `f`. -/
noncomputable def sortK {γ : Type} (f : γ → ℕ) (n : ℕ) (s : List (List γ)) : List γ :=
  (joinK n (s.map fun l => l.map fun a => (f a, a))).map Prod.snd

theorem sortK_perm {γ : Type} (f : γ → ℕ) (n : ℕ) (s : List (List γ)) :
    (sortK f n s).Perm s.flatten := by
  refine ((joinK_perm n _).map Prod.snd).trans (.of_eq ?_)
  rw [List.map_flatten, List.map_map]
  congr 1
  conv_rhs => rw [← List.map_id s]
  refine List.map_congr_left fun l _ => ?_
  simp [Function.comp_def]

end QED.ThreeLoopE.SetEGauss
