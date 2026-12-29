/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Path.ChosenEntries

/-!
# Sums over the chosen items of a tree

A sum over chosen items is at most the sum over all items. If the two agree for `f`, then every
other sum over the same choice agrees too, as long as its terms vanish where `f` vanishes.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.Path

/-- The items of a tree, in front of a list. -/
theorem ItemTree.toList_eq {α : Type} (T : ItemTree α) (k : List α) :
    T.toList k = T.toList [] ++ k := by
  induction T generalizing k with
  | leaf a => rfl
  | node l r hl hr =>
    change l.toList (r.toList k) = l.toList (r.toList []) ++ k
    rw [hl, hr, hl (r.toList []), List.append_assoc]

/-- A sum over all items of a tree with two halves. -/
private theorem sum_node {α : Type} (f : α → ℕ) (l r : ItemTree α) :
    (((ItemTree.node l r).toList []).map f).sum =
      ((l.toList []).map f).sum + ((r.toList []).map f).sum := by
  change ((l.toList (r.toList [])).map f).sum = _
  rw [ItemTree.toList_eq, List.map_append, List.sum_append]

/-- The choice of all items. -/
theorem chosenSum_all {α : Type} (f : α → ℕ) (T : ItemTree α) :
    chosenSum f T .all = ((T.toList []).map f).sum := by
  induction T with
  | leaf a => exact (Nat.add_zero (f a)).symm
  | node l r hl hr => rw [sum_node, ← hl, ← hr]; rfl

/-- A sum over chosen items is at most the sum over all items. -/
theorem chosenSum_le {α : Type} (f : α → ℕ) (T : ItemTree α) (c : Choice) :
    chosenSum f T c ≤ ((T.toList []).map f).sum := by
  induction T generalizing c with
  | leaf a =>
    cases c
    case all => exact le_of_eq (chosenSum_all f (.leaf a))
    all_goals exact Nat.zero_le _
  | node l r hl hr =>
    rw [sum_node]
    cases c with
    | none => exact Nat.zero_le _
    | all => exact Nat.add_le_add (hl .all) (hr .all)
    | left c => exact (hl c).trans (Nat.le_add_right _ _)
    | right c => exact (hr c).trans (Nat.le_add_left _ _)
    | both a b => exact Nat.add_le_add (hl a) (hr b)

/-- If all terms of a sum of natural numbers vanish for `f`, then they vanish for `h`. -/
private theorem sum_eq_zero_of {α : Type} {f h : α → ℕ} (hf : ∀ a, f a = 0 → h a = 0)
    {l : List α} (hl : (l.map f).sum = 0) : (l.map h).sum = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, Nat.add_eq_zero_iff] at hl ⊢
    exact ⟨hf a hl.1, ih hl.2⟩

/-- **A choice that is complete for `f` is complete for every `h` that vanishes where `f` does.** -/
theorem chosenSum_eq_of_count {α : Type} {f h : α → ℕ} {T : ItemTree α} {c : Choice}
    (hf : ∀ a, f a = 0 → h a = 0) (hc : chosenSum f T c = ((T.toList []).map f).sum) :
    chosenSum h T c = ((T.toList []).map h).sum := by
  induction T generalizing c with
  | leaf a =>
    cases c
    case all => exact chosenSum_all h (.leaf a)
    all_goals exact (sum_eq_zero_of hf hc.symm).symm
  | node l r hl hr =>
    rw [sum_node] at hc ⊢
    cases c with
    | none =>
      replace hc : 0 = _ := hc
      rw [sum_eq_zero_of hf (l := l.toList []) (by omega),
        sum_eq_zero_of hf (l := r.toList []) (by omega)]
      rfl
    | all => exact congrArg₂ _ (chosenSum_all h l) (chosenSum_all h r)
    | left c =>
      have h1 := chosenSum_le f l c
      replace hc : chosenSum f l c = _ := hc
      rw [sum_eq_zero_of hf (l := r.toList []) (by omega)]
      exact hl (by omega)
    | right c =>
      have h1 := chosenSum_le f r c
      replace hc : chosenSum f r c = _ := hc
      rw [sum_eq_zero_of hf (l := l.toList []) (by omega), Nat.zero_add]
      exact hr (by omega)
    | both a b =>
      have h1 := chosenSum_le f l a
      have h2 := chosenSum_le f r b
      replace hc : chosenSum f l a + chosenSum f r b = _ := hc
      exact congrArg₂ _ (hl (by omega)) (hr (by omega))

end QED.FourLoop.GroupV.Path

end
