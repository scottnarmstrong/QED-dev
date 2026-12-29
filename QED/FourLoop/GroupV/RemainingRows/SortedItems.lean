/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.RemainingRows.FinalTest

/-!
# Items sorted by their labels

The test `sumsVanish` needs a list of items in which equal labels are neighbours. The exceptions of
a table come in several blocks, each with increasing labels. `sortItems` divides a list into such
runs and merges them in pairs. No property of the order is proved, because none is needed: the sums
over the items stay the same for every list (`itemSum_sortItems`), and with a wrong order the test
fails.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.RemainingRows

/-- The label of `p` is not after the first label of the list. -/
def fitsBefore (p : Item) (l : List Item) : Bool := List.rec true (fun q _ _ => Nat.ble p.1 q.1) l

/-- The runs with increasing labels of a list that is given in reversed order; `run` is the present
run and `runs` are the finished ones. -/
def splitRuns (l : List Item) : List Item → List (List Item) → List (List Item) :=
  List.rec (motive := fun _ => List Item → List (List Item) → List (List Item))
    (fun run runs => run :: runs)
    (fun p _ ih run runs => bif fitsBefore p run then ih (p :: run) runs
      else ih [p] (run :: runs)) l

/-- Neighbouring lists merged. -/
def mergePairs : List (List Item) → List (List Item)
  | a :: b :: l => mergeItems a b :: mergePairs l
  | [a] => [a]
  | [] => []

/-- The lists merged in pairs, `n` times. -/
def mergeRuns : ℕ → List (List Item) → List Item
  | 0, l => l.flatten
  | n + 1, l => mergeRuns n (mergePairs l)

/-- **The items sorted by their labels**, for lists with at most `2 ^ 16` runs. -/
def sortItems (l : List Item) : List Item := mergeRuns 16 (splitRuns l.reverse [] [])

/-- The sum over the runs is the sum over the list. -/
theorem itemSum_splitRuns (y k : ℕ) (l : List Item) : ∀ (run : List Item) (runs : List (List Item)),
    itemSum y k (splitRuns l run runs).flatten =
      itemSum y k l + itemSum y k run + itemSum y k runs.flatten := by
  induction l with
  | nil => intro run runs; simp [splitRuns, itemSum_append, itemSum_nil]
  | cons p l ih =>
    intro run runs
    have h : splitRuns (p :: l) run runs = bif fitsBefore p run then splitRuns l (p :: run) runs
      else splitRuns l [p] (run :: runs) := rfl
    rw [h]
    cases fitsBefore p run with
    | true => rw [Bool.cond_true, ih, itemSum_cons, itemSum_cons]; ring
    | false =>
      rw [Bool.cond_false, ih, itemSum_cons, itemSum_cons, itemSum_nil, List.flatten_cons,
        itemSum_append]
      ring

/-- Merging neighbours does not change the sum. -/
theorem itemSum_mergePairs (y k : ℕ) :
    ∀ l : List (List Item), itemSum y k (mergePairs l).flatten = itemSum y k l.flatten
  | a :: b :: l => by
    rw [mergePairs, List.flatten_cons, itemSum_append, itemSum_mergeItems, itemSum_mergePairs y k l,
      List.flatten_cons, List.flatten_cons, itemSum_append, itemSum_append, add_assoc]
  | [_] => rfl
  | [] => rfl

/-- Merging the runs does not change the sum. -/
theorem itemSum_mergeRuns (y k : ℕ) :
    ∀ (n : ℕ) (l : List (List Item)), itemSum y k (mergeRuns n l) = itemSum y k l.flatten
  | 0, _ => rfl
  | n + 1, l => by rw [mergeRuns, itemSum_mergeRuns y k n, itemSum_mergePairs]

/-- **Sorting does not change the sums.** -/
theorem itemSum_sortItems (y k : ℕ) (l : List Item) :
    itemSum y k (sortItems l) = itemSum y k l := by
  rw [sortItems, itemSum_mergeRuns, itemSum_splitRuns, itemSum_nil, List.flatten_nil, itemSum_nil,
    add_zero, add_zero, itemSum, itemSum, List.map_reverse, List.sum_reverse]

end QED.FourLoop.GroupV.RemainingRows
