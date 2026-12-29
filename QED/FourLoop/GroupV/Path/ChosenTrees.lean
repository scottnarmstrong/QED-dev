/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Path.ChosenSums

/-!
# The items of a tree, part by part

The labels and the coefficients of a large file are the items of balanced trees. The kernel compares
the items of each part of a tree with one short list. These theorems join the parts.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.Path

open QED.Algebra.RatCert.Replay

/-- The items of a tree with two halves, for a list of lists. -/
theorem ItemTree.flatten_node {α : Type} {l r : ItemTree α} {A B : List (List α)}
    (hl : l.toList [] = A.flatten) (hr : r.toList [] = B.flatten) :
    (ItemTree.node l r).toList [] = (A ++ B).flatten := by
  change l.toList (r.toList []) = _
  rw [ItemTree.toList_eq, hl, hr, List.flatten_append]

/-- The items of a tree with two halves, for the coefficients of records. -/
theorem ItemTree.rowTerms_node {l r : ItemTree (StoredValue × Label × ℕ)}
    {A B : List (StoredValue × List Label)} (hl : l.toList [] = rowTerms A)
    (hr : r.toList [] = rowTerms B) : (ItemTree.node l r).toList [] = rowTerms (A ++ B) := by
  change l.toList (r.toList []) = _
  rw [ItemTree.toList_eq, hl, hr, rowTerms, rowTerms, rowTerms, List.flatMap_append]

/-- The coefficients of no rows. -/
theorem chosenTerms_nil : (([] : List ChosenRow).map fun r => r.terms.toList []) =
    ([] : List ChosenRow).map fun r => rowTerms r.row.parts := rfl

/-- The coefficients of one more row. -/
theorem chosenTerms_cons {r : ChosenRow} {R : List ChosenRow}
    (h : r.terms.toList [] = rowTerms r.row.parts)
    (hR : (R.map fun r => r.terms.toList []) = R.map fun r => rowTerms r.row.parts) :
    ((r :: R).map fun r => r.terms.toList []) = (r :: R).map fun r => rowTerms r.row.parts :=
  congrArg₂ List.cons h hR

end QED.FourLoop.GroupV.Path

end
