/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.RemainingRows.FinalTest
public import QED.FourLoop.GroupV.SetThree.PathFunctions

/-!
# The final integrals of set 3 as items

Each of the 123 final integrals is a combination of labels of the hosts, with a coefficient in each
order in `d - 4`. `finalItems` lists these contributions with the sign minus, for the test that
nothing remains of the target. `itemSum_finalItems` is their sum at a label.
-/

open Finset
open QED.FourLoop.GroupV.RemainingRows

@[expose] public section

namespace QED.FourLoop.GroupV.SetThree

/-- The contributions of the final integrals to the labels, with the sign minus. -/
def finalItems : List Item := (List.range 123).flatMap fun i =>
  (hostTerms (finalFunction i)).map fun u => (u.1, fun k =>
    -(finalCoefficient i ((k : ℤ) - 12) *
      ((u.2.2 : ℚ) / hostDenominator (finalFunction i))))

/-- **The sum of these items** at the label `y`: the coefficients of the final integrals times the
coefficients of `y` in them. -/
theorem itemSum_finalItems (y k : ℕ) :
    itemSum y k finalItems = -∑ i ∈ range 123,
      finalCoefficient i ((k : ℤ) - 12) * shellCoefficient (finalFunction i) y := by
  have h1 (c : ℚ) (j : ℕ) (l : List (ℕ × ℕ × ℤ)) :
      itemSum y k (l.map fun u => (u.1, fun _ => -(c * ((u.2.2 : ℚ) / hostDenominator j)))) =
        -(c * ((l.map fun u => if u.1 = y then (u.2.2 : ℚ) else 0).sum / hostDenominator j)) := by
    induction l with
    | nil => simp [itemSum]
    | cons u l ih =>
      rw [List.map_cons, itemSum_cons, ih, List.map_cons, List.sum_cons]
      split_ifs <;> ring
  have h2 : ∀ m : List ℕ, itemSum y k (m.flatMap fun i =>
      (hostTerms (finalFunction i)).map fun u => (u.1, fun k =>
        -(finalCoefficient i ((k : ℤ) - 12) *
          ((u.2.2 : ℚ) / hostDenominator (finalFunction i))))) =
      (m.map fun i => -(finalCoefficient i ((k : ℤ) - 12) *
        shellCoefficient (finalFunction i) y)).sum := by
    intro m
    induction m with
    | nil => rfl
    | cons i m ih =>
      rw [List.flatMap_cons, itemSum_append, ih, List.map_cons, List.sum_cons]
      refine congrArg (· + _) ?_
      have h3 := h1 (finalCoefficient i ((k : ℤ) - 12)) (finalFunction i)
        (hostTerms (finalFunction i))
      rw [shellCoefficient, ← h3]
      simp only [itemSum, List.map_map]
      rfl
  rw [finalItems, h2, ← sum_neg_distrib, ← List.sum_toFinset _ List.nodup_range,
    List.toFinset_range]

end QED.FourLoop.GroupV.SetThree
