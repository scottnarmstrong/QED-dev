/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.RemainingSets
public import QED.FourLoop.GroupV.SetFiveTerms
public import QED.FourLoop.GroupV.SetFourTerms
public import QED.FourLoop.GroupV.SetSixTerms
public import QED.FourLoop.GroupV.SetTwoTerms
public import QED.FourLoop.GroupV.SetValue

/-!
# The coefficient of the sets 2, 4, 5 and 6 together from one collection of data

The data is `ValueData remainingTerms v ε`: one stored target for the terms of the four sets
together, tables of relations, tables of the path, and the numerical part. It is a hypothesis here.
No such data is constructed in this file, and no number is claimed.

The other way is one collection of data for each of the four sets, with
`ValueData.exists_and_near_integral` for the regulated integral of the set and
`IsRemainingSetsCoefficient.near_of_sets` for the sum.
-/

public section

open Finset

namespace QED.FourLoop.GroupV

/-- The terms of the sets 2, 4, 5 and 6 on the seventeen hosts. -/
@[expose] def remainingTerms : List (Fin 17 × Word.ReadingTerm) :=
  Word.setTwoTerms ++ Word.setFourTerms ++ Word.setFiveTerms ++ Word.setSixTerms

/-- **The coefficient of the sets 2, 4, 5 and 6 together near a number `v`**, from one collection of
data for the four sets: the coefficient exists, and its distance from `v` is at most `ε`. -/
theorem exists_and_near_remainingSets {v ε : ℚ} (D : ValueData remainingTerms v ε) :
    (∃ A : ℝ, IsRemainingSetsCoefficient A) ∧
      ∀ A : ℝ, IsRemainingSetsCoefficient A → |A - v| ≤ ε := by
  refine D.exists_and_near (S := remainingSets)
    (fun A hA => isRemainingSetsCoefficient_of_integrals hA) (fun _ _ h h' => h.unique h')
    (T := ![[], Word.setTwoTerms, [], Word.setFourTerms, Word.setFiveTerms, Word.setSixTerms])
    (fun s hs => ?_) ?_
  · simp only [remainingSets, mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact Word.setTwoTerms_representSet
    · exact Word.setFourTerms_representSet
    · exact Word.setFiveTerms_representSet
    · exact Word.setSixTerms_representSet
  · rw [remainingSets, sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
      sum_singleton, remainingTerms, ← Multiset.coe_add, ← Multiset.coe_add, ← Multiset.coe_add,
      add_assoc, add_assoc]
    rfl

end QED.FourLoop.GroupV
