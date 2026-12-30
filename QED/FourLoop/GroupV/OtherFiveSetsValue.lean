/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.OtherFiveSets
public import QED.FourLoop.GroupV.RemainingSetsValue
public import QED.FourLoop.GroupV.SetOneTerms

/-!
# The coefficient of the sets 1, 2, 4, 5 and 6 together from one collection of data

The data is `ValueData otherFiveTerms v ε`: one stored target for the terms of the five sets
together, tables of relations, tables of the path, and the numerical part. It is a hypothesis here.
No such data is constructed in this file, and no number is claimed.

The first order `-N` of the tables is a part of the data. `Relations.Stored.Table.Good.limit` gives
the field `tables` for every `N` and every way to store the digits.
-/

public section

open Finset

namespace QED.FourLoop.GroupV

/-- The terms of the sets 1, 2, 4, 5 and 6 on the seventeen hosts. -/
@[expose] def otherFiveTerms : List (Fin 17 × Word.ReadingTerm) :=
  Word.setOneTerms ++ remainingTerms

/-- **The coefficient of the sets 1, 2, 4, 5 and 6 together near a number `v`**, from one collection
of data for the five sets: the coefficient exists, and its distance from `v` is at most `ε`. -/
theorem exists_and_near_otherFiveSets {v ε : ℚ} (D : ValueData otherFiveTerms v ε) :
    (∃ A : ℝ, IsOtherFiveSetsCoefficient A) ∧
      ∀ A : ℝ, IsOtherFiveSetsCoefficient A → |A - v| ≤ ε := by
  refine D.exists_and_near (S := otherFiveSets)
    (fun A hA => isOtherFiveSetsCoefficient_of_integrals hA) (fun _ _ h h' => h.unique h')
    (T := ![Word.setOneTerms, Word.setTwoTerms, [], Word.setFourTerms, Word.setFiveTerms,
      Word.setSixTerms]) (fun s hs => ?_) ?_
  · simp only [otherFiveSets, mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · exact Word.setOneTerms_representSet
    · exact Word.setTwoTerms_representSet
    · exact Word.setFourTerms_representSet
    · exact Word.setFiveTerms_representSet
    · exact Word.setSixTerms_representSet
  · rw [otherFiveSets, sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
      sum_insert (by decide), sum_singleton, otherFiveTerms, remainingTerms, ← Multiset.coe_add,
      ← Multiset.coe_add, ← Multiset.coe_add, ← Multiset.coe_add, add_assoc, add_assoc]
    rfl

end QED.FourLoop.GroupV
