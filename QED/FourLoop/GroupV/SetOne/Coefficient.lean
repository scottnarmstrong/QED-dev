/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SetOneFamily
public import QED.FourLoop.GroupV.SetOneTerms
public import QED.FourLoop.GroupV.SetValue
import QED.FourLoop.GroupV.SelectedGraphs

/-!
# The coefficient of set 1 from its data

The data is `ValueData Word.setOneTerms v ε`: the stored sum of the traces of the 150 terms of set
1, tables of relations, tables of the path, and the numerical part. It is a hypothesis here. No such
data is constructed in this file, and no number is claimed.
-/

public section

namespace QED.FourLoop.GroupV.SetOne

/-- **The coefficient of set 1 near a number `v`**, from its data: the coefficient exists, and its
distance from `v` is at most `ε`. -/
theorem exists_and_near_of_data {v ε : ℚ} (D : ValueData Word.setOneTerms v ε) :
    (∃ A : ℝ, IsSetOneFamilyCoefficient A) ∧
      ∀ A : ℝ, IsSetOneFamilyCoefficient A → |A - v| ≤ ε := by
  simp only [isSetOneFamilyCoefficient_iff_integral]
  exact D.exists_and_near_integral Word.setOneTerms_representSet

end QED.FourLoop.GroupV.SetOne
