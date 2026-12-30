/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.OtherFive.JointData
public import QED.FourLoop.GroupV.OtherFive.ThreeShare
public import QED.FourLoop.GroupV.SetThree.Number

/-!
# The group V coefficient from the 40 diagrams and one sum of 478

The centre for the remaining diagrams comes from a single row.
The statements are conditional until the data have been supplied.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.OtherFive

open QED.FourLoop.GroupV.SetThree (setThreeNumber)

/-- Keep the two centres exact, including all digits of the set 3 centre. -/
def groupVNumber (v : ℚ) : ℚ := setThreeNumber + v

/-- The final statement needs just the sharper set 3 bound and the one
inequality for the sum of the other five limits. -/
theorem groupV_of_sum {v : ℚ}
    (three : ∀ x : ℝ, IsSetThreeFamilyCoefficient x →
      |x - (setThreeNumber : ℝ)| ≤ 2 / 10 ^ 51)
    (rest : |fiveLimits - v| ≤ 8 / 10 ^ 51) :
    (∃ A : ℝ, IsGroupVCoefficient A) ∧
      ∀ A : ℝ, IsGroupVCoefficient A → |A - (groupVNumber v : ℝ)| ≤ 1 / 10 ^ 50 :=
  near_of_one_sum three rest

/-- The one inequality follows from the joint certificates. The set 3
path tables supply its sharp error on the same centre. -/
theorem groupV_near {v : ℚ} (three : OtherFive.JointBudget.Tables)
    (rest : Data v (8 / 10 ^ 51)) :
    (∃ A : ℝ, IsGroupVCoefficient A) ∧
      ∀ A : ℝ, IsGroupVCoefficient A → |A - (groupVNumber v : ℝ)| ≤ 1 / 10 ^ 50 :=
  groupV_of_sum (fun _ => OtherFive.JointBudget.coefficient_near three)
    (by simpa only [Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat] using rest.near)

/-- For publication one may round the centre if the checked error leaves room. -/
theorem groupV_rounded {v ε result : ℚ} (three : OtherFive.JointBudget.Tables)
    (rest : Data v ε)
    (rounding : 2 / 10 ^ 51 + ε + |groupVNumber v - result| ≤ 1 / 10 ^ 50) :
    (∃ A : ℝ, IsGroupVCoefficient A) ∧
      ∀ A : ℝ, IsGroupVCoefficient A → |A - result| ≤ 1 / 10 ^ 50 := by
  refine near_of_limits (v₃ := setThreeNumber) (ε₃ := 2 / 10 ^ 51) ?_ rest.near rounding
  push_cast
  exact fun _ => OtherFive.JointBudget.coefficient_near three

end QED.FourLoop.GroupV.OtherFive
