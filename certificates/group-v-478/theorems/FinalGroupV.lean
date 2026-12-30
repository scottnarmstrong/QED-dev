/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Build478.FinalOtherFive
import QED.FourLoop.GroupV.OtherFive.Assembly.Coefficient

/-!
# The coefficient of all 518 diagrams of group V

The sum of the 478 diagrams and of the 40 diagrams of set 3. The centre is the sum of the two
decimal centres, and the error is the sum `8 / 10 ^ 51 + 2 / 10 ^ 51` of the two errors.
-/

public section

namespace QED.FourLoop.GroupV.OtherFive.Assembly.FinalTheorem

/-- **The coefficient of all 518 diagrams of group V to 50 decimals.** Group V has a coefficient, and
each coefficient differs from the decimal number by at most `1 / 10 ^ 50`. -/
theorem groupV_coefficient_near_518 :
    (∃ a : ℝ, IsGroupVCoefficient a) ∧
      ∀ a : ℝ, IsGroupVCoefficient a →
        |a - (-2.176866027739540077443259355895893938670255434563835178860934744602)| ≤
          1 / 10 ^ 50 := by
  have three := setThree_share.2
  rw [setThree_centre_eq] at three
  have h := IsGroupVCoefficient.near_of_setThree three otherFive_coefficient_near_478.2
  refine ⟨h.1, fun a ha => ?_⟩
  convert h.2 a ha using 2 <;> norm_num

end QED.FourLoop.GroupV.OtherFive.Assembly.FinalTheorem
