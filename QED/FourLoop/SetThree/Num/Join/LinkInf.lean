/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.NumbersFinal
public import QED.FourLoop.SetThree.Num.Disc.Point40Data

/-!
# The conditions at `T = 40`

The entries, the errors and the weights of the stored conditions are those of the rows at infinity.
-/

@[expose] public section

open QED.FourLoop.SetThree.Num.EndRows
open QED.Quadrature.ComplexPanel

namespace QED.FourLoop.SetThree.Num.Final
open NumData

/-- The weights of the conditions at `T = 40`. -/
theorem linkWeightInf : weightLink AtInfinity.cert 51 (2 ^ 40) end40.u = true := by
  decide +kernel

theorem linkInf0_0 : rowLink AtInfinity.cert 51 15 (2 ^ 40) 0 0 rowInf0_0 = true := by
  decide +kernel

theorem linkInf1_0 : rowLink AtInfinity.cert 51 15 (2 ^ 40) 1 0 rowInf1_0 = true := by
  decide +kernel

theorem linkInf1_1 : rowLink AtInfinity.cert 51 15 (2 ^ 40) 1 1 rowInf1_1 = true := by
  decide +kernel

theorem linkInf1_2 : rowLink AtInfinity.cert 51 15 (2 ^ 40) 1 2 rowInf1_2 = true := by
  decide +kernel

theorem linkInf2_0 : rowLink AtInfinity.cert 51 15 (2 ^ 40) 2 0 rowInf2_0 = true := by
  decide +kernel

theorem linkInf2_1 : rowLink AtInfinity.cert 51 15 (2 ^ 40) 2 1 rowInf2_1 = true := by
  decide +kernel

theorem linkInf2_2 : rowLink AtInfinity.cert 51 15 (2 ^ 40) 2 2 rowInf2_2 = true := by
  decide +kernel

theorem linkInf2_3 : rowLink AtInfinity.cert 51 15 (2 ^ 40) 2 3 rowInf2_3 = true := by
  decide +kernel

theorem linkInf2_4 : rowLink AtInfinity.cert 51 15 (2 ^ 40) 2 4 rowInf2_4 = true := by
  decide +kernel

theorem linkInf3_1 : rowLink AtInfinity.cert 51 15 (2 ^ 40) 3 1 rowInf3_1 = true := by
  decide +kernel

theorem linkInf3_2 : rowLink AtInfinity.cert 51 15 (2 ^ 40) 3 2 rowInf3_2 = true := by
  decide +kernel

theorem linkInf3_3 : rowLink AtInfinity.cert 51 15 (2 ^ 40) 3 3 rowInf3_3 = true := by
  decide +kernel

theorem linkInf3_4 : rowLink AtInfinity.cert 51 15 (2 ^ 40) 3 4 rowInf3_4 = true := by
  decide +kernel

theorem linkInf3_5 : rowLink AtInfinity.cert 51 15 (2 ^ 40) 3 5 rowInf3_5 = true := by
  decide +kernel

theorem linkLast : rowLink AtInfinity.cert 51 15 (2 ^ 40) 3 0 rowLast = true := by
  decide +kernel

theorem emptyInf : ∀ c < 25, end40.V.getD c [] = [] := by
  decide +kernel

/-- The known vector is the approximate solution at `T = 40`. -/
theorem onesInf : end40.V.getD 25 [] = AtInfinity.solOnes := by
  decide +kernel


end QED.FourLoop.SetThree.Num.Final
end
