/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.NumbersFinal
public import QED.FourLoop.SetThree.Num.Disc.Point38Data

/-!
# The conditions at `T = 3 / 8`

The entries, the errors and the weights of the stored conditions are those of the rows at `T = 0`.
-/

@[expose] public section

open QED.FourLoop.SetThree.Num.EndRows
open QED.Quadrature.ComplexPanel

namespace QED.FourLoop.SetThree.Num.Final
open NumData

/-- The weights of the conditions at `T = 3 / 8`. -/
theorem linkWeightZero : weightLink AtZero.cert 50 (2 ^ 40) end38.u = true := by
  decide +kernel

theorem linkZero0_0 : rowLink AtZero.cert 50 20 (2 ^ 40) 0 0 rowZero0_0 = true := by
  decide +kernel

theorem linkZero1_0 : rowLink AtZero.cert 50 20 (2 ^ 40) 1 0 rowZero1_0 = true := by
  decide +kernel

theorem linkZero1_1 : rowLink AtZero.cert 50 20 (2 ^ 40) 1 1 rowZero1_1 = true := by
  decide +kernel

theorem linkZero2_0 : rowLink AtZero.cert 50 20 (2 ^ 40) 2 0 rowZero2_0 = true := by
  decide +kernel

theorem linkZero2_1 : rowLink AtZero.cert 50 20 (2 ^ 40) 2 1 rowZero2_1 = true := by
  decide +kernel

theorem linkZero2_2 : rowLink AtZero.cert 50 20 (2 ^ 40) 2 2 rowZero2_2 = true := by
  decide +kernel

theorem emptyZero : ∀ c < 25, end38.V.getD c [] = [] := by
  decide +kernel

/-- The known vector is the approximate solution at `T = 3 / 8`. -/
theorem onesZero : end38.V.getD 25 [] = AtZero.solOnes := by
  decide +kernel


end QED.FourLoop.SetThree.Num.Final
end
