/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.OtherFive.EndShiftFamilies

/-!
# The checks of the shifted families of the other five sets, part 3

The families 10 to 12 satisfy the conditions on the mass shell.
-/

@[expose] public section

open QED.DimReg QED.DimReg.GaussCert

namespace QED.FourLoop.GroupV.OtherFive

/-- The check of the family 10. -/
theorem shiftSec10_ok :
    (⟨4, -1, 0, shiftSecs⟩ : Prob).shellOk 10 0 1 [0, 1, 2, 3] = true := by
  decide +kernel

/-- The check of the family 11. -/
theorem shiftSec11_ok :
    (⟨4, -1, 0, shiftSecs⟩ : Prob).shellOk 11 0 1 [0, 1, 2, 3] = true := by
  decide +kernel

/-- The check of the family 12. -/
theorem shiftSec12_ok :
    (⟨4, -1, 0, shiftSecs⟩ : Prob).shellOk 12 0 1 [0, 1, 2, 3] = true := by
  decide +kernel

end QED.FourLoop.GroupV.OtherFive
