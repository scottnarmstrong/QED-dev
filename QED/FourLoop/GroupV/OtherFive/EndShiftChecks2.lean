/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.OtherFive.EndShiftFamilies

/-!
# The checks of the shifted families of the other five sets, part 2

The families 5 to 9 satisfy the conditions on the mass shell.
-/

@[expose] public section

open QED.DimReg QED.DimReg.GaussCert

namespace QED.FourLoop.GroupV.OtherFive

/-- The check of the family 5. -/
theorem shiftSec5_ok :
    (⟨4, -1, 0, shiftSecs⟩ : Prob).shellOk 5 0 1 [0, 1, 2, 3] = true := by
  decide +kernel

/-- The check of the family 6. -/
theorem shiftSec6_ok :
    (⟨4, -1, 0, shiftSecs⟩ : Prob).shellOk 6 0 1 [0, 1, 2, 3] = true := by
  decide +kernel

/-- The check of the family 7. -/
theorem shiftSec7_ok :
    (⟨4, -1, 0, shiftSecs⟩ : Prob).shellOk 7 0 1 [0, 1, 2, 3] = true := by
  decide +kernel

/-- The check of the family 8. -/
theorem shiftSec8_ok :
    (⟨4, -1, 0, shiftSecs⟩ : Prob).shellOk 8 0 1 [0, 1, 2, 3] = true := by
  decide +kernel

/-- The check of the family 9. -/
theorem shiftSec9_ok :
    (⟨4, -1, 0, shiftSecs⟩ : Prob).shellOk 9 0 1 [0, 1, 2, 3] = true := by
  decide +kernel

end QED.FourLoop.GroupV.OtherFive
