/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.OtherFive.EndShiftFamilies

/-!
# The checks of the shifted families of the other five sets, part 1

The families 0 to 4 satisfy the conditions on the mass shell.
-/

@[expose] public section

open QED.DimReg QED.DimReg.GaussCert

namespace QED.FourLoop.GroupV.OtherFive

/-- The check of the family 0. -/
theorem shiftSec0_ok :
    (⟨4, -1, 0, shiftSecs⟩ : Prob).shellOk 0 0 1 [0, 1, 2, 3] = true := by
  decide +kernel

/-- The check of the family 1. -/
theorem shiftSec1_ok :
    (⟨4, -1, 0, shiftSecs⟩ : Prob).shellOk 1 0 1 [0, 1, 2, 3] = true := by
  decide +kernel

/-- The check of the family 2. -/
theorem shiftSec2_ok :
    (⟨4, -1, 0, shiftSecs⟩ : Prob).shellOk 2 0 1 [0, 1, 2, 3] = true := by
  decide +kernel

/-- The check of the family 3. -/
theorem shiftSec3_ok :
    (⟨4, -1, 0, shiftSecs⟩ : Prob).shellOk 3 0 1 [0, 1, 2, 3] = true := by
  decide +kernel

/-- The check of the family 4. -/
theorem shiftSec4_ok :
    (⟨4, -1, 0, shiftSecs⟩ : Prob).shellOk 4 0 1 [0, 1, 2, 3] = true := by
  decide +kernel

end QED.FourLoop.GroupV.OtherFive
