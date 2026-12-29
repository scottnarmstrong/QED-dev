/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SetThree.Path.SystemShapes

/-!
# The system for the limits, set 3: the columns 143 to 166
-/

@[expose] public section

open QED.FourLoop.GroupV.Path

namespace QED.FourLoop.GroupV.SetThree.Path.System

/-- The test of the system for these columns and all slopes. -/
theorem system7 : checkSystem 438 323 7 166 9 0 358 143 24
    0x6c492ab65fdffd94398000000000000000000000000000001000ef00000000000000180000000000005f9f0d0000200179800200009d
    limitRow coefficientRow = true := by
  decide +kernel

end QED.FourLoop.GroupV.SetThree.Path.System

end
