/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SetThree.Path.SystemShapes

/-!
# The system for the limits, set 3: the columns 48 to 71
-/

@[expose] public section

open QED.FourLoop.GroupV.Path

namespace QED.FourLoop.GroupV.SetThree.Path.System

/-- The test of the system for these columns and all slopes. -/
theorem system3 : checkSystem 438 323 7 166 9 0 358 48 24
    0x34102f3f8c67dfed943b000000000000000000000380000001b9e3e0607f7bcb400e1d1ffc302fbfa62b7f9f6fff0096e17d80de296fcd
    limitRow coefficientRow = true := by
  decide +kernel

end QED.FourLoop.GroupV.SetThree.Path.System

end
