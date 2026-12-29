/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SetThree.Path.SystemShapes

/-!
# The system for the limits, set 3: the columns 95 to 118
-/

@[expose] public section

open QED.FourLoop.GroupV.Path

namespace QED.FourLoop.GroupV.SetThree.Path.System

/-- The test of the system for these columns and all slopes. -/
theorem system5 : checkSystem 438 323 7 166 9 0 358 95 24
    0x202197748ffdfed943f000000000000000000000000880001b000f0e03fc0003f8e1c03f8388f81a00b4fdf7fff509ee17b94bf3d7fcd
    limitRow coefficientRow = true := by
  decide +kernel

end QED.FourLoop.GroupV.SetThree.Path.System

end
