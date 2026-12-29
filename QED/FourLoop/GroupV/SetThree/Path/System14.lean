/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SetThree.Path.SystemShapes

/-!
# The system for the limits, set 3: the columns 311 to 332
-/

@[expose] public section

open QED.FourLoop.GroupV.Path

namespace QED.FourLoop.GroupV.SetThree.Path.System

/-- The test of the system for these columns and all slopes. -/
theorem system14 : checkSystem 438 323 7 166 9 0 358 311 22
    0x2732f7feeffdfed943f000070200003de1002e00380f80081fffff0fdffffd17fffbf1ffdb9bfbfbbcf7fdfffff5096e17d84de2d7fcd
    limitRow coefficientRow = true := by
  decide +kernel

end QED.FourLoop.GroupV.SetThree.Path.System

end
