/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SetThree.Path.SystemShapes

/-!
# The system for the limits, set 3: the columns 386 to 392
-/

@[expose] public section

open QED.FourLoop.GroupV.Path

namespace QED.FourLoop.GroupV.SetThree.Path.System

/-- The test of the system for these columns and all slopes. -/
theorem system20 : checkSystem 438 323 7 166 9 0 358 386 7
    0x377f2f7feeffdfed943f00000000001041f0026e5bffcbce8dffeffefd7fffd17fffbf5ffdf9bfbfbbcf7fdfffff5097e17d84de2d7fcd
    limitRow coefficientRow = true := by
  decide +kernel

end QED.FourLoop.GroupV.SetThree.Path.System

end
