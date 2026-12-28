/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Solution.SolData

/-!
# The test of the relations, for the numbers 3438 to 3496
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

theorem relations_3438 : testFrom (sol.relOk) 3438 30 = true := by
  decide +kernel

theorem relations_3468 : testFrom (sol.relOk) 3468 14 = true := by
  decide +kernel

theorem relations_3482 : testFrom (sol.relOk) 3482 1 = true := by
  decide +kernel

theorem relations_3483 : testFrom (sol.relOk) 3483 6 = true := by
  decide +kernel

theorem relations_3489 : testFrom (sol.relOk) 3489 5 = true := by
  decide +kernel

theorem relations_3494 : testFrom (sol.relOk) 3494 3 = true := by
  decide +kernel

theorem relations78 : Range (fun i => sol.relOk i = true) 3438 3497 :=
  ((Range.of_test relations_3438).append
    ((Range.of_test relations_3468).append
    (Range.of_test relations_3482))).append
    ((Range.of_test relations_3483).append
    ((Range.of_test relations_3489).append
    (Range.of_test relations_3494)))

end QED.FourLoop.LoopC.NumC.Solution
