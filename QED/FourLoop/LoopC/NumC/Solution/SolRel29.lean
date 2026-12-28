/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Solution.SolData

/-!
# The test of the relations, for the numbers 1449 to 1522
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

theorem relations_1449 : testFrom (sol.relOk) 1449 3 = true := by
  decide +kernel

theorem relations_1452 : testFrom (sol.relOk) 1452 1 = true := by
  decide +kernel

theorem relations_1453 : testFrom (sol.relOk) 1453 27 = true := by
  decide +kernel

theorem relations_1480 : testFrom (sol.relOk) 1480 26 = true := by
  decide +kernel

theorem relations_1506 : testFrom (sol.relOk) 1506 17 = true := by
  decide +kernel

theorem relations29 : Range (fun i => sol.relOk i = true) 1449 1523 :=
  ((Range.of_test relations_1449).append
    (Range.of_test relations_1452)).append
    ((Range.of_test relations_1453).append
    ((Range.of_test relations_1480).append
    (Range.of_test relations_1506)))

end QED.FourLoop.LoopC.NumC.Solution
