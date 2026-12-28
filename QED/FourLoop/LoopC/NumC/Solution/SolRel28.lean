/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Solution.SolData

/-!
# The test of the relations, for the numbers 1412 to 1448
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

theorem relations_1412 : testFrom (sol.relOk) 1412 15 = true := by
  decide +kernel

theorem relations_1427 : testFrom (sol.relOk) 1427 1 = true := by
  decide +kernel

theorem relations_1428 : testFrom (sol.relOk) 1428 6 = true := by
  decide +kernel

theorem relations_1434 : testFrom (sol.relOk) 1434 5 = true := by
  decide +kernel

theorem relations_1439 : testFrom (sol.relOk) 1439 10 = true := by
  decide +kernel

theorem relations28 : Range (fun i => sol.relOk i = true) 1412 1449 :=
  ((Range.of_test relations_1412).append
    (Range.of_test relations_1427)).append
    ((Range.of_test relations_1428).append
    ((Range.of_test relations_1434).append
    (Range.of_test relations_1439)))

end QED.FourLoop.LoopC.NumC.Solution
