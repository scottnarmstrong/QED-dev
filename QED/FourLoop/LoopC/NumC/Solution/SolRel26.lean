/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Solution.SolData

/-!
# The test of the relations, for the numbers 1308 to 1340
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

theorem relations_1308 : testFrom (sol.relOk) 1308 1 = true := by
  decide +kernel

theorem relations_1309 : testFrom (sol.relOk) 1309 1 = true := by
  decide +kernel

theorem relations_1310 : testFrom (sol.relOk) 1310 15 = true := by
  decide +kernel

theorem relations_1325 : testFrom (sol.relOk) 1325 16 = true := by
  decide +kernel

theorem relations26 : Range (fun i => sol.relOk i = true) 1308 1341 :=
  ((Range.of_test relations_1308).append
    (Range.of_test relations_1309)).append
    ((Range.of_test relations_1310).append
    (Range.of_test relations_1325))

end QED.FourLoop.LoopC.NumC.Solution
