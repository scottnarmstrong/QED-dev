/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Solution.SolData

/-!
# The test of the relations, for the numbers 1341 to 1411
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

theorem relations_1341 : testFrom (sol.relOk) 1341 17 = true := by
  decide +kernel

theorem relations_1358 : testFrom (sol.relOk) 1358 9 = true := by
  decide +kernel

theorem relations_1367 : testFrom (sol.relOk) 1367 23 = true := by
  decide +kernel

theorem relations_1390 : testFrom (sol.relOk) 1390 10 = true := by
  decide +kernel

theorem relations_1400 : testFrom (sol.relOk) 1400 12 = true := by
  decide +kernel

theorem relations27 : Range (fun i => sol.relOk i = true) 1341 1412 :=
  ((Range.of_test relations_1341).append
    (Range.of_test relations_1358)).append
    ((Range.of_test relations_1367).append
    ((Range.of_test relations_1390).append
    (Range.of_test relations_1400)))

end QED.FourLoop.LoopC.NumC.Solution
