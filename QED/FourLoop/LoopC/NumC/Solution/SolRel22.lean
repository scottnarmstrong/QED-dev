/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Solution.SolData

/-!
# The test of the relations, for the numbers 1259 to 1279
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

theorem relations_1259 : testFrom (sol.relOk) 1259 2 = true := by
  decide +kernel

theorem relations_1261 : testFrom (sol.relOk) 1261 4 = true := by
  decide +kernel

theorem relations_1265 : testFrom (sol.relOk) 1265 1 = true := by
  decide +kernel

theorem relations_1266 : testFrom (sol.relOk) 1266 14 = true := by
  decide +kernel

theorem relations22 : Range (fun i => sol.relOk i = true) 1259 1280 :=
  ((Range.of_test relations_1259).append
    (Range.of_test relations_1261)).append
    ((Range.of_test relations_1265).append
    (Range.of_test relations_1266))

end QED.FourLoop.LoopC.NumC.Solution
