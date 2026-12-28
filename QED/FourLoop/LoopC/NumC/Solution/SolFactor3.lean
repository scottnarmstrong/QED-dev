/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Solution.SolData

/-!
# The test of the triangular factors, for the numbers 1310 to 1563
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

theorem factors_1310 : testFrom (sol.factorOk) 1310 1 = true := by
  decide +kernel

theorem factors_1311 : testFrom (sol.factorOk) 1311 64 = true := by
  decide +kernel

theorem factors_1375 : testFrom (sol.factorOk) 1375 61 = true := by
  decide +kernel

theorem factors_1436 : testFrom (sol.factorOk) 1436 64 = true := by
  decide +kernel

theorem factors_1500 : testFrom (sol.factorOk) 1500 64 = true := by
  decide +kernel

theorem factors3 : Range (fun i => sol.factorOk i = true) 1310 1564 :=
  ((Range.of_test factors_1310).append
    (Range.of_test factors_1311)).append
    ((Range.of_test factors_1375).append
    ((Range.of_test factors_1436).append
    (Range.of_test factors_1500)))

end QED.FourLoop.LoopC.NumC.Solution
