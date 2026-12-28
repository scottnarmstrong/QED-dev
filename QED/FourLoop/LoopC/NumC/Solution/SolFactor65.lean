/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Solution.SolData

/-!
# The test of the triangular factors, for the numbers 3390 to 3400
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

theorem factors_3390 : testFrom (sol.factorOk) 3390 8 = true := by
  decide +kernel

theorem factors_3398 : testFrom (sol.factorOk) 3398 1 = true := by
  decide +kernel

theorem factors_3399 : testFrom (sol.factorOk) 3399 2 = true := by
  decide +kernel

theorem factors65 : Range (fun i => sol.factorOk i = true) 3390 3401 :=
  (Range.of_test factors_3390).append
    ((Range.of_test factors_3398).append
    (Range.of_test factors_3399))

end QED.FourLoop.LoopC.NumC.Solution
