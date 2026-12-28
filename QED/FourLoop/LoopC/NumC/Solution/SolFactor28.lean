/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Solution.SolData

/-!
# The test of the triangular factors, for the numbers 2976 to 3011
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

theorem factors_2976 : testFrom (sol.factorOk) 2976 20 = true := by
  decide +kernel

theorem factors_2996 : testFrom (sol.factorOk) 2996 1 = true := by
  decide +kernel

theorem factors_2997 : testFrom (sol.factorOk) 2997 5 = true := by
  decide +kernel

theorem factors_3002 : testFrom (sol.factorOk) 3002 9 = true := by
  decide +kernel

theorem factors_3011 : testFrom (sol.factorOk) 3011 1 = true := by
  decide +kernel

theorem factors28 : Range (fun i => sol.factorOk i = true) 2976 3012 :=
  ((Range.of_test factors_2976).append
    (Range.of_test factors_2996)).append
    ((Range.of_test factors_2997).append
    ((Range.of_test factors_3002).append
    (Range.of_test factors_3011)))

end QED.FourLoop.LoopC.NumC.Solution
