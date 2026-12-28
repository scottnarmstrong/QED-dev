/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Solution.SolData

/-!
# The test of the triangular factors, for the numbers 2272 to 2453
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

theorem factors_2272 : testFrom (sol.factorOk) 2272 58 = true := by
  decide +kernel

theorem factors_2330 : testFrom (sol.factorOk) 2330 60 = true := by
  decide +kernel

theorem factors_2390 : testFrom (sol.factorOk) 2390 60 = true := by
  decide +kernel

theorem factors_2450 : testFrom (sol.factorOk) 2450 4 = true := by
  decide +kernel

theorem factors8 : Range (fun i => sol.factorOk i = true) 2272 2454 :=
  ((Range.of_test factors_2272).append
    (Range.of_test factors_2330)).append
    ((Range.of_test factors_2390).append
    (Range.of_test factors_2450))

end QED.FourLoop.LoopC.NumC.Solution
