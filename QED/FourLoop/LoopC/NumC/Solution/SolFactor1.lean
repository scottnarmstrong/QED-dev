/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Solution.SolData

/-!
# The test of the triangular factors, for the numbers 790 to 1194
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

theorem factors_790 : testFrom (sol.factorOk) 790 21 = true := by
  decide +kernel

theorem factors_811 : testFrom (sol.factorOk) 811 64 = true := by
  decide +kernel

theorem factors_875 : testFrom (sol.factorOk) 875 64 = true := by
  decide +kernel

theorem factors_939 : testFrom (sol.factorOk) 939 64 = true := by
  decide +kernel

theorem factors_1003 : testFrom (sol.factorOk) 1003 64 = true := by
  decide +kernel

theorem factors_1067 : testFrom (sol.factorOk) 1067 64 = true := by
  decide +kernel

theorem factors_1131 : testFrom (sol.factorOk) 1131 64 = true := by
  decide +kernel

theorem factors1 : Range (fun i => sol.factorOk i = true) 790 1195 :=
  ((Range.of_test factors_790).append
    ((Range.of_test factors_811).append
    (Range.of_test factors_875))).append
    (((Range.of_test factors_939).append
    (Range.of_test factors_1003)).append
    ((Range.of_test factors_1067).append
    (Range.of_test factors_1131)))

end QED.FourLoop.LoopC.NumC.Solution
