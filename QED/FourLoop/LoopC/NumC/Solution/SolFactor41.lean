/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Solution.SolData

/-!
# The test of the triangular factors, for the numbers 3222 to 3235
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

theorem factors_3222 : testFrom (sol.factorOk) 3222 7 = true := by
  decide +kernel

theorem factors_3229 : testFrom (sol.factorOk) 3229 1 = true := by
  decide +kernel

theorem factors_3230 : testFrom (sol.factorOk) 3230 4 = true := by
  decide +kernel

theorem factors_3234 : testFrom (sol.factorOk) 3234 1 = true := by
  decide +kernel

theorem factors_3235 : testFrom (sol.factorOk) 3235 1 = true := by
  decide +kernel

theorem factors41 : Range (fun i => sol.factorOk i = true) 3222 3236 :=
  ((Range.of_test factors_3222).append
    (Range.of_test factors_3229)).append
    ((Range.of_test factors_3230).append
    ((Range.of_test factors_3234).append
    (Range.of_test factors_3235)))

end QED.FourLoop.LoopC.NumC.Solution
