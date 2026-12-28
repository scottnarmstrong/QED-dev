/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Solution.SolData

/-!
# The test of the triangular factors, for the numbers 3332 to 3364
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

theorem factors_3332 : testFrom (sol.factorOk) 3332 28 = true := by
  decide +kernel

theorem factors_3360 : testFrom (sol.factorOk) 3360 2 = true := by
  decide +kernel

theorem factors_3362 : testFrom (sol.factorOk) 3362 1 = true := by
  decide +kernel

theorem factors_3363 : testFrom (sol.factorOk) 3363 2 = true := by
  decide +kernel

theorem factors59 : Range (fun i => sol.factorOk i = true) 3332 3365 :=
  ((Range.of_test factors_3332).append
    (Range.of_test factors_3360)).append
    ((Range.of_test factors_3362).append
    (Range.of_test factors_3363))

end QED.FourLoop.LoopC.NumC.Solution
