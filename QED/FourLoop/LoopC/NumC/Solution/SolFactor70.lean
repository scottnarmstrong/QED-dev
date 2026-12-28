/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Solution.SolData

/-!
# The test of the triangular factors, for the numbers 3409 to 3502
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

theorem factors_3409 : testFrom (sol.factorOk) 3409 1 = true := by
  decide +kernel

theorem factors_3410 : testFrom (sol.factorOk) 3410 64 = true := by
  decide +kernel

theorem factors_3474 : testFrom (sol.factorOk) 3474 29 = true := by
  decide +kernel

theorem factors70 : Range (fun i => sol.factorOk i = true) 3409 3503 :=
  (Range.of_test factors_3409).append
    ((Range.of_test factors_3410).append
    (Range.of_test factors_3474))

end QED.FourLoop.LoopC.NumC.Solution
