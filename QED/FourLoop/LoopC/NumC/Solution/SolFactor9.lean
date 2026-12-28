/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Solution.SolData

/-!
# The test of the triangular factors, for the numbers 2454 to 2536
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

theorem factors_2454 : testFrom (sol.factorOk) 2454 1 = true := by
  decide +kernel

theorem factors_2455 : testFrom (sol.factorOk) 2455 44 = true := by
  decide +kernel

theorem factors_2499 : testFrom (sol.factorOk) 2499 38 = true := by
  decide +kernel

theorem factors9 : Range (fun i => sol.factorOk i = true) 2454 2537 :=
  (Range.of_test factors_2454).append
    ((Range.of_test factors_2455).append
    (Range.of_test factors_2499))

end QED.FourLoop.LoopC.NumC.Solution
