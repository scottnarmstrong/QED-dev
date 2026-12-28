/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Solution.SolData

/-!
# The test of the triangular factors, for the numbers 2537 to 2580
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

theorem factors_2537 : testFrom (sol.factorOk) 2537 36 = true := by
  decide +kernel

theorem factors_2573 : testFrom (sol.factorOk) 2573 7 = true := by
  decide +kernel

theorem factors_2580 : testFrom (sol.factorOk) 2580 1 = true := by
  decide +kernel

theorem factors10 : Range (fun i => sol.factorOk i = true) 2537 2581 :=
  (Range.of_test factors_2537).append
    ((Range.of_test factors_2573).append
    (Range.of_test factors_2580))

end QED.FourLoop.LoopC.NumC.Solution
