/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Solution.SolData

/-!
# The test of the triangular factors, for the numbers 2582 to 2629
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

theorem factors_2582 : testFrom (sol.factorOk) 2582 42 = true := by
  decide +kernel

theorem factors_2624 : testFrom (sol.factorOk) 2624 5 = true := by
  decide +kernel

theorem factors_2629 : testFrom (sol.factorOk) 2629 1 = true := by
  decide +kernel

theorem factors12 : Range (fun i => sol.factorOk i = true) 2582 2630 :=
  (Range.of_test factors_2582).append
    ((Range.of_test factors_2624).append
    (Range.of_test factors_2629))

end QED.FourLoop.LoopC.NumC.Solution
