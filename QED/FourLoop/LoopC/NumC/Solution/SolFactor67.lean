/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Solution.SolData

/-!
# The test of the triangular factors, for the numbers 3402 to 3406
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

theorem factors_3402 : testFrom (sol.factorOk) 3402 3 = true := by
  decide +kernel

theorem factors_3405 : testFrom (sol.factorOk) 3405 1 = true := by
  decide +kernel

theorem factors_3406 : testFrom (sol.factorOk) 3406 1 = true := by
  decide +kernel

theorem factors67 : Range (fun i => sol.factorOk i = true) 3402 3407 :=
  (Range.of_test factors_3402).append
    ((Range.of_test factors_3405).append
    (Range.of_test factors_3406))

end QED.FourLoop.LoopC.NumC.Solution
