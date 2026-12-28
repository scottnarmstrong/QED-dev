/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Solution.SolData

/-!
# The test of the triangular factors, for the numbers 3284 to 3289
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

theorem factors_3284 : testFrom (sol.factorOk) 3284 1 = true := by
  decide +kernel

theorem factors_3285 : testFrom (sol.factorOk) 3285 4 = true := by
  decide +kernel

theorem factors_3289 : testFrom (sol.factorOk) 3289 1 = true := by
  decide +kernel

theorem factors49 : Range (fun i => sol.factorOk i = true) 3284 3290 :=
  (Range.of_test factors_3284).append
    ((Range.of_test factors_3285).append
    (Range.of_test factors_3289))

end QED.FourLoop.LoopC.NumC.Solution
