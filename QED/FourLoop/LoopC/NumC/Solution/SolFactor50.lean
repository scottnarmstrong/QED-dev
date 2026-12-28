/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Solution.SolData

/-!
# The test of the triangular factors, for the numbers 3290 to 3293
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

theorem factors_3290 : testFrom (sol.factorOk) 3290 1 = true := by
  decide +kernel

theorem factors_3291 : testFrom (sol.factorOk) 3291 3 = true := by
  decide +kernel

theorem factors50 : Range (fun i => sol.factorOk i = true) 3290 3294 :=
  (Range.of_test factors_3290).append
    (Range.of_test factors_3291)

end QED.FourLoop.LoopC.NumC.Solution
