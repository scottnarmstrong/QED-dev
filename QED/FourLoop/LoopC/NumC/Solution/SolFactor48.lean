/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Solution.SolData

/-!
# The test of the triangular factors, for the numbers 3277 to 3283
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

theorem factors_3277 : testFrom (sol.factorOk) 3277 1 = true := by
  decide +kernel

theorem factors_3278 : testFrom (sol.factorOk) 3278 6 = true := by
  decide +kernel

theorem factors48 : Range (fun i => sol.factorOk i = true) 3277 3284 :=
  (Range.of_test factors_3277).append
    (Range.of_test factors_3278)

end QED.FourLoop.LoopC.NumC.Solution
