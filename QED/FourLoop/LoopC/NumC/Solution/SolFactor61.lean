/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Solution.SolData

/-!
# The test of the triangular factors, for the numbers 3366 to 3372
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

theorem factors_3366 : testFrom (sol.factorOk) 3366 6 = true := by
  decide +kernel

theorem factors_3372 : testFrom (sol.factorOk) 3372 1 = true := by
  decide +kernel

theorem factors61 : Range (fun i => sol.factorOk i = true) 3366 3373 :=
  (Range.of_test factors_3366).append
    (Range.of_test factors_3372)

end QED.FourLoop.LoopC.NumC.Solution
