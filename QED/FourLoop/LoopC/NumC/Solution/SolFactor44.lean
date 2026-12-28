/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Solution.SolData

/-!
# The test of the triangular factors, for the numbers 3262 to 3269
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

theorem factors_3262 : testFrom (sol.factorOk) 3262 1 = true := by
  decide +kernel

theorem factors_3263 : testFrom (sol.factorOk) 3263 7 = true := by
  decide +kernel

theorem factors44 : Range (fun i => sol.factorOk i = true) 3262 3270 :=
  (Range.of_test factors_3262).append
    (Range.of_test factors_3263)

end QED.FourLoop.LoopC.NumC.Solution
