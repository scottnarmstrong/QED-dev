/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Solution.SolData

/-!
# The test of the triangular factors, for the numbers 3270 to 3274
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

theorem factors_3270 : testFrom (sol.factorOk) 3270 1 = true := by
  decide +kernel

theorem factors_3271 : testFrom (sol.factorOk) 3271 4 = true := by
  decide +kernel

theorem factors45 : Range (fun i => sol.factorOk i = true) 3270 3275 :=
  (Range.of_test factors_3270).append
    (Range.of_test factors_3271)

end QED.FourLoop.LoopC.NumC.Solution
