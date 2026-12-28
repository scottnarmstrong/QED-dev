/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Solution.SolData

/-!
# The test of the triangular factors, for the numbers 3236 to 3260
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

theorem factors_3236 : testFrom (sol.factorOk) 3236 1 = true := by
  decide +kernel

theorem factors_3237 : testFrom (sol.factorOk) 3237 8 = true := by
  decide +kernel

theorem factors_3245 : testFrom (sol.factorOk) 3245 16 = true := by
  decide +kernel

theorem factors42 : Range (fun i => sol.factorOk i = true) 3236 3261 :=
  (Range.of_test factors_3236).append
    ((Range.of_test factors_3237).append
    (Range.of_test factors_3245))

end QED.FourLoop.LoopC.NumC.Solution
