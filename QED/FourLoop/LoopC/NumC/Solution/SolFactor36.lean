/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Solution.SolData

/-!
# The test of the triangular factors, for the numbers 3083 to 3091
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

theorem factors_3083 : testFrom (sol.factorOk) 3083 1 = true := by
  decide +kernel

theorem factors_3084 : testFrom (sol.factorOk) 3084 8 = true := by
  decide +kernel

theorem factors36 : Range (fun i => sol.factorOk i = true) 3083 3092 :=
  (Range.of_test factors_3083).append
    (Range.of_test factors_3084)

end QED.FourLoop.LoopC.NumC.Solution
