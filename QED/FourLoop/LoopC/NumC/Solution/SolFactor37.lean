/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Solution.SolData

/-!
# The test of the triangular factors, for the numbers 3092 to 3113
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

theorem factors_3092 : testFrom (sol.factorOk) 3092 8 = true := by
  decide +kernel

theorem factors_3100 : testFrom (sol.factorOk) 3100 1 = true := by
  decide +kernel

theorem factors_3101 : testFrom (sol.factorOk) 3101 10 = true := by
  decide +kernel

theorem factors_3111 : testFrom (sol.factorOk) 3111 3 = true := by
  decide +kernel

theorem factors37 : Range (fun i => sol.factorOk i = true) 3092 3114 :=
  ((Range.of_test factors_3092).append
    (Range.of_test factors_3100)).append
    ((Range.of_test factors_3101).append
    (Range.of_test factors_3111))

end QED.FourLoop.LoopC.NumC.Solution
