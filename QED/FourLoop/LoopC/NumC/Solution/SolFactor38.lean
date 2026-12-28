/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Solution.SolData

/-!
# The test of the triangular factors, for the numbers 3114 to 3142
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

theorem factors_3114 : testFrom (sol.factorOk) 3114 6 = true := by
  decide +kernel

theorem factors_3120 : testFrom (sol.factorOk) 3120 1 = true := by
  decide +kernel

theorem factors_3121 : testFrom (sol.factorOk) 3121 15 = true := by
  decide +kernel

theorem factors_3136 : testFrom (sol.factorOk) 3136 7 = true := by
  decide +kernel

theorem factors38 : Range (fun i => sol.factorOk i = true) 3114 3143 :=
  ((Range.of_test factors_3114).append
    (Range.of_test factors_3120)).append
    ((Range.of_test factors_3121).append
    (Range.of_test factors_3136))

end QED.FourLoop.LoopC.NumC.Solution
