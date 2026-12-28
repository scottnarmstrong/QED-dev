/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Solution.SolData

/-!
# The test of the triangular factors, for the numbers 3143 to 3220
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

theorem factors_3143 : testFrom (sol.factorOk) 3143 20 = true := by
  decide +kernel

theorem factors_3163 : testFrom (sol.factorOk) 3163 5 = true := by
  decide +kernel

theorem factors_3168 : testFrom (sol.factorOk) 3168 34 = true := by
  decide +kernel

theorem factors_3202 : testFrom (sol.factorOk) 3202 19 = true := by
  decide +kernel

theorem factors39 : Range (fun i => sol.factorOk i = true) 3143 3221 :=
  ((Range.of_test factors_3143).append
    (Range.of_test factors_3163)).append
    ((Range.of_test factors_3168).append
    (Range.of_test factors_3202))

end QED.FourLoop.LoopC.NumC.Solution
