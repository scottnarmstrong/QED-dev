/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Solution.SolData

/-!
# The test of the triangular factors, for the numbers 3035 to 3082
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

theorem factors_3035 : testFrom (sol.factorOk) 3035 44 = true := by
  decide +kernel

theorem factors_3079 : testFrom (sol.factorOk) 3079 2 = true := by
  decide +kernel

theorem factors_3081 : testFrom (sol.factorOk) 3081 1 = true := by
  decide +kernel

theorem factors_3082 : testFrom (sol.factorOk) 3082 1 = true := by
  decide +kernel

theorem factors35 : Range (fun i => sol.factorOk i = true) 3035 3083 :=
  ((Range.of_test factors_3035).append
    (Range.of_test factors_3079)).append
    ((Range.of_test factors_3081).append
    (Range.of_test factors_3082))

end QED.FourLoop.LoopC.NumC.Solution
