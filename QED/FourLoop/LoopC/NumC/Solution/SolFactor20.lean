/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Solution.SolData

/-!
# The test of the triangular factors, for the numbers 2827 to 2863
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

theorem factors_2827 : testFrom (sol.factorOk) 2827 21 = true := by
  decide +kernel

theorem factors_2848 : testFrom (sol.factorOk) 2848 9 = true := by
  decide +kernel

theorem factors_2857 : testFrom (sol.factorOk) 2857 6 = true := by
  decide +kernel

theorem factors_2863 : testFrom (sol.factorOk) 2863 1 = true := by
  decide +kernel

theorem factors20 : Range (fun i => sol.factorOk i = true) 2827 2864 :=
  ((Range.of_test factors_2827).append
    (Range.of_test factors_2848)).append
    ((Range.of_test factors_2857).append
    (Range.of_test factors_2863))

end QED.FourLoop.LoopC.NumC.Solution
