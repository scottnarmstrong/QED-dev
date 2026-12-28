/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Solution.SolData

/-!
# The test of the triangular factors, for the numbers 2630 to 2668
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

theorem factors_2630 : testFrom (sol.factorOk) 2630 35 = true := by
  decide +kernel

theorem factors_2665 : testFrom (sol.factorOk) 2665 4 = true := by
  decide +kernel

theorem factors13 : Range (fun i => sol.factorOk i = true) 2630 2669 :=
  (Range.of_test factors_2630).append
    (Range.of_test factors_2665)

end QED.FourLoop.LoopC.NumC.Solution
