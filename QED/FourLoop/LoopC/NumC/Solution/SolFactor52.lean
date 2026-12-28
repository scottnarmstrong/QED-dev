/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Solution.SolData

/-!
# The test of the triangular factors, for the numbers 3295 to 3300
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

theorem factors_3295 : testFrom (sol.factorOk) 3295 4 = true := by
  decide +kernel

theorem factors_3299 : testFrom (sol.factorOk) 3299 1 = true := by
  decide +kernel

theorem factors_3300 : testFrom (sol.factorOk) 3300 1 = true := by
  decide +kernel

theorem factors52 : Range (fun i => sol.factorOk i = true) 3295 3301 :=
  (Range.of_test factors_3295).append
    ((Range.of_test factors_3299).append
    (Range.of_test factors_3300))

end QED.FourLoop.LoopC.NumC.Solution
