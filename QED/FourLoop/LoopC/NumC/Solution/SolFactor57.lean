/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Solution.SolData

/-!
# The test of the triangular factors, for the numbers 3321 to 3330
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

theorem factors_3321 : testFrom (sol.factorOk) 3321 9 = true := by
  decide +kernel

theorem factors_3330 : testFrom (sol.factorOk) 3330 1 = true := by
  decide +kernel

theorem factors57 : Range (fun i => sol.factorOk i = true) 3321 3331 :=
  (Range.of_test factors_3321).append
    (Range.of_test factors_3330)

end QED.FourLoop.LoopC.NumC.Solution
