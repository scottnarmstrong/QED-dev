/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Solution.SolData

/-!
# The test of the triangular factors, for the numbers 3012 to 3026
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

theorem factors_3012 : testFrom (sol.factorOk) 3012 4 = true := by
  decide +kernel

theorem factors_3016 : testFrom (sol.factorOk) 3016 1 = true := by
  decide +kernel

theorem factors_3017 : testFrom (sol.factorOk) 3017 1 = true := by
  decide +kernel

theorem factors_3018 : testFrom (sol.factorOk) 3018 9 = true := by
  decide +kernel

theorem factors29 : Range (fun i => sol.factorOk i = true) 3012 3027 :=
  ((Range.of_test factors_3012).append
    (Range.of_test factors_3016)).append
    ((Range.of_test factors_3017).append
    (Range.of_test factors_3018))

end QED.FourLoop.LoopC.NumC.Solution
