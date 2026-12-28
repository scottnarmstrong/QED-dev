/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Solution.SolData

/-!
# The test of the triangular factors, for the numbers 2001 to 2120
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

theorem factors_2001 : testFrom (sol.factorOk) 2001 38 = true := by
  decide +kernel

theorem factors_2039 : testFrom (sol.factorOk) 2039 60 = true := by
  decide +kernel

theorem factors_2099 : testFrom (sol.factorOk) 2099 14 = true := by
  decide +kernel

theorem factors_2113 : testFrom (sol.factorOk) 2113 8 = true := by
  decide +kernel

theorem factors6 : Range (fun i => sol.factorOk i = true) 2001 2121 :=
  ((Range.of_test factors_2001).append
    (Range.of_test factors_2039)).append
    ((Range.of_test factors_2099).append
    (Range.of_test factors_2113))

end QED.FourLoop.LoopC.NumC.Solution
