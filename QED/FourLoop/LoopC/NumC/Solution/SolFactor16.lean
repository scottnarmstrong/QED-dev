/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Solution.SolData

/-!
# The test of the triangular factors, for the numbers 2715 to 2718
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

theorem factors_2715 : testFrom (sol.factorOk) 2715 1 = true := by
  decide +kernel

theorem factors_2716 : testFrom (sol.factorOk) 2716 3 = true := by
  decide +kernel

theorem factors16 : Range (fun i => sol.factorOk i = true) 2715 2719 :=
  (Range.of_test factors_2715).append
    (Range.of_test factors_2716)

end QED.FourLoop.LoopC.NumC.Solution
