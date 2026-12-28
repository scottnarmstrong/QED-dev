/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Solution.SolData

/-!
# The test of the triangular factors, for the numbers 2784 to 2825
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

theorem factors_2784 : testFrom (sol.factorOk) 2784 40 = true := by
  decide +kernel

theorem factors_2824 : testFrom (sol.factorOk) 2824 1 = true := by
  decide +kernel

theorem factors_2825 : testFrom (sol.factorOk) 2825 1 = true := by
  decide +kernel

theorem factors18 : Range (fun i => sol.factorOk i = true) 2784 2826 :=
  (Range.of_test factors_2784).append
    ((Range.of_test factors_2824).append
    (Range.of_test factors_2825))

end QED.FourLoop.LoopC.NumC.Solution
