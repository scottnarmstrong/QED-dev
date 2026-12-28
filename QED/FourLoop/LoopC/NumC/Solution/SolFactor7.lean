/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Solution.SolData

/-!
# The test of the triangular factors, for the numbers 2121 to 2271
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

theorem factors_2121 : testFrom (sol.factorOk) 2121 9 = true := by
  decide +kernel

theorem factors_2130 : testFrom (sol.factorOk) 2130 64 = true := by
  decide +kernel

theorem factors_2194 : testFrom (sol.factorOk) 2194 54 = true := by
  decide +kernel

theorem factors_2248 : testFrom (sol.factorOk) 2248 24 = true := by
  decide +kernel

theorem factors7 : Range (fun i => sol.factorOk i = true) 2121 2272 :=
  ((Range.of_test factors_2121).append
    (Range.of_test factors_2130)).append
    ((Range.of_test factors_2194).append
    (Range.of_test factors_2248))

end QED.FourLoop.LoopC.NumC.Solution
