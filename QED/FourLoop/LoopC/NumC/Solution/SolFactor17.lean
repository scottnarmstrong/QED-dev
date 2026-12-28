/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Solution.SolData

/-!
# The test of the triangular factors, for the numbers 2719 to 2783
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

theorem factors_2719 : testFrom (sol.factorOk) 2719 1 = true := by
  decide +kernel

theorem factors_2720 : testFrom (sol.factorOk) 2720 64 = true := by
  decide +kernel

theorem factors17 : Range (fun i => sol.factorOk i = true) 2719 2784 :=
  (Range.of_test factors_2719).append
    (Range.of_test factors_2720)

end QED.FourLoop.LoopC.NumC.Solution
