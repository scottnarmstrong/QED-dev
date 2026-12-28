/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Solution.SolData

/-!
# The test of the triangular factors, for the numbers 2960 to 2974
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

theorem factors_2960 : testFrom (sol.factorOk) 2960 12 = true := by
  decide +kernel

theorem factors_2972 : testFrom (sol.factorOk) 2972 3 = true := by
  decide +kernel

theorem factors26 : Range (fun i => sol.factorOk i = true) 2960 2975 :=
  (Range.of_test factors_2960).append
    (Range.of_test factors_2972)

end QED.FourLoop.LoopC.NumC.Solution
