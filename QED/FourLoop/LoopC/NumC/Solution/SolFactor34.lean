/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Solution.SolData

/-!
# The test of the triangular factors, for the numbers 3034 to 3034
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

theorem factors_3034 : testFrom (sol.factorOk) 3034 1 = true := by
  decide +kernel

theorem factors34 : Range (fun i => sol.factorOk i = true) 3034 3035 :=
  Range.of_test factors_3034

end QED.FourLoop.LoopC.NumC.Solution
