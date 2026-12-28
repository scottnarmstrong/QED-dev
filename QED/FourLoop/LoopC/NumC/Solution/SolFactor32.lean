/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Solution.SolData

/-!
# The test of the triangular factors, for the numbers 3031 to 3031
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

theorem factors_3031 : testFrom (sol.factorOk) 3031 1 = true := by
  decide +kernel

theorem factors32 : Range (fun i => sol.factorOk i = true) 3031 3032 :=
  Range.of_test factors_3031

end QED.FourLoop.LoopC.NumC.Solution
