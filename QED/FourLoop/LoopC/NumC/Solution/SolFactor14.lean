/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Solution.SolData

/-!
# The test of the triangular factors, for the numbers 2669 to 2669
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

theorem factors_2669 : testFrom (sol.factorOk) 2669 1 = true := by
  decide +kernel

theorem factors14 : Range (fun i => sol.factorOk i = true) 2669 2670 :=
  Range.of_test factors_2669

end QED.FourLoop.LoopC.NumC.Solution
