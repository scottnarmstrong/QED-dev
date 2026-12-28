/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Solution.SolData

/-!
# The test of the relations, for the numbers 611 to 611
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

theorem relations_611 : testFrom (sol.relOk) 611 1 = true := by
  decide +kernel

theorem relations9 : Range (fun i => sol.relOk i = true) 611 612 :=
  Range.of_test relations_611

end QED.FourLoop.LoopC.NumC.Solution
