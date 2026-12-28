/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Solution.SolData

/-!
# The test of the relations, for the numbers 602 to 610
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

theorem relations_602 : testFrom (sol.relOk) 602 9 = true := by
  decide +kernel

theorem relations8 : Range (fun i => sol.relOk i = true) 602 611 :=
  Range.of_test relations_602

end QED.FourLoop.LoopC.NumC.Solution
