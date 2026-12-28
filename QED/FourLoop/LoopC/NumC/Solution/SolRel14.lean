/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Solution.SolData

/-!
# The test of the relations, for the numbers 811 to 811
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

theorem relations_811 : testFrom (sol.relOk) 811 1 = true := by
  decide +kernel

theorem relations14 : Range (fun i => sol.relOk i = true) 811 812 :=
  Range.of_test relations_811

end QED.FourLoop.LoopC.NumC.Solution
