/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Solution.SolData

/-!
# The test of the relations, for the numbers 3294 to 3294
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

theorem relations_3294 : testFrom (sol.relOk) 3294 1 = true := by
  decide +kernel

theorem relations74 : Range (fun i => sol.relOk i = true) 3294 3295 :=
  Range.of_test relations_3294

end QED.FourLoop.LoopC.NumC.Solution
