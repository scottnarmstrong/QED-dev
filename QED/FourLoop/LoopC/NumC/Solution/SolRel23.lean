/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Solution.SolData

/-!
# The test of the relations, for the numbers 1280 to 1283
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

theorem relations_1280 : testFrom (sol.relOk) 1280 4 = true := by
  decide +kernel

theorem relations23 : Range (fun i => sol.relOk i = true) 1280 1284 :=
  Range.of_test relations_1280

end QED.FourLoop.LoopC.NumC.Solution
