/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Solution.SolData

/-!
# The test of the relations, for the numbers 1284 to 1284
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

theorem relations_1284 : testFrom (sol.relOk) 1284 1 = true := by
  decide +kernel

theorem relations24 : Range (fun i => sol.relOk i = true) 1284 1285 :=
  Range.of_test relations_1284

end QED.FourLoop.LoopC.NumC.Solution
