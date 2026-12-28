/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Solution.SolData

/-!
# The test of the relations, for the numbers 2268 to 2268
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

theorem relations_2268 : testFrom (sol.relOk) 2268 1 = true := by
  decide +kernel

theorem relations45 : Range (fun i => sol.relOk i = true) 2268 2269 :=
  Range.of_test relations_2268

end QED.FourLoop.LoopC.NumC.Solution
