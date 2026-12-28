/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Solution.SolData

/-!
# The test of the relations, for the numbers 1912 to 1912
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

theorem relations_1912 : testFrom (sol.relOk) 1912 1 = true := by
  decide +kernel

theorem relations35 : Range (fun i => sol.relOk i = true) 1912 1913 :=
  Range.of_test relations_1912

end QED.FourLoop.LoopC.NumC.Solution
