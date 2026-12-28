/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Solution.SolData

/-!
# The test of the relations, for the numbers 3024 to 3026
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

theorem relations_3024 : testFrom (sol.relOk) 3024 3 = true := by
  decide +kernel

theorem relations65 : Range (fun i => sol.relOk i = true) 3024 3027 :=
  Range.of_test relations_3024

end QED.FourLoop.LoopC.NumC.Solution
