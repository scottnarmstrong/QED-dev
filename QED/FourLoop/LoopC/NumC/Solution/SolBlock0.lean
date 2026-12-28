/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Solution.SolData

/-!
# The test of the blocks, for the numbers 0 to 227
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

theorem blocks_0 : testFrom (sol.blockOk) 0 128 = true := by
  decide +kernel

theorem blocks_128 : testFrom (sol.blockOk) 128 100 = true := by
  decide +kernel

theorem blocks0 : Range (fun i => sol.blockOk i = true) 0 228 :=
  (Range.of_test blocks_0).append
    (Range.of_test blocks_128)

end QED.FourLoop.LoopC.NumC.Solution
