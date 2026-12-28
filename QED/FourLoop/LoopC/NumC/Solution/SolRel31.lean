/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Solution.SolData

/-!
# The test of the relations, for the numbers 1616 to 1718
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

theorem relations_1616 : testFrom (sol.relOk) 1616 24 = true := by
  decide +kernel

theorem relations_1640 : testFrom (sol.relOk) 1640 8 = true := by
  decide +kernel

theorem relations_1648 : testFrom (sol.relOk) 1648 19 = true := by
  decide +kernel

theorem relations_1667 : testFrom (sol.relOk) 1667 32 = true := by
  decide +kernel

theorem relations_1699 : testFrom (sol.relOk) 1699 20 = true := by
  decide +kernel

theorem relations31 : Range (fun i => sol.relOk i = true) 1616 1719 :=
  ((Range.of_test relations_1616).append
    (Range.of_test relations_1640)).append
    ((Range.of_test relations_1648).append
    ((Range.of_test relations_1667).append
    (Range.of_test relations_1699)))

end QED.FourLoop.LoopC.NumC.Solution
