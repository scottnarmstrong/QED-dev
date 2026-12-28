/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Solution.SolData

/-!
# The test of the relations, for the numbers 1523 to 1615
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

theorem relations_1523 : testFrom (sol.relOk) 1523 32 = true := by
  decide +kernel

theorem relations_1555 : testFrom (sol.relOk) 1555 32 = true := by
  decide +kernel

theorem relations_1587 : testFrom (sol.relOk) 1587 8 = true := by
  decide +kernel

theorem relations_1595 : testFrom (sol.relOk) 1595 13 = true := by
  decide +kernel

theorem relations_1608 : testFrom (sol.relOk) 1608 8 = true := by
  decide +kernel

theorem relations30 : Range (fun i => sol.relOk i = true) 1523 1616 :=
  ((Range.of_test relations_1523).append
    (Range.of_test relations_1555)).append
    ((Range.of_test relations_1587).append
    ((Range.of_test relations_1595).append
    (Range.of_test relations_1608)))

end QED.FourLoop.LoopC.NumC.Solution
