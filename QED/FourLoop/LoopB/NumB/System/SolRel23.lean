/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.SolData

/-!
# The test of the relations, for the numbers 1596 to 1665
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopB.NumB.System

theorem relations_1596 : testFrom (sol.relOk) 1596 17 = true := by
  decide +kernel

theorem relations_1613 : testFrom (sol.relOk) 1613 1 = true := by
  decide +kernel

theorem relations_1614 : testFrom (sol.relOk) 1614 8 = true := by
  decide +kernel

theorem relations_1622 : testFrom (sol.relOk) 1622 32 = true := by
  decide +kernel

theorem relations_1654 : testFrom (sol.relOk) 1654 10 = true := by
  decide +kernel

theorem relations_1664 : testFrom (sol.relOk) 1664 2 = true := by
  decide +kernel

theorem relations23 : Range (fun i => sol.relOk i = true) 1596 1666 :=
  ((Range.of_test relations_1596).append
    ((Range.of_test relations_1613).append
    (Range.of_test relations_1614))).append
    ((Range.of_test relations_1622).append
    ((Range.of_test relations_1654).append
    (Range.of_test relations_1664)))

end QED.FourLoop.LoopB.NumB.System
