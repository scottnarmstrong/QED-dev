/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.SolData

/-!
# The test of the relations, for the numbers 1777 to 1804
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopB.NumB.System

theorem relations_1777 : testFrom (sol.relOk) 1777 4 = true := by
  decide +kernel

theorem relations_1781 : testFrom (sol.relOk) 1781 4 = true := by
  decide +kernel

theorem relations_1785 : testFrom (sol.relOk) 1785 1 = true := by
  decide +kernel

theorem relations_1786 : testFrom (sol.relOk) 1786 7 = true := by
  decide +kernel

theorem relations_1793 : testFrom (sol.relOk) 1793 12 = true := by
  decide +kernel

theorem relations28 : Range (fun i => sol.relOk i = true) 1777 1805 :=
  ((Range.of_test relations_1777).append
    (Range.of_test relations_1781)).append
    ((Range.of_test relations_1785).append
    ((Range.of_test relations_1786).append
    (Range.of_test relations_1793)))

end QED.FourLoop.LoopB.NumB.System
