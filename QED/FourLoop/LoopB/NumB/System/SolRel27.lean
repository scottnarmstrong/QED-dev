/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.SolData

/-!
# The test of the relations, for the numbers 1712 to 1776
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopB.NumB.System

theorem relations_1712 : testFrom (sol.relOk) 1712 32 = true := by
  decide +kernel

theorem relations_1744 : testFrom (sol.relOk) 1744 10 = true := by
  decide +kernel

theorem relations_1754 : testFrom (sol.relOk) 1754 6 = true := by
  decide +kernel

theorem relations_1760 : testFrom (sol.relOk) 1760 1 = true := by
  decide +kernel

theorem relations_1761 : testFrom (sol.relOk) 1761 16 = true := by
  decide +kernel

theorem relations27 : Range (fun i => sol.relOk i = true) 1712 1777 :=
  ((Range.of_test relations_1712).append
    (Range.of_test relations_1744)).append
    ((Range.of_test relations_1754).append
    ((Range.of_test relations_1760).append
    (Range.of_test relations_1761)))

end QED.FourLoop.LoopB.NumB.System
