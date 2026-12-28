/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.SolData

/-!
# The test of the relations, for the numbers 1531 to 1595
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopB.NumB.System

theorem relations_1531 : testFrom (sol.relOk) 1531 25 = true := by
  decide +kernel

theorem relations_1556 : testFrom (sol.relOk) 1556 3 = true := by
  decide +kernel

theorem relations_1559 : testFrom (sol.relOk) 1559 3 = true := by
  decide +kernel

theorem relations_1562 : testFrom (sol.relOk) 1562 9 = true := by
  decide +kernel

theorem relations_1571 : testFrom (sol.relOk) 1571 25 = true := by
  decide +kernel

theorem relations22 : Range (fun i => sol.relOk i = true) 1531 1596 :=
  ((Range.of_test relations_1531).append
    (Range.of_test relations_1556)).append
    ((Range.of_test relations_1559).append
    ((Range.of_test relations_1562).append
    (Range.of_test relations_1571)))

end QED.FourLoop.LoopB.NumB.System
