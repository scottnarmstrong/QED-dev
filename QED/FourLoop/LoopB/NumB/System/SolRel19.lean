/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.SolData

/-!
# The test of the relations, for the numbers 1425 to 1515
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopB.NumB.System

theorem relations_1425 : testFrom (sol.relOk) 1425 20 = true := by
  decide +kernel

theorem relations_1445 : testFrom (sol.relOk) 1445 1 = true := by
  decide +kernel

theorem relations_1446 : testFrom (sol.relOk) 1446 32 = true := by
  decide +kernel

theorem relations_1478 : testFrom (sol.relOk) 1478 32 = true := by
  decide +kernel

theorem relations_1510 : testFrom (sol.relOk) 1510 6 = true := by
  decide +kernel

theorem relations19 : Range (fun i => sol.relOk i = true) 1425 1516 :=
  ((Range.of_test relations_1425).append
    (Range.of_test relations_1445)).append
    ((Range.of_test relations_1446).append
    ((Range.of_test relations_1478).append
    (Range.of_test relations_1510)))

end QED.FourLoop.LoopB.NumB.System
