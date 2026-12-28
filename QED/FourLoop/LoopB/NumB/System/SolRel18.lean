/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.SolData

/-!
# The test of the relations, for the numbers 1356 to 1424
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopB.NumB.System

theorem relations_1356 : testFrom (sol.relOk) 1356 6 = true := by
  decide +kernel

theorem relations_1362 : testFrom (sol.relOk) 1362 1 = true := by
  decide +kernel

theorem relations_1363 : testFrom (sol.relOk) 1363 32 = true := by
  decide +kernel

theorem relations_1395 : testFrom (sol.relOk) 1395 29 = true := by
  decide +kernel

theorem relations_1424 : testFrom (sol.relOk) 1424 1 = true := by
  decide +kernel

theorem relations18 : Range (fun i => sol.relOk i = true) 1356 1425 :=
  ((Range.of_test relations_1356).append
    (Range.of_test relations_1362)).append
    ((Range.of_test relations_1363).append
    ((Range.of_test relations_1395).append
    (Range.of_test relations_1424)))

end QED.FourLoop.LoopB.NumB.System
