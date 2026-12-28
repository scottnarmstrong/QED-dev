/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.SolData

/-!
# The test of the relations, for the numbers 1259 to 1355
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopB.NumB.System

theorem relations_1259 : testFrom (sol.relOk) 1259 26 = true := by
  decide +kernel

theorem relations_1285 : testFrom (sol.relOk) 1285 17 = true := by
  decide +kernel

theorem relations_1302 : testFrom (sol.relOk) 1302 14 = true := by
  decide +kernel

theorem relations_1316 : testFrom (sol.relOk) 1316 32 = true := by
  decide +kernel

theorem relations_1348 : testFrom (sol.relOk) 1348 8 = true := by
  decide +kernel

theorem relations17 : Range (fun i => sol.relOk i = true) 1259 1356 :=
  ((Range.of_test relations_1259).append
    (Range.of_test relations_1285)).append
    ((Range.of_test relations_1302).append
    ((Range.of_test relations_1316).append
    (Range.of_test relations_1348)))

end QED.FourLoop.LoopB.NumB.System
