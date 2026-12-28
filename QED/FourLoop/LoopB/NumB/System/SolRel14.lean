/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.SolData

/-!
# The test of the relations, for the numbers 1151 to 1253
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopB.NumB.System

theorem relations_1151 : testFrom (sol.relOk) 1151 29 = true := by
  decide +kernel

theorem relations_1180 : testFrom (sol.relOk) 1180 18 = true := by
  decide +kernel

theorem relations_1198 : testFrom (sol.relOk) 1198 32 = true := by
  decide +kernel

theorem relations_1230 : testFrom (sol.relOk) 1230 19 = true := by
  decide +kernel

theorem relations_1249 : testFrom (sol.relOk) 1249 5 = true := by
  decide +kernel

theorem relations14 : Range (fun i => sol.relOk i = true) 1151 1254 :=
  ((Range.of_test relations_1151).append
    (Range.of_test relations_1180)).append
    ((Range.of_test relations_1198).append
    ((Range.of_test relations_1230).append
    (Range.of_test relations_1249)))

end QED.FourLoop.LoopB.NumB.System
