/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.SolData

/-!
# The test of the relations, for the numbers 1036 to 1150
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopB.NumB.System

theorem relations_1036 : testFrom (sol.relOk) 1036 29 = true := by
  decide +kernel

theorem relations_1065 : testFrom (sol.relOk) 1065 24 = true := by
  decide +kernel

theorem relations_1089 : testFrom (sol.relOk) 1089 32 = true := by
  decide +kernel

theorem relations_1121 : testFrom (sol.relOk) 1121 23 = true := by
  decide +kernel

theorem relations_1144 : testFrom (sol.relOk) 1144 7 = true := by
  decide +kernel

theorem relations13 : Range (fun i => sol.relOk i = true) 1036 1151 :=
  ((Range.of_test relations_1036).append
    (Range.of_test relations_1065)).append
    ((Range.of_test relations_1089).append
    ((Range.of_test relations_1121).append
    (Range.of_test relations_1144)))

end QED.FourLoop.LoopB.NumB.System
