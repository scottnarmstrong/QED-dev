/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.SolData

/-!
# The test of the relations, for the numbers 3076 to 3099
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopB.NumB.System

theorem relations_3076 : testFrom (sol.relOk) 3076 1 = true := by
  decide +kernel

theorem relations_3077 : testFrom (sol.relOk) 3077 22 = true := by
  decide +kernel

theorem relations_3099 : testFrom (sol.relOk) 3099 1 = true := by
  decide +kernel

theorem relations61 : Range (fun i => sol.relOk i = true) 3076 3100 :=
  (Range.of_test relations_3076).append
    ((Range.of_test relations_3077).append
    (Range.of_test relations_3099))

end QED.FourLoop.LoopB.NumB.System
