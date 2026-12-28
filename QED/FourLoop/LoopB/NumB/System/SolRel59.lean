/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.SolData

/-!
# The test of the relations, for the numbers 2986 to 3037
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopB.NumB.System

theorem relations_2986 : testFrom (sol.relOk) 2986 18 = true := by
  decide +kernel

theorem relations_3004 : testFrom (sol.relOk) 3004 9 = true := by
  decide +kernel

theorem relations_3013 : testFrom (sol.relOk) 3013 13 = true := by
  decide +kernel

theorem relations_3026 : testFrom (sol.relOk) 3026 9 = true := by
  decide +kernel

theorem relations_3035 : testFrom (sol.relOk) 3035 3 = true := by
  decide +kernel

theorem relations59 : Range (fun i => sol.relOk i = true) 2986 3038 :=
  ((Range.of_test relations_2986).append
    (Range.of_test relations_3004)).append
    ((Range.of_test relations_3013).append
    ((Range.of_test relations_3026).append
    (Range.of_test relations_3035)))

end QED.FourLoop.LoopB.NumB.System
