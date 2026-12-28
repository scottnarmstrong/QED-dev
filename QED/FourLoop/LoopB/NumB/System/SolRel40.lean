/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.SolData

/-!
# The test of the relations, for the numbers 2197 to 2270
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopB.NumB.System

theorem relations_2197 : testFrom (sol.relOk) 2197 20 = true := by
  decide +kernel

theorem relations_2217 : testFrom (sol.relOk) 2217 18 = true := by
  decide +kernel

theorem relations_2235 : testFrom (sol.relOk) 2235 10 = true := by
  decide +kernel

theorem relations_2245 : testFrom (sol.relOk) 2245 5 = true := by
  decide +kernel

theorem relations_2250 : testFrom (sol.relOk) 2250 21 = true := by
  decide +kernel

theorem relations40 : Range (fun i => sol.relOk i = true) 2197 2271 :=
  ((Range.of_test relations_2197).append
    (Range.of_test relations_2217)).append
    ((Range.of_test relations_2235).append
    ((Range.of_test relations_2245).append
    (Range.of_test relations_2250)))

end QED.FourLoop.LoopB.NumB.System
