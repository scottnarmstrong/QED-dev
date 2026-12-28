/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.SolData

/-!
# The test of the relations, for the numbers 2138 to 2196
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopB.NumB.System

theorem relations_2138 : testFrom (sol.relOk) 2138 13 = true := by
  decide +kernel

theorem relations_2151 : testFrom (sol.relOk) 2151 18 = true := by
  decide +kernel

theorem relations_2169 : testFrom (sol.relOk) 2169 5 = true := by
  decide +kernel

theorem relations_2174 : testFrom (sol.relOk) 2174 1 = true := by
  decide +kernel

theorem relations_2175 : testFrom (sol.relOk) 2175 22 = true := by
  decide +kernel

theorem relations39 : Range (fun i => sol.relOk i = true) 2138 2197 :=
  ((Range.of_test relations_2138).append
    (Range.of_test relations_2151)).append
    ((Range.of_test relations_2169).append
    ((Range.of_test relations_2174).append
    (Range.of_test relations_2175)))

end QED.FourLoop.LoopB.NumB.System
