/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.SolData

/-!
# The test of the relations, for the numbers 2601 to 2622
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopB.NumB.System

theorem relations_2601 : testFrom (sol.relOk) 2601 19 = true := by
  decide +kernel

theorem relations_2620 : testFrom (sol.relOk) 2620 3 = true := by
  decide +kernel

theorem relations47 : Range (fun i => sol.relOk i = true) 2601 2623 :=
  (Range.of_test relations_2601).append
    (Range.of_test relations_2620)

end QED.FourLoop.LoopB.NumB.System
