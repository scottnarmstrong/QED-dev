/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.SolData

/-!
# The test of the relations, for the numbers 292 to 335
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopB.NumB.System

theorem relations_292 : testFrom (sol.relOk) 292 32 = true := by
  decide +kernel

theorem relations_324 : testFrom (sol.relOk) 324 12 = true := by
  decide +kernel

theorem relations1 : Range (fun i => sol.relOk i = true) 292 336 :=
  (Range.of_test relations_292).append
    (Range.of_test relations_324)

end QED.FourLoop.LoopB.NumB.System
