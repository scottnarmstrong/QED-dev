/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.SolData

/-!
# The test of the relations, for the numbers 0 to 291
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopB.NumB.System

theorem relations_0 : testFrom (sol.relOk) 0 32 = true := by
  decide +kernel

theorem relations_32 : testFrom (sol.relOk) 32 32 = true := by
  decide +kernel

theorem relations_64 : testFrom (sol.relOk) 64 32 = true := by
  decide +kernel

theorem relations_96 : testFrom (sol.relOk) 96 32 = true := by
  decide +kernel

theorem relations_128 : testFrom (sol.relOk) 128 32 = true := by
  decide +kernel

theorem relations_160 : testFrom (sol.relOk) 160 32 = true := by
  decide +kernel

theorem relations_192 : testFrom (sol.relOk) 192 32 = true := by
  decide +kernel

theorem relations_224 : testFrom (sol.relOk) 224 32 = true := by
  decide +kernel

theorem relations_256 : testFrom (sol.relOk) 256 32 = true := by
  decide +kernel

theorem relations_288 : testFrom (sol.relOk) 288 4 = true := by
  decide +kernel

theorem relations0 : Range (fun i => sol.relOk i = true) 0 292 :=
  (((Range.of_test relations_0).append
    (Range.of_test relations_32)).append
    ((Range.of_test relations_64).append
    ((Range.of_test relations_96).append
    (Range.of_test relations_128)))).append
    (((Range.of_test relations_160).append
    (Range.of_test relations_192)).append
    ((Range.of_test relations_224).append
    ((Range.of_test relations_256).append
    (Range.of_test relations_288))))

end QED.FourLoop.LoopB.NumB.System
