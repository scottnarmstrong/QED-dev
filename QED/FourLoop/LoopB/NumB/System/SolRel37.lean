/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.SolData

/-!
# The test of the relations, for the numbers 1982 to 2037
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopB.NumB.System

theorem relations_1982 : testFrom (sol.relOk) 1982 20 = true := by
  decide +kernel

theorem relations_2002 : testFrom (sol.relOk) 2002 21 = true := by
  decide +kernel

theorem relations_2023 : testFrom (sol.relOk) 2023 7 = true := by
  decide +kernel

theorem relations_2030 : testFrom (sol.relOk) 2030 8 = true := by
  decide +kernel

theorem relations37 : Range (fun i => sol.relOk i = true) 1982 2038 :=
  ((Range.of_test relations_1982).append
    (Range.of_test relations_2002)).append
    ((Range.of_test relations_2023).append
    (Range.of_test relations_2030))

end QED.FourLoop.LoopB.NumB.System
