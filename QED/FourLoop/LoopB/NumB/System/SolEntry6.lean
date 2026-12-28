/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.SolData

/-!
# The test of the expressions, for the numbers 3072 to 3100
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopB.NumB.System

theorem entries_3072 : testFrom (sol.entryOk) 3072 29 = true := by
  decide +kernel

theorem entries6 : Range (fun i => sol.entryOk i = true) 3072 3101 :=
  Range.of_test entries_3072

end QED.FourLoop.LoopB.NumB.System
