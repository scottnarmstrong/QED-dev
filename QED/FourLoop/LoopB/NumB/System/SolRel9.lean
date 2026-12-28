/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.SolData

/-!
# The test of the relations, for the numbers 836 to 847
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopB.NumB.System

theorem relations_836 : testFrom (sol.relOk) 836 12 = true := by
  decide +kernel

theorem relations9 : Range (fun i => sol.relOk i = true) 836 848 :=
  Range.of_test relations_836

end QED.FourLoop.LoopB.NumB.System
