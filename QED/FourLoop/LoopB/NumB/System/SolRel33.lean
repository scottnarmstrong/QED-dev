/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.SolData

/-!
# The test of the relations, for the numbers 1869 to 1869
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopB.NumB.System

theorem relations_1869 : testFrom (sol.relOk) 1869 1 = true := by
  decide +kernel

theorem relations33 : Range (fun i => sol.relOk i = true) 1869 1870 :=
  Range.of_test relations_1869

end QED.FourLoop.LoopB.NumB.System
