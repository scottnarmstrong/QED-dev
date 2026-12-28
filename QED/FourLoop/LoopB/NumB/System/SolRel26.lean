/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.SolData

/-!
# The test of the relations, for the numbers 1711 to 1711
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopB.NumB.System

theorem relations_1711 : testFrom (sol.relOk) 1711 1 = true := by
  decide +kernel

theorem relations26 : Range (fun i => sol.relOk i = true) 1711 1712 :=
  Range.of_test relations_1711

end QED.FourLoop.LoopB.NumB.System
