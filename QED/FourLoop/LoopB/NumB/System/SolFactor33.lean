/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.SolData

/-!
# The test of the triangular factors, for the numbers 2898 to 2898
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopB.NumB.System

theorem factors_2898 : testFrom (sol.factorOk) 2898 1 = true := by
  decide +kernel

theorem factors33 : Range (fun i => sol.factorOk i = true) 2898 2899 :=
  Range.of_test factors_2898

end QED.FourLoop.LoopB.NumB.System
