/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.SolData

/-!
# The test of the triangular factors, for the numbers 2907 to 2907
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopB.NumB.System

theorem factors_2907 : testFrom (sol.factorOk) 2907 1 = true := by
  decide +kernel

theorem factors36 : Range (fun i => sol.factorOk i = true) 2907 2908 :=
  Range.of_test factors_2907

end QED.FourLoop.LoopB.NumB.System
