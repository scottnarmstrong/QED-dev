/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.SolData

/-!
# The test of the triangular factors, for the numbers 3056 to 3100
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopB.NumB.System

theorem factors_3056 : testFrom (sol.factorOk) 3056 45 = true := by
  decide +kernel

theorem factors62 : Range (fun i => sol.factorOk i = true) 3056 3101 :=
  Range.of_test factors_3056

end QED.FourLoop.LoopB.NumB.System
