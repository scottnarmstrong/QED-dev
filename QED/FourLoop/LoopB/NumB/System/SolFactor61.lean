/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.SolData

/-!
# The test of the triangular factors, for the numbers 3055 to 3055
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopB.NumB.System

theorem factors_3055 : testFrom (sol.factorOk) 3055 1 = true := by
  decide +kernel

theorem factors61 : Range (fun i => sol.factorOk i = true) 3055 3056 :=
  Range.of_test factors_3055

end QED.FourLoop.LoopB.NumB.System
