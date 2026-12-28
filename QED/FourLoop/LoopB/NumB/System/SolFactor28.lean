/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.SolData

/-!
# The test of the triangular factors, for the numbers 2788 to 2800
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopB.NumB.System

theorem factors_2788 : testFrom (sol.factorOk) 2788 12 = true := by
  decide +kernel

theorem factors_2800 : testFrom (sol.factorOk) 2800 1 = true := by
  decide +kernel

theorem factors28 : Range (fun i => sol.factorOk i = true) 2788 2801 :=
  (Range.of_test factors_2788).append
    (Range.of_test factors_2800)

end QED.FourLoop.LoopB.NumB.System
