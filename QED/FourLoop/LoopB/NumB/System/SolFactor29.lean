/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.SolData

/-!
# The test of the triangular factors, for the numbers 2801 to 2847
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopB.NumB.System

theorem factors_2801 : testFrom (sol.factorOk) 2801 24 = true := by
  decide +kernel

theorem factors_2825 : testFrom (sol.factorOk) 2825 7 = true := by
  decide +kernel

theorem factors_2832 : testFrom (sol.factorOk) 2832 1 = true := by
  decide +kernel

theorem factors_2833 : testFrom (sol.factorOk) 2833 15 = true := by
  decide +kernel

theorem factors29 : Range (fun i => sol.factorOk i = true) 2801 2848 :=
  ((Range.of_test factors_2801).append
    (Range.of_test factors_2825)).append
    ((Range.of_test factors_2832).append
    (Range.of_test factors_2833))

end QED.FourLoop.LoopB.NumB.System
