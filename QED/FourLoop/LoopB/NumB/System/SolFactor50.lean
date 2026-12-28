/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.SolData

/-!
# The test of the triangular factors, for the numbers 2988 to 3016
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopB.NumB.System

theorem factors_2988 : testFrom (sol.factorOk) 2988 21 = true := by
  decide +kernel

theorem factors_3009 : testFrom (sol.factorOk) 3009 1 = true := by
  decide +kernel

theorem factors_3010 : testFrom (sol.factorOk) 3010 7 = true := by
  decide +kernel

theorem factors50 : Range (fun i => sol.factorOk i = true) 2988 3017 :=
  (Range.of_test factors_2988).append
    ((Range.of_test factors_3009).append
    (Range.of_test factors_3010))

end QED.FourLoop.LoopB.NumB.System
