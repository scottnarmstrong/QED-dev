/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.SolData

/-!
# The test of the triangular factors, for the numbers 2698 to 2733
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopB.NumB.System

theorem factors_2698 : testFrom (sol.factorOk) 2698 12 = true := by
  decide +kernel

theorem factors_2710 : testFrom (sol.factorOk) 2710 1 = true := by
  decide +kernel

theorem factors_2711 : testFrom (sol.factorOk) 2711 23 = true := by
  decide +kernel

theorem factors21 : Range (fun i => sol.factorOk i = true) 2698 2734 :=
  (Range.of_test factors_2698).append
    ((Range.of_test factors_2710).append
    (Range.of_test factors_2711))

end QED.FourLoop.LoopB.NumB.System
