/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.SolData

/-!
# The test of the triangular factors, for the numbers 1666 to 1715
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopB.NumB.System

theorem factors_1666 : testFrom (sol.factorOk) 1666 1 = true := by
  decide +kernel

theorem factors_1667 : testFrom (sol.factorOk) 1667 44 = true := by
  decide +kernel

theorem factors_1711 : testFrom (sol.factorOk) 1711 5 = true := by
  decide +kernel

theorem factors3 : Range (fun i => sol.factorOk i = true) 1666 1716 :=
  (Range.of_test factors_1666).append
    ((Range.of_test factors_1667).append
    (Range.of_test factors_1711))

end QED.FourLoop.LoopB.NumB.System
