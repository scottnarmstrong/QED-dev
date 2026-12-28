/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.SolData

/-!
# The test of the triangular factors, for the numbers 1515 to 1665
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopB.NumB.System

theorem factors_1515 : testFrom (sol.factorOk) 1515 6 = true := by
  decide +kernel

theorem factors_1521 : testFrom (sol.factorOk) 1521 64 = true := by
  decide +kernel

theorem factors_1585 : testFrom (sol.factorOk) 1585 64 = true := by
  decide +kernel

theorem factors_1649 : testFrom (sol.factorOk) 1649 17 = true := by
  decide +kernel

theorem factors2 : Range (fun i => sol.factorOk i = true) 1515 1666 :=
  ((Range.of_test factors_1515).append
    (Range.of_test factors_1521)).append
    ((Range.of_test factors_1585).append
    (Range.of_test factors_1649))

end QED.FourLoop.LoopB.NumB.System
