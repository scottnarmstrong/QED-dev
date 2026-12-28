/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.SolData

/-!
# The test of the triangular factors, for the numbers 1716 to 1805
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopB.NumB.System

theorem factors_1716 : testFrom (sol.factorOk) 1716 64 = true := by
  decide +kernel

theorem factors_1780 : testFrom (sol.factorOk) 1780 25 = true := by
  decide +kernel

theorem factors_1805 : testFrom (sol.factorOk) 1805 1 = true := by
  decide +kernel

theorem factors4 : Range (fun i => sol.factorOk i = true) 1716 1806 :=
  (Range.of_test factors_1716).append
    ((Range.of_test factors_1780).append
    (Range.of_test factors_1805))

end QED.FourLoop.LoopB.NumB.System
