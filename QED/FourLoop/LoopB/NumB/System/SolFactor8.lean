/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.SolData

/-!
# The test of the triangular factors, for the numbers 1869 to 1933
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopB.NumB.System

theorem factors_1869 : testFrom (sol.factorOk) 1869 1 = true := by
  decide +kernel

theorem factors_1870 : testFrom (sol.factorOk) 1870 64 = true := by
  decide +kernel

theorem factors8 : Range (fun i => sol.factorOk i = true) 1869 1934 :=
  (Range.of_test factors_1869).append
    (Range.of_test factors_1870)

end QED.FourLoop.LoopB.NumB.System
