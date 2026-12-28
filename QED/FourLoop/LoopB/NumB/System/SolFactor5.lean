/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.SolData

/-!
# The test of the triangular factors, for the numbers 1806 to 1840
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopB.NumB.System

theorem factors_1806 : testFrom (sol.factorOk) 1806 32 = true := by
  decide +kernel

theorem factors_1838 : testFrom (sol.factorOk) 1838 3 = true := by
  decide +kernel

theorem factors5 : Range (fun i => sol.factorOk i = true) 1806 1841 :=
  (Range.of_test factors_1806).append
    (Range.of_test factors_1838)

end QED.FourLoop.LoopB.NumB.System
