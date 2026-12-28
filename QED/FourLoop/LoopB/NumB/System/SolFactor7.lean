/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.SolData

/-!
# The test of the triangular factors, for the numbers 1842 to 1868
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopB.NumB.System

theorem factors_1842 : testFrom (sol.factorOk) 1842 10 = true := by
  decide +kernel

theorem factors_1852 : testFrom (sol.factorOk) 1852 1 = true := by
  decide +kernel

theorem factors_1853 : testFrom (sol.factorOk) 1853 16 = true := by
  decide +kernel

theorem factors7 : Range (fun i => sol.factorOk i = true) 1842 1869 :=
  (Range.of_test factors_1842).append
    ((Range.of_test factors_1852).append
    (Range.of_test factors_1853))

end QED.FourLoop.LoopB.NumB.System
