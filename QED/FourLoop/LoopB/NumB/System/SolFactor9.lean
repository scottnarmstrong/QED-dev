/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.SolData

/-!
# The test of the triangular factors, for the numbers 1934 to 2097
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopB.NumB.System

theorem factors_1934 : testFrom (sol.factorOk) 1934 30 = true := by
  decide +kernel

theorem factors_1964 : testFrom (sol.factorOk) 1964 1 = true := by
  decide +kernel

theorem factors_1965 : testFrom (sol.factorOk) 1965 64 = true := by
  decide +kernel

theorem factors_2029 : testFrom (sol.factorOk) 2029 13 = true := by
  decide +kernel

theorem factors_2042 : testFrom (sol.factorOk) 2042 56 = true := by
  decide +kernel

theorem factors9 : Range (fun i => sol.factorOk i = true) 1934 2098 :=
  ((Range.of_test factors_1934).append
    (Range.of_test factors_1964)).append
    ((Range.of_test factors_1965).append
    ((Range.of_test factors_2029).append
    (Range.of_test factors_2042)))

end QED.FourLoop.LoopB.NumB.System
