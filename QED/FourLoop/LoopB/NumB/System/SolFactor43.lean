/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.SolData

/-!
# The test of the triangular factors, for the numbers 2941 to 2953
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopB.NumB.System

theorem factors_2941 : testFrom (sol.factorOk) 2941 7 = true := by
  decide +kernel

theorem factors_2948 : testFrom (sol.factorOk) 2948 1 = true := by
  decide +kernel

theorem factors_2949 : testFrom (sol.factorOk) 2949 5 = true := by
  decide +kernel

theorem factors43 : Range (fun i => sol.factorOk i = true) 2941 2954 :=
  (Range.of_test factors_2941).append
    ((Range.of_test factors_2948).append
    (Range.of_test factors_2949))

end QED.FourLoop.LoopB.NumB.System
