/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.SolData

/-!
# The test of the triangular factors, for the numbers 2954 to 2958
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopB.NumB.System

theorem factors_2954 : testFrom (sol.factorOk) 2954 1 = true := by
  decide +kernel

theorem factors_2955 : testFrom (sol.factorOk) 2955 4 = true := by
  decide +kernel

theorem factors44 : Range (fun i => sol.factorOk i = true) 2954 2959 :=
  (Range.of_test factors_2954).append
    (Range.of_test factors_2955)

end QED.FourLoop.LoopB.NumB.System
