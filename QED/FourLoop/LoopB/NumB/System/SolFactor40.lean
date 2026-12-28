/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.SolData

/-!
# The test of the triangular factors, for the numbers 2936 to 2938
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopB.NumB.System

theorem factors_2936 : testFrom (sol.factorOk) 2936 1 = true := by
  decide +kernel

theorem factors_2937 : testFrom (sol.factorOk) 2937 2 = true := by
  decide +kernel

theorem factors40 : Range (fun i => sol.factorOk i = true) 2936 2939 :=
  (Range.of_test factors_2936).append
    (Range.of_test factors_2937)

end QED.FourLoop.LoopB.NumB.System
