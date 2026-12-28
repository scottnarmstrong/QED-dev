/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.SolData

/-!
# The test of the triangular factors, for the numbers 2848 to 2857
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopB.NumB.System

theorem factors_2848 : testFrom (sol.factorOk) 2848 1 = true := by
  decide +kernel

theorem factors_2849 : testFrom (sol.factorOk) 2849 9 = true := by
  decide +kernel

theorem factors30 : Range (fun i => sol.factorOk i = true) 2848 2858 :=
  (Range.of_test factors_2848).append
    (Range.of_test factors_2849)

end QED.FourLoop.LoopB.NumB.System
