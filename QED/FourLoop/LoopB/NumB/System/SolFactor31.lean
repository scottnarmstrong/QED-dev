/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.SolData

/-!
# The test of the triangular factors, for the numbers 2858 to 2858
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopB.NumB.System

theorem factors_2858 : testFrom (sol.factorOk) 2858 1 = true := by
  decide +kernel

theorem factors31 : Range (fun i => sol.factorOk i = true) 2858 2859 :=
  Range.of_test factors_2858

end QED.FourLoop.LoopB.NumB.System
