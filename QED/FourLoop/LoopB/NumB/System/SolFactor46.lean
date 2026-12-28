/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.SolData

/-!
# The test of the triangular factors, for the numbers 2960 to 2973
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopB.NumB.System

theorem factors_2960 : testFrom (sol.factorOk) 2960 5 = true := by
  decide +kernel

theorem factors_2965 : testFrom (sol.factorOk) 2965 1 = true := by
  decide +kernel

theorem factors_2966 : testFrom (sol.factorOk) 2966 6 = true := by
  decide +kernel

theorem factors_2972 : testFrom (sol.factorOk) 2972 1 = true := by
  decide +kernel

theorem factors_2973 : testFrom (sol.factorOk) 2973 1 = true := by
  decide +kernel

theorem factors46 : Range (fun i => sol.factorOk i = true) 2960 2974 :=
  ((Range.of_test factors_2960).append
    (Range.of_test factors_2965)).append
    ((Range.of_test factors_2966).append
    ((Range.of_test factors_2972).append
    (Range.of_test factors_2973)))

end QED.FourLoop.LoopB.NumB.System
