/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.SolData

/-!
# The test of the triangular factors, for the numbers 2859 to 2897
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopB.NumB.System

theorem factors_2859 : testFrom (sol.factorOk) 2859 17 = true := by
  decide +kernel

theorem factors_2876 : testFrom (sol.factorOk) 2876 20 = true := by
  decide +kernel

theorem factors_2896 : testFrom (sol.factorOk) 2896 2 = true := by
  decide +kernel

theorem factors32 : Range (fun i => sol.factorOk i = true) 2859 2898 :=
  (Range.of_test factors_2859).append
    ((Range.of_test factors_2876).append
    (Range.of_test factors_2896))

end QED.FourLoop.LoopB.NumB.System
