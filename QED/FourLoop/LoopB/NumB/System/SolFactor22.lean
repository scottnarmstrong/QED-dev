/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.SolData

/-!
# The test of the triangular factors, for the numbers 2734 to 2741
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopB.NumB.System

theorem factors_2734 : testFrom (sol.factorOk) 2734 1 = true := by
  decide +kernel

theorem factors_2735 : testFrom (sol.factorOk) 2735 6 = true := by
  decide +kernel

theorem factors_2741 : testFrom (sol.factorOk) 2741 1 = true := by
  decide +kernel

theorem factors22 : Range (fun i => sol.factorOk i = true) 2734 2742 :=
  (Range.of_test factors_2734).append
    ((Range.of_test factors_2735).append
    (Range.of_test factors_2741))

end QED.FourLoop.LoopB.NumB.System
