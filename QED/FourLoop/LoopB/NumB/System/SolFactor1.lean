/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.SolData

/-!
# The test of the triangular factors, for the numbers 1024 to 1514
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopB.NumB.System

theorem factors_1024 : testFrom (sol.factorOk) 1024 64 = true := by
  decide +kernel

theorem factors_1088 : testFrom (sol.factorOk) 1088 64 = true := by
  decide +kernel

theorem factors_1152 : testFrom (sol.factorOk) 1152 64 = true := by
  decide +kernel

theorem factors_1216 : testFrom (sol.factorOk) 1216 42 = true := by
  decide +kernel

theorem factors_1258 : testFrom (sol.factorOk) 1258 1 = true := by
  decide +kernel

theorem factors_1259 : testFrom (sol.factorOk) 1259 64 = true := by
  decide +kernel

theorem factors_1323 : testFrom (sol.factorOk) 1323 64 = true := by
  decide +kernel

theorem factors_1387 : testFrom (sol.factorOk) 1387 64 = true := by
  decide +kernel

theorem factors_1451 : testFrom (sol.factorOk) 1451 64 = true := by
  decide +kernel

theorem factors1 : Range (fun i => sol.factorOk i = true) 1024 1515 :=
  (((Range.of_test factors_1024).append
    (Range.of_test factors_1088)).append
    ((Range.of_test factors_1152).append
    (Range.of_test factors_1216))).append
    (((Range.of_test factors_1258).append
    (Range.of_test factors_1259)).append
    ((Range.of_test factors_1323).append
    ((Range.of_test factors_1387).append
    (Range.of_test factors_1451))))

end QED.FourLoop.LoopB.NumB.System
