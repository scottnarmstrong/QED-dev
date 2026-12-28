/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.SolData

/-!
# The test of the triangular factors, for the numbers 0 to 1023
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopB.NumB.System

theorem factors_0 : testFrom (sol.factorOk) 0 64 = true := by
  decide +kernel

theorem factors_64 : testFrom (sol.factorOk) 64 64 = true := by
  decide +kernel

theorem factors_128 : testFrom (sol.factorOk) 128 64 = true := by
  decide +kernel

theorem factors_192 : testFrom (sol.factorOk) 192 64 = true := by
  decide +kernel

theorem factors_256 : testFrom (sol.factorOk) 256 64 = true := by
  decide +kernel

theorem factors_320 : testFrom (sol.factorOk) 320 64 = true := by
  decide +kernel

theorem factors_384 : testFrom (sol.factorOk) 384 64 = true := by
  decide +kernel

theorem factors_448 : testFrom (sol.factorOk) 448 64 = true := by
  decide +kernel

theorem factors_512 : testFrom (sol.factorOk) 512 64 = true := by
  decide +kernel

theorem factors_576 : testFrom (sol.factorOk) 576 64 = true := by
  decide +kernel

theorem factors_640 : testFrom (sol.factorOk) 640 64 = true := by
  decide +kernel

theorem factors_704 : testFrom (sol.factorOk) 704 64 = true := by
  decide +kernel

theorem factors_768 : testFrom (sol.factorOk) 768 64 = true := by
  decide +kernel

theorem factors_832 : testFrom (sol.factorOk) 832 64 = true := by
  decide +kernel

theorem factors_896 : testFrom (sol.factorOk) 896 64 = true := by
  decide +kernel

theorem factors_960 : testFrom (sol.factorOk) 960 64 = true := by
  decide +kernel

theorem factors0 : Range (fun i => sol.factorOk i = true) 0 1024 :=
  ((((Range.of_test factors_0).append
    (Range.of_test factors_64)).append
    ((Range.of_test factors_128).append
    (Range.of_test factors_192))).append
    (((Range.of_test factors_256).append
    (Range.of_test factors_320)).append
    ((Range.of_test factors_384).append
    (Range.of_test factors_448)))).append
    ((((Range.of_test factors_512).append
    (Range.of_test factors_576)).append
    ((Range.of_test factors_640).append
    (Range.of_test factors_704))).append
    (((Range.of_test factors_768).append
    (Range.of_test factors_832)).append
    ((Range.of_test factors_896).append
    (Range.of_test factors_960))))

end QED.FourLoop.LoopB.NumB.System
