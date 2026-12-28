/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Row.Matrix
public import QED.FourLoop.LoopC.NumC.Row.Leg00

/-!
# The test of a block of the leg 0
-/

@[expose] public section

namespace QED.FourLoop.LoopC.NumC.Row

open QED.FourLoop.Passage QED.FourLoop.Passage.Leg

noncomputable section

theorem res0_0 : withCols 1 cs (fun S => b0_0.finCheck N [] S 256 31395) = true := by
  decide +kernel

end

end QED.FourLoop.LoopC.NumC.Row
