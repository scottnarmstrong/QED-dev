/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.Row.Matrix
public import QED.FourLoop.LoopB.NumB.Row.Leg05

/-!
# The test of a block of the leg 5
-/

@[expose] public section

namespace QED.FourLoop.LoopB.NumB.Row

open QED.FourLoop.Passage QED.FourLoop.Passage.Leg

noncomputable section

theorem res5_1 : withCols 1 cs (fun S => b5_1.farCheck 4 N [] S 512 73768) = true := by
  decide +kernel

end

end QED.FourLoop.LoopB.NumB.Row
