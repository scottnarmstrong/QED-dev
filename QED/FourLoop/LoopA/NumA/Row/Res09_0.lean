/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopA.NumA.Row.Matrix
public import QED.FourLoop.LoopA.NumA.Row.Leg09

/-!
# The test of a block of the leg 9
-/

@[expose] public section

namespace QED.FourLoop.LoopA.NumA.Row

open QED.FourLoop.Passage QED.FourLoop.Passage.Leg

noncomputable section

theorem res9_0 : withCols 1 cs (fun S => b9_0.farCheck 0 N [] S 2550 1876011) = true := by
  decide +kernel

end

end QED.FourLoop.LoopA.NumA.Row
