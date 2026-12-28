/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.StoredSystem
public import QED.FourLoop.LoopA.NumA.Row.Matrix

/-!
# The checks of the system
-/

@[expose] public section

namespace QED.FourLoop.LoopA.NumA.Row

open QED.FourLoop.Passage QED.FourLoop.Passage.Leg
open QED.FourLoop.LoopB.Passage

noncomputable section

theorem sum_ok : withCols 1 cs (fun S => sumTest S 2550 1876011) = true := by
  decide +kernel

theorem incr_ok : withCols 1 cs (fun S => incrs S) = true := by
  decide +kernel

theorem lead_ok : withCols 1 cs (fun S => leadTests N S badList factors) = true := by
  decide +kernel

end

end QED.FourLoop.LoopA.NumA.Row
