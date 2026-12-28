/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.SideBoundTest
public import QED.FourLoop.LoopB.NumberJoin
public import QED.FourLoop.LoopB.NumB.Functions
public import QED.FourLoop.LoopB.NumB.Row.Data

/-!
# The stored bounds and the bounds of the functions
-/

@[expose] public section

namespace QED.FourLoop.LoopB.NumB.Row

open QED.FourLoop.Passage QED.FourLoop.Passage.Leg
open QED.FourLoop.LoopB.NumberB (one)
open QED.FourLoop.LoopB.Passage (boundTest)

noncomputable section

/-- **The stored bounds of the row** are not smaller than the proved bounds of the functions. -/
theorem bound_test : ∀ i : Fin N,
    boundTest stored NumB.expB NumB.expPw (one (NumB.label i)) i = true := by
  decide +kernel

end

end QED.FourLoop.LoopB.NumB.Row
