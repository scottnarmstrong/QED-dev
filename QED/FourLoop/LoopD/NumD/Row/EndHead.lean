/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Passage.RowStored
public import QED.FourLoop.LoopD.NumD.Row.Matrix
public import QED.FourLoop.LoopD.NumD.Row.End.Test
public import QED.FourLoop.LoopD.NumD.Row.Leg00

/-!
# The rows of the test at the point 0 are those of the legs
-/

@[expose] public section

namespace QED.FourLoop.LoopD.NumD.Row

open QED.FourLoop.Passage QED.FourLoop.Passage.Leg
open QED.FourLoop.Passage.Packed (Data)

noncomputable section

/-- The stored rows. -/
def rowsOfEnd : List (ℕ × ℕ) := End.blocks.flatMap (·.2.2)

theorem colsEnd : End.blocks.flatMap (·.2.1) = cs := by
  decide +kernel

theorem headEnd : headCode 1 cs 1348 6 rowsOfEnd N 222953472 End.data.n leg0 1 = true := by
  decide +kernel

end

end QED.FourLoop.LoopD.NumD.Row
