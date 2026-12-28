/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Passage.RowLegLowTag
public import QED.FourLoop.Passage.RowStored
public import QED.FourLoop.LoopC.NumC.Row.Matrix
public import QED.FourLoop.LoopC.NumC.Row.End.Test
public import QED.FourLoop.LoopC.NumC.Row.Leg00

/-!
# The rows of the test at the point 0 are those of the legs
-/

@[expose] public section

namespace QED.FourLoop.LoopC.NumC.Row

open QED.FourLoop.Passage QED.FourLoop.Passage.Leg
open QED.FourLoop.Passage.Packed (Data)

noncomputable section

/-- The stored rows. -/
def rowsOfEnd : List (ℕ × ℕ) := End.blocks.flatMap (·.2.2)

theorem colsEnd : End.blocks.flatMap (·.2.1) = cs := by
  decide +kernel

theorem headEnd_tag : headCodeT 1 cs 435 8 rowsOfEnd N 256 End.data.n leg0 1 = true := by
  decide +kernel

theorem headEnd : headCode 1 cs 435 8 rowsOfEnd N 256 End.data.n leg0 1 = true :=
  headCode_of_tag (O := 1) (X := cs) (v := 435) (k := 8) (Y := rowsOfEnd) (N := N) (m₁ := 256)
    (n := End.data.n) (Bs := leg0) (r := 1) headEnd_tag

end

end QED.FourLoop.LoopC.NumC.Row
