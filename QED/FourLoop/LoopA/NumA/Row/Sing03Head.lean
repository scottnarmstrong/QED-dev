/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Passage.RowStored
public import QED.FourLoop.LoopA.NumA.Row.Matrix
public import QED.FourLoop.LoopA.NumA.Row.Sing03
public import QED.FourLoop.LoopA.NumA.Row.Leg03
public import QED.FourLoop.LoopA.NumA.Row.Leg04

/-!
# The rows of the test at the point 4 are those of the legs
-/

@[expose] public section

namespace QED.FourLoop.LoopA.NumA.Row

open QED.FourLoop.Passage QED.FourLoop.Passage.Leg
open QED.FourLoop.Passage.Packed (Data)

noncomputable section

/-- The stored rows. -/
def rowsOfSing03 : List (ℕ × ℕ) := Sing03.blocks.flatMap (·.2.2)

theorem colsSing03 : Sing03.blocks.flatMap (·.2.1) = cs := by
  decide +kernel

theorem headSing03L : headCode 1 cs 449 11 rowsOfSing03 N 2550 Sing03.data.n leg3 1 = true := by
  decide +kernel

theorem headSing03R : headCode 1 cs 449 11 rowsOfSing03 N 2550 Sing03.data.n leg4 6 = true := by
  decide +kernel

end

end QED.FourLoop.LoopA.NumA.Row
