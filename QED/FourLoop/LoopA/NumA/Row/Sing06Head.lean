/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Passage.RowStored
public import QED.FourLoop.LoopA.NumA.Row.Matrix
public import QED.FourLoop.LoopA.NumA.Row.Sing06
public import QED.FourLoop.LoopA.NumA.Row.Leg06
public import QED.FourLoop.LoopA.NumA.Row.Leg07

/-!
# The rows of the test at the point 7 are those of the legs
-/

@[expose] public section

namespace QED.FourLoop.LoopA.NumA.Row

open QED.FourLoop.Passage QED.FourLoop.Passage.Leg
open QED.FourLoop.Passage.Packed (Data)

noncomputable section

/-- The stored rows. -/
def rowsOfSing06 : List (ℕ × ℕ) := Sing06.blocks.flatMap (·.2.2)

theorem colsSing06 : Sing06.blocks.flatMap (·.2.1) = cs := by
  decide +kernel

theorem headSing06L : headCode 1 cs 273 4 rowsOfSing06 N 2550 Sing06.data.n leg6 1 = true := by
  decide +kernel

theorem headSing06R : headCode 1 cs 273 4 rowsOfSing06 N 2550 Sing06.data.n leg7 2 = true := by
  decide +kernel

end

end QED.FourLoop.LoopA.NumA.Row
