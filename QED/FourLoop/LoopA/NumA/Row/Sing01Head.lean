/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Passage.RowStored
public import QED.FourLoop.LoopA.NumA.Row.Matrix
public import QED.FourLoop.LoopA.NumA.Row.Sing01
public import QED.FourLoop.LoopA.NumA.Row.Leg01
public import QED.FourLoop.LoopA.NumA.Row.Leg02

/-!
# The rows of the test at the point 2 are those of the legs
-/

@[expose] public section

namespace QED.FourLoop.LoopA.NumA.Row

open QED.FourLoop.Passage QED.FourLoop.Passage.Leg
open QED.FourLoop.Passage.Packed (Data)

noncomputable section

/-- The stored rows. -/
def rowsOfSing01 : List (ℕ × ℕ) := Sing01.blocks.flatMap (·.2.2)

theorem colsSing01 : Sing01.blocks.flatMap (·.2.1) = cs := by
  decide +kernel

theorem headSing01L : headCode 1 cs 275 3 rowsOfSing01 N 2550 Sing01.data.n leg1 1 = true := by
  decide +kernel

theorem headSing01R : headCode 1 cs 275 3 rowsOfSing01 N 2550 Sing01.data.n leg2 2 = true := by
  decide +kernel

end

end QED.FourLoop.LoopA.NumA.Row
