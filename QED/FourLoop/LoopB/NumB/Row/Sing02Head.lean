/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Passage.RowStored
public import QED.FourLoop.LoopB.NumB.Row.Matrix
public import QED.FourLoop.LoopB.NumB.Row.Sing02
public import QED.FourLoop.LoopB.NumB.Row.Leg02
public import QED.FourLoop.LoopB.NumB.Row.Leg03

/-!
# The rows of the test at the point 3 are those of the legs
-/

@[expose] public section

namespace QED.FourLoop.LoopB.NumB.Row

open QED.FourLoop.Passage QED.FourLoop.Passage.Leg
open QED.FourLoop.Passage.Packed (Data)

noncomputable section

/-- The stored rows. -/
def rowsOfSing02 : List (ℕ × ℕ) := Sing02.blocks.flatMap (·.2.2)

theorem colsSing02 : Sing02.blocks.flatMap (·.2.1) = cs := by
  decide +kernel

theorem headSing02L : headCode 1 cs 264 5 rowsOfSing02 N 512 Sing02.data.n leg2 1 = true := by
  decide +kernel

theorem headSing02R : headCode 1 cs 264 5 rowsOfSing02 N 512 Sing02.data.n leg3 3 = true := by
  decide +kernel

end

end QED.FourLoop.LoopB.NumB.Row
