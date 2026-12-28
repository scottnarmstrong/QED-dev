/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Passage.RowLegLowTag
public import QED.FourLoop.Passage.RowStored
public import QED.FourLoop.LoopC.NumC.Row.Matrix
public import QED.FourLoop.LoopC.NumC.Row.Sing02
public import QED.FourLoop.LoopC.NumC.Row.Leg02
public import QED.FourLoop.LoopC.NumC.Row.Leg03

/-!
# The rows of the test at the point 3 are those of the legs
-/

@[expose] public section

namespace QED.FourLoop.LoopC.NumC.Row

open QED.FourLoop.Passage QED.FourLoop.Passage.Leg
open QED.FourLoop.Passage.Packed (Data)

noncomputable section

/-- The stored rows. -/
def rowsOfSing02 : List (ℕ × ℕ) := Sing02.blocks.flatMap (·.2.2)

theorem colsSing02 : Sing02.blocks.flatMap (·.2.1) = cs := by
  decide +kernel

theorem headSing02L_tag : headCodeT 1 cs 426 5 rowsOfSing02 N 256 Sing02.data.n leg2 1 = true := by
  decide +kernel

theorem headSing02L : headCode 1 cs 426 5 rowsOfSing02 N 256 Sing02.data.n leg2 1 = true :=
  headCode_of_tag (O := 1) (X := cs) (v := 426) (k := 5) (Y := rowsOfSing02) (N := N) (m₁ := 256)
    (n := Sing02.data.n) (Bs := leg2) (r := 1) headSing02L_tag

theorem headSing02R_tag : headCodeT 1 cs 426 5 rowsOfSing02 N 256 Sing02.data.n leg3 3 = true := by
  decide +kernel

theorem headSing02R : headCode 1 cs 426 5 rowsOfSing02 N 256 Sing02.data.n leg3 3 = true :=
  headCode_of_tag (O := 1) (X := cs) (v := 426) (k := 5) (Y := rowsOfSing02) (N := N) (m₁ := 256)
    (n := Sing02.data.n) (Bs := leg3) (r := 3) headSing02R_tag

end

end QED.FourLoop.LoopC.NumC.Row
