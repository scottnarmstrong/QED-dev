/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Row.End.Block0
public import QED.FourLoop.LoopC.NumC.Row.End.Block1

/-!
# All tests at the point `x = 10 / 10`
-/

@[expose] public section

namespace QED.FourLoop.LoopC.NumC.Row.End

open QED.FourLoop.Passage QED.FourLoop.Passage.Packed

theorem data_ok : dataCode data 26 416 mult 210 = true := by decide +kernel

/-- All blocks. -/
def blocks : List (ℕ × List ℕ × List (ℕ × ℕ)) :=
  [(107,x0,y0), (103,x1,y1)]

/-- The columns of the system. -/
noncomputable def sys : List Col := cols 1 (blocks.flatMap (·.2.1))

/-- The entries of all rows. -/
noncomputable def ent : List (List (List (List ℤ))) := rows 435 8 (blocks.flatMap (·.2.2))

/-- The data with the multipliers. -/
noncomputable def full : Data := { data with ms := mults 26 416 mult }

/-- **The tests at the singular point.** -/
theorem test : SingTest full 210 sys ent :=
  .of_codes data_ok blocks
    ⟨block0, block1, trivial⟩ (by decide)

end QED.FourLoop.LoopC.NumC.Row.End
