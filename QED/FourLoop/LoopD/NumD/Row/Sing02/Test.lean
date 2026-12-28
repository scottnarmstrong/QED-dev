/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopD.NumD.Row.Sing02.Block0
public import QED.FourLoop.LoopD.NumD.Row.Sing02.Block1
public import QED.FourLoop.LoopD.NumD.Row.Sing02.Block2
public import QED.FourLoop.LoopD.NumD.Row.Sing02.Block3
public import QED.FourLoop.LoopD.NumD.Row.Sing02.Block4
public import QED.FourLoop.LoopD.NumD.Row.Sing02.Block5
public import QED.FourLoop.LoopD.NumD.Row.Sing02.Block6
public import QED.FourLoop.LoopD.NumD.Row.Sing02.Block7
public import QED.FourLoop.LoopD.NumD.Row.Sing02.Block8
public import QED.FourLoop.LoopD.NumD.Row.Sing02.Block9
public import QED.FourLoop.LoopD.NumD.Row.Sing02.Block10
public import QED.FourLoop.LoopD.NumD.Row.Sing02.Block11

/-!
# All tests at the point `x = 40 / 10`
-/

@[expose] public section

namespace QED.FourLoop.LoopD.NumD.Row.Sing02

open QED.FourLoop.Passage QED.FourLoop.Passage.Packed

theorem data_ok : dataCode data 9 2 mult 299 = true := by decide +kernel

/-- All blocks. -/
def blocks : List (ℕ × List ℕ × List (ℕ × ℕ)) :=
  [(8,x0,y0), (8,x1,y1), (8,x2,y2), (9,x3,y3), (11,x4,y4), (10,x5,y5), (16,x6,y6), (21,x7,y7),
   (24,x8,y8), (35,x9,y9), (52,x10,y10), (97,x11,y11)]

/-- The columns of the system. -/
noncomputable def sys : List Col := cols 1 (blocks.flatMap (·.2.1))

/-- The entries of all rows. -/
noncomputable def ent : List (List (List (List ℤ))) := rows 348 7 (blocks.flatMap (·.2.2))

/-- The data with the multipliers. -/
noncomputable def full : Data := { data with ms := mults 9 2 mult }

/-- **The tests at the singular point.** -/
theorem test : SingTest full 299 sys ent :=
  .of_codes data_ok blocks
    ⟨block0, block1, block2, block3, block4, block5, block6, block7, block8, block9, block10,
      block11, trivial⟩ (by decide)

end QED.FourLoop.LoopD.NumD.Row.Sing02
