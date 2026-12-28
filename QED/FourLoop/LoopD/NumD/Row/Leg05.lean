/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Passage.RowLegCheck
public import QED.FourLoop.LoopD.NumD.Row.Leg05_0
public import QED.FourLoop.LoopD.NumD.Row.Leg05_1

/-!
# The leg 5 of the row: numbers
-/

@[expose] public section

namespace QED.FourLoop.LoopD.NumD.Row

open QED.FourLoop.Passage QED.FourLoop.Passage.Leg

noncomputable section

/-- The offset with which the leg was written. -/
def off5 : ℕ := 1

/-- The first coefficient of the row at infinity for the start function, from a block. -/
def first0 : ℤ :=
  751533437299207153679205558636790817000891296844780958219637291116282345245341449911131074759195719213209501104208340994

/-- The first coefficient of the row at infinity for the start function, from a block. -/
def first1 : ℤ :=
  0

/-- The last leg. -/
def legFar : List ((Block × ℕ) × ℤ) :=
  [((b5_0, 2), first0), ((b5_1, 2), first1)]

end

end QED.FourLoop.LoopD.NumD.Row
