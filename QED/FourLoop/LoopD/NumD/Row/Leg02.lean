/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Passage.RowLegCheck
public import QED.FourLoop.LoopD.NumD.Row.Leg02_0
public import QED.FourLoop.LoopD.NumD.Row.Leg02_1

/-!
# The leg 2 of the row: numbers
-/

@[expose] public section

namespace QED.FourLoop.LoopD.NumD.Row

open QED.FourLoop.Passage QED.FourLoop.Passage.Leg

noncomputable section

/-- The offset with which the leg was written. -/
def off2 : ℕ := 1

/-- The leg. -/
def leg2 : List Block :=
  [b2_0, b2_1]

end

end QED.FourLoop.LoopD.NumD.Row
