/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Passage.RowLegCheck
public import QED.FourLoop.LoopD.NumD.Row.Leg01_0

/-!
# The leg 1 of the row: numbers
-/

@[expose] public section

namespace QED.FourLoop.LoopD.NumD.Row

open QED.FourLoop.Passage QED.FourLoop.Passage.Leg

noncomputable section

/-- The offset with which the leg was written. -/
def off1 : ℕ := 1

/-- The leg. -/
def leg1 : List Block :=
  [b1_0]

end

end QED.FourLoop.LoopD.NumD.Row
