/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Passage.RowLegCheck
public import QED.FourLoop.LoopD.NumD.Row.Leg03_0
public import QED.FourLoop.LoopD.NumD.Row.Leg03_1

/-!
# The leg 3 of the row: numbers
-/

@[expose] public section

namespace QED.FourLoop.LoopD.NumD.Row

open QED.FourLoop.Passage QED.FourLoop.Passage.Leg

noncomputable section

/-- The offset with which the leg was written. -/
def off3 : ℕ := 1

/-- The leg. -/
def leg3 : List Block :=
  [b3_0, b3_1]

end

end QED.FourLoop.LoopD.NumD.Row
