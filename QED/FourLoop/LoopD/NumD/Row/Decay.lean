/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Passage.RowLegCheck
public import QED.FourLoop.LoopD.NumD.Functions

/-!
# The decay of the functions at infinity
-/

@[expose] public section

namespace QED.FourLoop.LoopD.NumD.Row

open QED.FourLoop.Passage QED.FourLoop.Passage.Leg

noncomputable section

/-- The decay of the functions. -/
abbrev decay : List (ℕ × ℕ) := QED.FourLoop.LoopD.NumD.decay

end

end QED.FourLoop.LoopD.NumD.Row
