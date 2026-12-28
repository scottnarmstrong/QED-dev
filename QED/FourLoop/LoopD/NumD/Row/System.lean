/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Passage.RowStored
public import QED.FourLoop.LoopD.NumD.Row.Matrix

/-!
# The equations of the row, from the stored numbers
-/

@[expose] public section

namespace QED.FourLoop.LoopD.NumD.Row

open QED.FourLoop.Passage QED.FourLoop.Passage.Leg

noncomputable section

/-- The equation of the function `i` is `e i F i' = ∑ j, m i j F j`: the polynomial `e i`. -/
def eqLead (i : Fin N) : List ℤ := Leg.eqLead (cols 1 cs) i

/-- The equation of the function `i` is `e i F i' = ∑ j, m i j F j`: the polynomial `m i j`. -/
def eqCoef (i j : Fin N) : List ℤ := Leg.eqCoef (cols 1 cs) i j

end

end QED.FourLoop.LoopD.NumD.Row
