/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Long.Labels
public import QED.FourLoop.LoopC.NumC.Long.Matrix
public import QED.FourLoop.Passage.RowStored

/-!
# The equations with the further functions

The equation of the function `i` is `e i F i' = ∑ j, m i j F j`, with `e = eqLead` and
`m = eqCoef`.
-/

@[expose] public section

namespace QED.FourLoop.LoopC.NumC.Long

open QED.FourLoop.Passage QED.FourLoop.Passage.Leg

noncomputable section

/-- The system. -/
def sys : List Col := cols 1 cs

/-- The leading coefficients of the equations. -/
def eqLead (i : Fin N) : List ℤ := Leg.eqLead sys i

/-- The coefficients of the equations. -/
def eqCoef (i j : Fin N) : List ℤ := Leg.eqCoef sys i j

end

end QED.FourLoop.LoopC.NumC.Long

end
