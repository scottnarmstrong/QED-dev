/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Frozen.FourLoop.A1EightSetIa
public import QED.FourLoop.Results.CoefficientValues

/-!
# Provider for `QED.FourLoop.a1EightSetIa_bounds`

The bounds are proved for the constant of the proofs, which equals the approved coefficient
(`QED.FourLoop.Results.CoefficientValues`).
This module must never import the frozen anchor.
-/

@[expose] public section

open QED.FourLoop

namespace QED.Provider.FourLoop

/-- Proof of the frozen theorem `QED.FourLoop.a1EightSetIa_bounds`. -/
theorem a1EightSetIa_bounds :
    0.0008768658588899899 < a1EightSetIa ∧ a1EightSetIa < 0.0008768658588899911 := by
  rw [a1EightSetIa_eq_moment]
  exact ChainPilot.eight_bounds

end QED.Provider.FourLoop

end
