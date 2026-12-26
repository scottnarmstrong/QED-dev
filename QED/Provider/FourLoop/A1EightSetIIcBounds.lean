/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Frozen.FourLoop.A1EightSetIIc
public import QED.FourLoop.Results.CoefficientValues

/-!
# Provider for `QED.FourLoop.a1EightSetIIc_bounds`

The bounds are proved for the constant of the proofs, which equals the approved coefficient
(`QED.FourLoop.Results.CoefficientValues`).
This module must never import the frozen anchor.
-/

@[expose] public section

open QED.FourLoop

namespace QED.Provider.FourLoop

/-- Proof of the frozen theorem `QED.FourLoop.a1EightSetIIc_bounds`. -/
theorem a1EightSetIIc_bounds :
    -0.07345215351888869 < a1EightSetIIc ∧ a1EightSetIIc < -0.07345215351888816 := by
  rw [a1EightSetIIc_eq_value]
  exact ChainPilot.Same.enclosure

end QED.Provider.FourLoop

end
