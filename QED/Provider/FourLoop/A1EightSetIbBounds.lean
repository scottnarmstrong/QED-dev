/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Frozen.FourLoop.A1EightSetIb
public import QED.FourLoop.Results.CoefficientValues

/-!
# Provider for `QED.FourLoop.a1EightSetIb_bounds`

The bounds are proved for the constant of the proofs, which equals the approved coefficient
(`QED.FourLoop.Results.CoefficientValues`).
This module must never import the frozen anchor.
-/

@[expose] public section

open QED.FourLoop

namespace QED.Provider.FourLoop

/-- Proof of the frozen theorem `QED.FourLoop.a1EightSetIb_bounds`. -/
theorem a1EightSetIb_bounds :
    0.01532528290201293 < a1EightSetIb ∧ a1EightSetIb < 0.01532528290201343 := by
  rw [a1EightSetIb_eq_mixed]
  exact ChainPilot.KS.enclosure

end QED.Provider.FourLoop

end
