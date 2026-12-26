/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Frozen.FourLoop.A1EightSetIIa
public import QED.FourLoop.Results.CoefficientValues

/-!
# Provider for `QED.FourLoop.a1EightSetIIa_bounds`

The bounds are proved for the constant of the proofs, which equals the approved coefficient
(`QED.FourLoop.Results.CoefficientValues`).
This module must never import the frozen anchor.
-/

@[expose] public section

open QED.FourLoop

namespace QED.Provider.FourLoop

/-- Proof of the frozen theorem `QED.FourLoop.a1EightSetIIa_bounds`. -/
theorem a1EightSetIIa_bounds :
    -0.420482262508962276527470333839 < a1EightSetIIa ∧
      a1EightSetIIa < -0.420482262508962276527470333838 := by
  rw [a1EightSetIIa_eq_result]
  exact QFT.Corner.enclosure

end QED.Provider.FourLoop

end
