/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Frozen.ThreeLoop.PiHatTwo

@[expose] public section

namespace QED.ThreeLoop

/-- (Mu₅) The coefficient of `(α/π)³` from the two chains with one bubble of each of two heavy
leptons. -/
noncomputable def a3Six (y z : ℝ) : ℝ :=
  2 * ∫ x in (0 : ℝ)..1, (1 - x) * piHatTwo (y ^ 2 * (x ^ 2 / (1 - x))) *
    piHatTwo (z ^ 2 * (x ^ 2 / (1 - x)))

end QED.ThreeLoop

end
