/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Frozen.ThreeLoop.KappaFour
public import QED.Frozen.ThreeLoop.PiHatFour
public import QED.Frozen.ThreeLoop.PiHatTwo

@[expose] public section

namespace QED.ThreeLoop

/-- (Mu₄) The coefficient of `(α/π)³` from the 18 vacuum-polarization diagrams with a heavy lepton
of mass `m_ℓ`, `y = m_e/m_ℓ`: the fourth-order insertion (3 diagrams), the heavy bubble in the
fourth-order vertex, the mixed chains included (12 + 2 diagrams), and the chain of two heavy bubbles
(1 diagram). -/
noncomputable def a2SixVac (y : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, ((1 - x) * piHatFour (y ^ 2 * (x ^ 2 / (1 - x))) +
    kappaFour x * piHatTwo (y ^ 2 * (x ^ 2 / (1 - x))) +
    (1 - x) * piHatTwo (y ^ 2 * (x ^ 2 / (1 - x))) ^ 2)

end QED.ThreeLoop

end
