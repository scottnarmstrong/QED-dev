/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4Def

/-!
# Set (e), master I₄: normalization of the coefficient constants

The real constants obtained after integrating the harmonic ray
densities are written in the normalization of the projective factor.
-/

@[expose] public section

open Real QED.Polylog QED.ThreeLoopD

namespace QED.ThreeLoopE

theorem i4_p1_coefficient_value :
    ((2 * (3 * zeta3 - 7 * π ^ 4 / 60 + π ^ 2 / 2) : ℝ) : ℂ) = i4P1 := by
  push_cast
  unfold i4P1
  ring

theorem i4_p2_coefficient_value :
    ((-5 * π ^ 2 * zeta3 - 41 * π ^ 4 / 30 + 132 * zeta5 - 36 * zeta3 + 14 * π ^ 2 :
      ℝ) : ℂ) = i4P2 := by
  push_cast
  unfold i4P2 laportaC1 laportaC2
  ring

end QED.ThreeLoopE

end
