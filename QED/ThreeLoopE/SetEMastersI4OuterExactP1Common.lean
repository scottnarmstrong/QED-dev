/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4OuterExactCollect
public import QED.ThreeLoopE.SetEMastersI4OuterExactP1FastResolve
public import QED.ThreeLoopE.SetEMastersI4OuterExactRay

/-!
# Set (e), master I₄: clearing the linear-ray denominators
-/

@[expose] public section

namespace QED.ThreeLoopE

/-- The factor y²(1+y)²(1+2y)⁶ multiplying the scalar ray certificates. -/
def i4ExactP1Common : I4ExactPolynomial := [0, 0, 1, 14, 85, 292, 620, 832, 688, 320, 64]

theorem i4_exact_p1_common_ne {y : ℝ} (hy : 0 < y) :
    I4ExactPolynomial.value y i4ExactP1Common ≠ 0 :=
  (i4_exact_poly_value_positive hy (by decide : i4ExactP1Common.positive = true)).ne'

theorem i4_exact_p1_equal_sound {y : ℝ} (hy : 0 < y) {A B : I4ExactFiniteValue}
    (h : i4ExactFiniteEqual i4ExactP1FastResolve i4ExactP1Common A B = true) :
    A.value y = B.value y :=
  i4_exact_finite_equal_sound hy (i4_exact_p1_fast_resolve_sound hy) (i4_exact_p1_common_ne hy) h

end QED.ThreeLoopE

end
