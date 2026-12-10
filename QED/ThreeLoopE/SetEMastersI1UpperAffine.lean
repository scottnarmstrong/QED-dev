/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI1FourScaleResidues

/-!
# Photon coefficients at reciprocal adjacent-pair scale

Multiplying each intercept and slope by its listed reciprocal-scale
power gives a polynomial that extends to the endpoint at zero.
-/

public section

namespace QED.ThreeLoopE

/-- Powers of the reciprocal first-pair size removed from the affine coefficients. -/
@[expose] def i1UpperFirstAffineOrder : Fin 14 → ℕ × ℕ :=
  ![(1, 1), (0, 0), (2, 2), (1, 1), (2, 2), (0, 0), (3, 3),
    (2, 2), (1, 1), (1, 1), (1, 1), (1, 1), (2, 2), (2, 2)]

/-- Normalized coefficients when the first adjacent pair diverges. -/
@[expose] def i1UpperFirstAffine (a b c d t : ℝ) : Fin 14 → ℝ × ℝ :=
  ![
    (t*(c + d) + (a + b)*(c + d + 1),
      a + b + t),
    (c + d + 1,
      1),
    (a*b*(c + d + 1) + c*d*t^2 + t*(a*c*d + a*d + b*c*d + b*c),
      a*b + c*t^2 + t*(a*c + a + b*c)),
    (b*(c + d + 1) + d*t*(c + 1),
      b + t*(c + 1)),
    (t^2*(c + d)*(c + d + 1) + t*(a + b)*(c + d + 1)^2 + (a + b)^2*(c + d + 1),
      t^2 + 2*t*(a + b) + (a + b)^2),
    ((c + d + 1)^2,
      0),
    (a*b*(a + b)*(c + d + 1) + c*d*t^3*(c + d + 1) + t^2*(c + d + 1)*(a*c*d + a*d + b*c*d + b*c)
      + t*(a^2*c*d + a^2*d + a*b*c^2 + 4*a*b*c*d + 2*a*b*c + a*b*d^2 + 2*a*b*d + a*b + b^2*c*d +
      b^2*c),
      a*b*(a + b) + c*t^3*(c + 1) + t^2*(a*c^2 + 2*a*c + a + b*c^2 + 2*b*c) + t*(a^2*c + a^2 +
      2*a*b*c + 2*a*b + b^2*c)),
    (b^2*(c + d + 1) + b*t*(c + d + 1)^2 + d*t^2*(c + 1)*(c + d + 1),
      b^2 + 2*b*t*(c + 1) + t^2*(c + 1)^2),
    (-a*d + b*c,
      c*t + c*(a + b)),
    (b*(c + d + 1),
      b + t*(c + 1)),
    (b*(c + d + 1) + d*t,
      b + t),
    ((a + b)*(c + d + 1),
      a + b + t),
    (a*b*(c + d + 1) + d*t*(a*c + a + b*c),
      a*b + a*t*(c + 1)),
    (b*t*(c + d + 1)^2 + b*(a + b)*(c + d + 1) + d*t^2*(c + d + 1),
      b*(a + b) + t^2*(c + 1) + t*(a*c + a + b*c + 2*b))]
/-- Powers of the reciprocal second-pair size removed from the affine coefficients. -/
@[expose] def i1UpperSecondAffineOrder : Fin 14 → ℕ × ℕ :=
  ![(1, 0), (1, 0), (2, 1), (2, 1), (2, 0), (2, 0), (3, 2),
    (3, 2), (1, 1), (1, 1), (1, 0), (1, 0), (2, 1), (2, 1)]

/-- Normalized coefficients when the second adjacent pair diverges. -/
@[expose] def i1UpperSecondAffine (a b c d t : ℝ) : Fin 14 → ℝ × ℝ :=
  ![
    (t*(a + b) + (c + d)*(a + b + 1),
      a + b + 1),
    (c + d + t,
      1),
    (a*b*t^2 + c*d*(a + b + 1) + t*(a*b*c + a*b*d + a*d + b*c),
      a*t*(b + 1) + c*(a + b + 1)),
    (b*t^2 + c*d + t*(b*c + b*d + d),
      c + t*(b + 1)),
    (t^2*(a + b)*(a + b + 1) + t*(c + d)*(a + b + 1)^2 + (c + d)^2*(a + b + 1),
      (a + b + 1)^2),
    (t^2 + 2*t*(c + d) + (c + d)^2,
      0),
    (a*b*t^3*(a + b + 1) + c*d*(c + d)*(a + b + 1) + t^2*(a + b + 1)*(a*b*c + a*b*d + a*d + b*c)
      + t*(a^2*c*d + a*b*c^2 + 4*a*b*c*d + a*b*d^2 + 2*a*c*d + a*d^2 + b^2*c*d + b*c^2 + 2*b*c*d
      + c*d),
      a*t^2*(b + 1)*(a + b + 1) + c^2*(a + b + 1) + c*t*(a + b + 1)^2),
    (b*t^3*(b + 1) + c*d*(c + d) + t^2*(b^2*c + b^2*d + 2*b*c + 2*b*d + d) + t*(b*c^2 + 2*b*c*d +
      b*d^2 + 2*c*d + d^2),
      c^2 + 2*c*t*(b + 1) + t^2*(b + 1)^2),
    (-a*d + b*c,
      c*(a + b + 1)),
    (b*t + b*(c + d),
      c + t*(b + 1)),
    (b*c + b*d + b*t + d,
      b + 1),
    (t*(a + b) + (a + b)*(c + d),
      a + b + 1),
    (a*b*t^2 + a*t*(b*c + b*d + d) + c*d*(a + b),
      a*c + a*t*(b + 1)),
    (b*t^2*(a + b + 1) + t*(a*b*c + a*b*d + b^2*c + b^2*d + 2*b*c + 2*b*d + d) + (c + d)*(b*c +
      b*d + d),
      c*(a + b + 1) + t*(b + 1)*(a + b + 1))]

/-- The normalized intercept at reciprocal first-pair scale. -/
theorem i1UpperFirst_intercept {t a b c d : ℝ} (ht : t ≠ 0) (i : Fin 14) :
    t^(i1UpperFirstAffineOrder i).1 *
        (i1LastAffine (i1ScaleAmplitudePoint 1 (a/t) (b/t) c d) i).1 =
      (i1UpperFirstAffine a b c d t i).1 := by
  fin_cases i
  all_goals
    norm_num [i1UpperFirstAffine, i1UpperFirstAffineOrder,
      i1ScaleAmplitudePoint, i1LastAffine]
    try field_simp [ht]
    try ring

/-- The normalized slope at reciprocal first-pair scale. -/
theorem i1UpperFirst_slope {t a b c d : ℝ} (ht : t ≠ 0) (i : Fin 14) :
    t^(i1UpperFirstAffineOrder i).2 *
        (i1LastAffine (i1ScaleAmplitudePoint 1 (a/t) (b/t) c d) i).2 =
      (i1UpperFirstAffine a b c d t i).2 := by
  fin_cases i
  all_goals
    norm_num [i1UpperFirstAffine, i1UpperFirstAffineOrder,
      i1ScaleAmplitudePoint, i1LastAffine]
    try field_simp [ht]
    try ring

/-- The normalized intercept at reciprocal second-pair scale. -/
theorem i1UpperSecond_intercept {t a b c d : ℝ} (ht : t ≠ 0) (i : Fin 14) :
    t^(i1UpperSecondAffineOrder i).1 *
        (i1LastAffine (i1ScaleAmplitudePoint 1 a b (c/t) (d/t)) i).1 =
      (i1UpperSecondAffine a b c d t i).1 := by
  fin_cases i
  all_goals
    norm_num [i1UpperSecondAffine, i1UpperSecondAffineOrder,
      i1ScaleAmplitudePoint, i1LastAffine]
    try field_simp [ht]
    try ring

/-- The normalized slope at reciprocal second-pair scale. -/
theorem i1UpperSecond_slope {t a b c d : ℝ} (ht : t ≠ 0) (i : Fin 14) :
    t^(i1UpperSecondAffineOrder i).2 *
        (i1LastAffine (i1ScaleAmplitudePoint 1 a b (c/t) (d/t)) i).2 =
      (i1UpperSecondAffine a b c d t i).2 := by
  fin_cases i
  all_goals
    norm_num [i1UpperSecondAffine, i1UpperSecondAffineOrder,
      i1ScaleAmplitudePoint, i1LastAffine]
    try field_simp [ht]
    try ring

end QED.ThreeLoopE
