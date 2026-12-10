/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI1FourScaleResidues
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Photon coefficients at small scale

Remove the powers of the common scale from the affine coefficients.
The resulting polynomials have explicitly positive leading coefficients,
apart from the signed numerator and the vanishing constant-row slope.
-/

public section

namespace QED.ThreeLoopE

/-- Orders of the affine intercept and slope in the small radial scale. -/
@[expose] def i1SmallAffineOrder : Fin 14 → ℕ × ℕ :=
  ![(1, 0), (0, 0), (2, 1), (1, 0), (1, 0), (0, 0), (2, 1),
    (1, 0), (2, 1), (1, 0), (1, 0), (1, 0), (2, 1), (1, 0)]

/-- Affine coefficients with their powers of the small scale removed. -/
@[expose] def i1SmallAffineUnit (a b c d t : ℝ) : Fin 14 → ℝ × ℝ :=
  ![
    (a + b + c + d + t*(a + b)*(c + d),
      t*(a + b) + 1),
    (t*(c + d) + 1,
      1),
    (t*(a*b*c + a*b*d + a*c*d + b*c*d) + (a + c)*(b + d),
      a + c + t*(a*b + a*c + b*c)),
    (b + d + t*(b*c + b*d + c*d),
      t*(b + c) + 1),
    (a + b + c + d + t^2*(a + b)*(c + d)*(a + b + c + d) + t*(a + b + c + d)^2,
      t^2*(a + b)^2 + 2*t*(a + b) + 1),
    (t^2*(c + d)^2 + 2*t*(c + d) + 1,
      0),
    (t^2*(a + b + c + d)*(a*b*c + a*b*d + a*c*d + b*c*d) + t*(a + c)*(b + d)*(a + b + c + d) +
      (a + c)*(b + d),
      a + c + t^2*(a + b)*(a + c)*(b + c) + t*(a + c)*(a + 2*b + c)),
    (b + d + t^2*(b + c)*(b + d)*(c + d) + t*(b + d)*(b + 2*c + d),
      t^2*(b + c)^2 + 2*t*(b + c) + 1),
    (-a*d + b*c,
      c*t*(a + b) + c),
    (b*t*(c + d) + b,
      t*(b + c) + 1),
    (b*t*(c + d) + b + d,
      b*t + 1),
    (a + b + t*(a + b)*(c + d),
      t*(a + b) + 1),
    (a*(b + d) + t*(a*b*c + a*b*d + a*c*d + b*c*d),
      a*t*(b + c) + a),
    (b*t^2*(c + d)*(a + b + c + d) + b + d + t*(a*b + b^2 + 2*b*c + 2*b*d + c*d + d^2),
      t^2*(a + b)*(b + c) + t*(a + 2*b + c) + 1)]

/-- Exact monomial factors in the affine photon table at small scale. -/
theorem i1SmallAffine_eq (a b c d t : ℝ) (i : Fin 14) :
    let k := i1SmallAffineOrder i
    let V := i1SmallAffineUnit a b c d t i
    i1LastAffine (i1ScaleAmplitudePoint t a b c d) i = (t^k.1*V.1,t^k.2*V.2) := by
  fin_cases i
  all_goals
    norm_num [i1LastAffine,i1ScaleAmplitudePoint,i1SmallAffineOrder,i1SmallAffineUnit,
      Prod.mk.injEq]
    first | constructor <;> ring | ring

/-- The non-numerator intercepts have positive leading coefficients. -/
theorem i1SmallAffineUnit_intercept_pos {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) {i : Fin 14} (hi : i ≠ 8) :
    0 < (i1SmallAffineUnit a b c d 0 i).1 := by
  fin_cases i
  all_goals first
    | exact (hi rfl).elim
    | norm_num [i1SmallAffineUnit]
      try positivity

/-- The nonconstant slopes have positive leading coefficients. -/
theorem i1SmallAffineUnit_slope_pos {a c : ℝ} (b d : ℝ) (ha : 0 < a)
    (hc : 0 < c) {i : Fin 14} (hi : i ≠ 5) :
    0 < (i1SmallAffineUnit a b c d 0 i).2 := by
  fin_cases i
  all_goals first
    | exact (hi rfl).elim
    | norm_num [i1SmallAffineUnit]
      try positivity

/-- Normalized intercepts are differentiable along differentiable amplitude paths. -/
theorem differentiableAt_i1SmallAffineUnit_intercept {a b c d : ℝ → ℝ}
    (ha : DifferentiableAt ℝ a 0) (hb : DifferentiableAt ℝ b 0)
    (hc : DifferentiableAt ℝ c 0) (hd : DifferentiableAt ℝ d 0) (i : Fin 14) :
    DifferentiableAt ℝ (fun t => (i1SmallAffineUnit (a t) (b t) (c t) (d t) t i).1) 0 := by
  fin_cases i <;> norm_num [i1SmallAffineUnit] <;> fun_prop

/-- Normalized slopes are differentiable along differentiable amplitude paths. -/
theorem differentiableAt_i1SmallAffineUnit_slope {a b c d : ℝ → ℝ}
    (ha : DifferentiableAt ℝ a 0) (hb : DifferentiableAt ℝ b 0)
    (hc : DifferentiableAt ℝ c 0) (_hd : DifferentiableAt ℝ d 0) (i : Fin 14) :
    DifferentiableAt ℝ (fun t => (i1SmallAffineUnit (a t) (b t) (c t) (d t) t i).2) 0 := by
  fin_cases i <;> norm_num [i1SmallAffineUnit] <;> fun_prop

end QED.ThreeLoopE
