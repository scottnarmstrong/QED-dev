/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI1FourScaleResidues
public import QED.ThreeLoopE.SetEMastersI1ScaleMobius

/-!
# The quadratic logarithm in the scale ratio

The intercept of the last affine polynomial in the denominator
determinant has a quadratic factor in the scale. In crossed-pair
fractions its discriminant is affine in the first pair sum.
-/

public section

open Real

namespace QED.ThreeLoopE

/-- The nonnegative square root in the intercept at index six. -/
@[expose] noncomputable def i1CrossedPairSqrt (u x y : ℝ) : ℝ :=
  sqrt (u*(2*x-1)^2+(1-u)*(2*y-1)^2)

/-- The quadratic coefficient after removing the monomial from the intercept at index six. -/
@[expose] def i1CrossedPairQuadraticCoeff (u x y : ℝ) : ℝ :=
  u*x*(1-x)+(1-u)*y*(1-y)

/-- The discriminant of the quadratic equals the square of the crossed-pair root. -/
theorem i1CrossedPairSqrt_sq {u x y : ℝ} (hu : 0 ≤ u) (hv : u ≤ 1) :
    i1CrossedPairSqrt u x y ^ 2 = 1-4*i1CrossedPairQuadraticCoeff u x y := by
  rw [i1CrossedPairSqrt, Real.sq_sqrt (by positivity)]
  unfold i1CrossedPairQuadraticCoeff
  ring

/-- The crossed-pair sum can be recovered rationally from the square root. -/
theorem i1CrossedPairSqrt_inv {u x y : ℝ} (hu : 0 ≤ u) (hv : u ≤ 1)
    (hxy : (2*x-1)^2 ≠ (2*y-1)^2) :
    (i1CrossedPairSqrt u x y^2-(2*y-1)^2)/((2*x-1)^2-(2*y-1)^2) = u := by
  rw [i1CrossedPairSqrt, Real.sq_sqrt (by positivity)]
  apply (div_eq_iff (sub_ne_zero.mpr hxy)).mpr
  ring

/-- The intercept at index six in the crossed-pair scale. -/
theorem i1CrossedPairIntercept_six (s u x y : ℝ) :
    let a := u*x
    let b := (1-u)*y
    let c := u*(1-x)
    let d := (1-u)*(1-y)
    (i1LastAffine (i1ScaleAmplitudePoint s a b c d) 6).1 =
      s^2*u*(1-u)*(1+s+s^2*i1CrossedPairQuadraticCoeff u x y) := by
  norm_num [i1LastAffine, i1ScaleAmplitudePoint, i1CrossedPairQuadraticCoeff]
  ring

/-- Factor the scale quadratic with two real coefficients. -/
theorem i1CrossedPairQuadratic_factor {u x y : ℝ} (hu : 0 ≤ u) (hv : u ≤ 1) (s : ℝ) :
    let r := i1CrossedPairSqrt u x y
    1+s+s^2*i1CrossedPairQuadraticCoeff u x y =
      (1+s*(1+r)/2)*(1+s*(1-r)/2) := by
  let r := i1CrossedPairSqrt u x y
  have E : 4*i1CrossedPairQuadraticCoeff u x y = 1-r^2 := by
    have H := i1CrossedPairSqrt_sq (x := x) (y := y) hu hv
    change r^2 = _ at H
    linarith
  change _ = (1+s*(1+r)/2)*(1+s*(1-r)/2)
  rw [show i1CrossedPairQuadraticCoeff u x y = (1-r^2)/4 by linarith]
  ring

/-- After clearing the common inverse-scale denominator both factors are affine in the ratio. -/
theorem i1CrossedPairRatioQuadratic_factor {u x y : ℝ} (hu : 0 ≤ u) (hv : u ≤ 1)
    (a d α β z : ℝ) (hz : z*β-α ≠ 0) :
    let r := i1CrossedPairSqrt u x y
    let H := z*β-α
    let s := i1ScaleMobiusInv a d α β z
    H^2*(1+s+s^2*i1CrossedPairQuadraticCoeff u x y) =
      (H+(a-z*d)*(1+r)/2)*(H+(a-z*d)*(1-r)/2) := by
  dsimp only
  rw [i1CrossedPairQuadratic_factor hu hv]
  unfold i1ScaleMobiusInv
  field_simp [hz]

end QED.ThreeLoopE
