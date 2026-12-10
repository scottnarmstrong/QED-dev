/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI1UpperAffine
public import QED.ThreeLoopE.SetEMastersI1FractionPaths

/-!
# Smooth normalized coefficients for a large first adjacent pair

The intercept and slope of each row have equal reciprocal-scale
orders. Their quotient is thus a quotient of smooth functions at
zero. For the outside roots and logarithm rows the endpoint ratio
is one plus the finite pair size.
-/

public section

namespace QED.ThreeLoopE

/-- Smooth factors after removing the reciprocal first-pair powers. -/
@[expose] def i1FirstLargePhotonUnit (p q v t : ℝ) (i : Fin 14) : ℝ × ℝ :=
  i1UpperFirstAffine p (1-p) ((1-q)*v) (q*v) t i

/-- Endpoint values of the normalized photon slopes. -/
@[expose] def i1FirstLargeSlopeLead (p q v : ℝ) : Fin 14 → ℝ :=
  ![1, 1, p*(1-p), 1-p, 1, 0, p*(1-p), (1-p)^2, (1-q)*v,
    1-p, 1-p, 1, p*(1-p), 1-p]

/-- At the first-large-pair endpoint both components of the row have the same order. -/
theorem i1UpperFirstAffineOrder_eq (i : Fin 14) :
    (i1UpperFirstAffineOrder i).2 = (i1UpperFirstAffineOrder i).1 := by
  fin_cases i <;> rfl

/-- The normalized pair has the stated leading coefficients at the endpoint. -/
theorem i1FirstLargePhotonUnit_zero (p q v : ℝ) (i : Fin 14) :
    i1FirstLargePhotonUnit p q v 0 i =
      (if i=5 then (1+v)^2 else if i=8 then v*(1-p-q)
        else (1+v)*i1FirstLargeSlopeLead p q v i,
      i1FirstLargeSlopeLead p q v i) := by
  fin_cases i
  all_goals
    norm_num [i1FirstLargePhotonUnit, i1UpperFirstAffine, i1FirstLargeSlopeLead, Prod.mk.injEq]
    try ring

/-- Recover the raw photon coefficients by multiplying by the common Laurent monomial. -/
theorem i1FirstLargePhotonAffine_eq {p q v t : ℝ} (ht : t ≠ 0) (i : Fin 14) :
    let k : ℤ := (i1UpperFirstAffineOrder i).1
    let B := i1FirstLargePhotonUnit p q v t i
    i1LastAffine (i1FractionPairs p q (1/t) v) i =
      (t^(-k)*B.1, t^(-k)*B.2) := by
  let k := (i1UpperFirstAffineOrder i).1
  let B := i1FirstLargePhotonUnit p q v t i
  have E : i1FractionPairs p q (1/t) v =
      i1ScaleAmplitudePoint 1 (p/t) ((1-p)/t) ((1-q)*v) (q*v) := by
    funext j
    fin_cases j <;> norm_num [i1FractionPairs,i1ScaleAmplitudePoint,div_eq_mul_inv]
  have h₁ := i1UpperFirst_intercept (a := p) (b := 1-p) (c := (1-q)*v) (d := q*v) ht i
  have h₂ := i1UpperFirst_slope (a := p) (b := 1-p) (c := (1-q)*v) (d := q*v) ht i
  rw [i1UpperFirstAffineOrder_eq] at h₂
  rw [E]
  apply Prod.ext
  · change _ = t^(- (k : ℤ))*B.1
    rw [zpow_neg,zpow_natCast,mul_comm (t^k)⁻¹ B.1,←div_eq_mul_inv]
    exact (eq_div_iff (pow_ne_zero _ ht)).2 ((mul_comm _ _).trans h₁)
  · change _ = t^(- (k : ℤ))*B.2
    rw [zpow_neg,zpow_natCast,mul_comm (t^k)⁻¹ B.2,←div_eq_mul_inv]
    exact (eq_div_iff (pow_ne_zero _ ht)).2 ((mul_comm _ _).trans h₂)

/-- The normalized intercept is differentiable at zero along a smooth finite-pair path. -/
theorem differentiableAt_i1FirstLargePhotonUnit_intercept {p q : ℝ} {v : ℝ → ℝ}
    (hv : DifferentiableAt ℝ v 0) (i : Fin 14) :
    DifferentiableAt ℝ (fun t => (i1FirstLargePhotonUnit p q (v t) t i).1) 0 := by
  fin_cases i <;> norm_num [i1FirstLargePhotonUnit,i1UpperFirstAffine] <;> fun_prop

/-- The normalized slope is differentiable at zero along a smooth finite-pair path. -/
theorem differentiableAt_i1FirstLargePhotonUnit_slope {p q : ℝ} {v : ℝ → ℝ}
    (hv : DifferentiableAt ℝ v 0) (i : Fin 14) :
    DifferentiableAt ℝ (fun t => (i1FirstLargePhotonUnit p q (v t) t i).2) 0 := by
  fin_cases i <;> norm_num [i1FirstLargePhotonUnit,i1UpperFirstAffine] <;> fun_prop

end QED.ThreeLoopE
