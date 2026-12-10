/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI1UpperAffine
public import QED.ThreeLoopE.SetEMastersI1FractionPaths

/-!
# Smooth normalized coefficients for a large second adjacent pair

Remove the Laurent powers of the reciprocal second-pair size.
The normalized coefficients have a finite polynomial endpoint table.
-/

public section

namespace QED.ThreeLoopE

/-- Smooth factors after removing the reciprocal second-pair powers. -/
@[expose] def i1SecondLargePhotonUnit (p q u t : ℝ) (i : Fin 14) : ℝ × ℝ :=
  i1UpperSecondAffine (p*u) ((1-p)*u) (1-q) q t i

/-- The normalized affine coefficients at the endpoint. -/
@[expose] def i1SecondLargePhotonLead (p q u : ℝ) : Fin 14 → ℝ × ℝ :=
  let Z := 1+u
  let C := 1-q
  let B := (1-p)*u
  ![(Z,Z),(1,1),(q*C*Z,C*Z),(q*C,C),(Z,Z^2),(1,0),
    (q*C*Z,C^2*Z),(q*C,C^2),(u*(1-p-q),C*Z),(B,C),(B+q,B+1),
    (u,Z),(q*C*u,p*u*C),(B+q,C*Z)]

/-- The normalized coefficients take the stated values at zero. -/
theorem i1SecondLargePhotonUnit_zero (p q u : ℝ) (i : Fin 14) :
    i1SecondLargePhotonUnit p q u 0 i = i1SecondLargePhotonLead p q u i := by
  fin_cases i
  all_goals norm_num [i1SecondLargePhotonUnit,i1UpperSecondAffine,i1SecondLargePhotonLead,
    Prod.mk.injEq]
  all_goals first | constructor <;> ring | ring
  all_goals exact Or.inl trivial

private theorem i1SecondLarge_normalize {t x y : ℝ} {n : ℕ} (ht : t ≠ 0)
    (h : t^n*x = y) : x = t^(-(n : ℤ))*y := by
  rw [zpow_neg,zpow_natCast,mul_comm (t^n)⁻¹ y,←div_eq_mul_inv]
  exact (eq_div_iff (pow_ne_zero _ ht)).2 ((mul_comm _ _).trans h)

/-- Recover the raw photon coefficients by multiplying by the Laurent powers. -/
theorem i1SecondLargePhotonAffine_eq {p q u t : ℝ} (ht : t ≠ 0) (i : Fin 14) :
    let k := i1UpperSecondAffineOrder i
    let B := i1SecondLargePhotonUnit p q u t i
    i1LastAffine (i1FractionPairs p q u (1/t)) i =
      (t^(-(k.1 : ℤ))*B.1, t^(-(k.2 : ℤ))*B.2) := by
  have E : i1FractionPairs p q u (1/t) =
      i1ScaleAmplitudePoint 1 (p*u) ((1-p)*u) ((1-q)/t) (q/t) := by
    funext j
    fin_cases j <;> norm_num [i1FractionPairs,i1ScaleAmplitudePoint,div_eq_mul_inv]
  rw [E]
  apply Prod.ext
  · exact i1SecondLarge_normalize ht (i1UpperSecond_intercept ht i)
  · exact i1SecondLarge_normalize ht (i1UpperSecond_slope ht i)

/-- The normalized intercept is differentiable at zero along a smooth finite-pair path. -/
theorem differentiableAt_i1SecondLargePhotonUnit_intercept {p q : ℝ} {u : ℝ → ℝ}
    (hu : DifferentiableAt ℝ u 0) (i : Fin 14) :
    DifferentiableAt ℝ (fun t => (i1SecondLargePhotonUnit p q (u t) t i).1) 0 := by
  fin_cases i <;> norm_num [i1SecondLargePhotonUnit,i1UpperSecondAffine] <;> fun_prop

/-- The normalized slope is differentiable at zero along a smooth finite-pair path. -/
theorem differentiableAt_i1SecondLargePhotonUnit_slope {p q : ℝ} {u : ℝ → ℝ}
    (hu : DifferentiableAt ℝ u 0) (i : Fin 14) :
    DifferentiableAt ℝ (fun t => (i1SecondLargePhotonUnit p q (u t) t i).2) 0 := by
  fin_cases i <;> norm_num [i1SecondLargePhotonUnit,i1UpperSecondAffine] <;> fun_prop

end QED.ThreeLoopE
