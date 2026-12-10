/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI1FractionParts
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# The polynomial vector field for the adjusted scale density

Changing back from scale ratio to scale removes the inverse gap
from the derivative of the positive scale at fixed ratio. The
resulting differentiation operator is affine in the scale.
-/

public section

open Set Real

namespace QED.ThreeLoopE

/-- The gap and the inverse scale denominator are related by the affine second scale factor. -/
theorem i1FractionScale_gap {A p q z : ℝ} (hW : A*(1-A) ≠ 0)
    (hQ : i1RatioDenominator p q z ≠ 0) :
    let s := i1FractionScale ![p,q] z A
    let W := A*(1-A)
    let M := (1-A)*q+W*(1-p)*s
    i1RatioDenominator p q z*M = A*p*(1-p)-(1-A)*q*(1-q) := by
  let Q := i1RatioDenominator p q z
  let W := A*(1-A)
  change Q*((1-A)*q+W*(1-p)*((A*p-z*(1-A)*q)/(W*Q))) = _
  field_simp [show W ≠ 0 from hW, show Q ≠ 0 from hQ]
  dsimp only [Q,i1RatioDenominator]
  ring

/-- The fixed-ratio scale derivative has an affine numerator in the scale. -/
theorem hasDerivAt_i1FractionScale_affine {A p q z : ℝ} (hW : A*(1-A) ≠ 0)
    (hQ : i1RatioDenominator p q z ≠ 0) (hH : A*p*(1-p)-(1-A)*q*(1-q) ≠ 0) :
    let s := i1FractionScale ![p,q] z A
    let W := A*(1-A)
    let T := p*(1-p)+q*(1-q)
    let H := A*p*(1-p)-(1-A)*q*(1-q)
    HasDerivAt (i1FractionScale ![p,q] z) ((p*q+(W*T-(1-2*A)*H)*s)/(W*H)) A := by
  let Q := i1RatioDenominator p q z
  let W := A*(1-A)
  let T := p*(1-p)+q*(1-q)
  let H := A*p*(1-p)-(1-A)*q*(1-q)
  let s := i1FractionScale ![p,q] z A
  let L := A*p+W*(1-q)*s
  let M := (1-A)*q+W*(1-p)*s
  have hn : HasDerivAt (fun x : ℝ => x*p-z*(1-x)*q) (p+z*q) A := by
    have H := ((hasDerivAt_id' A).mul_const p).sub
      (((hasDerivAt_id' A).const_sub 1).const_mul z |>.mul_const q)
    refine H.congr_deriv ?_
    ring
  have hd : HasDerivAt (fun x : ℝ => x*(1-x)*Q) ((1-2*A)*Q) A := by
    have H := ((hasDerivAt_id' A).mul ((hasDerivAt_id' A).const_sub 1)).mul_const Q
    refine H.congr_deriv ?_
    ring
  have hD : W*Q ≠ 0 := mul_ne_zero hW hQ
  have hS : s*(W*Q) = A*p-z*(1-A)*q := by
    change ((A*p-z*(1-A)*q)/(W*Q))*(W*Q) = _
    exact div_mul_cancel₀ _ hD
  have hL : L = z*M := by
    unfold L M
    have H' : (A*p+W*(1-q)*s)-z*((1-A)*q+W*(1-p)*s) =
        (A*p-z*(1-A)*q)-s*(W*Q) := by
      unfold Q i1RatioDenominator
      ring
    rw [hS, sub_self] at H'
    exact sub_eq_zero.mp H'
  have hM : Q*M = H := i1FractionScale_gap hW hQ
  have hm : (p+z*q)*M = p*q+W*T*s := by
    rw [add_mul, mul_assoc z q M, mul_left_comm z q M, ← hL]
    unfold L M T
    ring
  have HD := hn.fun_div hd hD
  change HasDerivAt (i1FractionScale ![p,q] z) ((p*q+(W*T-(1-2*A)*H)*s)/(W*H)) A
  apply HD.congr_deriv
  change ((p+z*q)*(W*Q)-(A*p-z*(1-A)*q)*((1-2*A)*Q))/(W*Q)^2 = _
  rw [← hS]
  calc
    _ = (p+z*q-s*((1-2*A)*Q))/(W*Q) := by field_simp [hD]
    _ = (((p+z*q)*M)-s*((1-2*A)*H))/(W*H) := by
      rw [← hM]
      have hM' : M ≠ 0 := by
        intro h
        rw [h,mul_zero] at hM
        exact hH hM.symm
      field_simp [hW,hQ,hM']
    _ = _ := by rw [hm]; ring

private theorem i1AnchoredReciprocal {c T H D P N : ℝ} (ht : T ≠ 0) (hh : H ≠ 0)
    (hd : D ≠ 0) (he : H*P-D=T*N) :
    -c/(T*H) - (-c/(T*(D/P))) = c*N/(D*H) := by
  calc
    _ = c*(H*P-D)/(T*D*H) := by
      field_simp [ht,hh,hd]
      ring
    _ = _ := by
      rw [he]
      field_simp [ht,hh,hd]

/-- Subtracting the value at zero radial scale removes the slope of the gap. -/
theorem i1FourFractionWeightPrim_sub_threshold {p q z A : ℝ} (hpq : p*q ≠ 0) (hP : p+z*q ≠ 0)
    (hQ : i1RatioDenominator p q z ≠ 0) (hH : A*p*(1-p)-(1-A)*q*(1-q) ≠ 0)
    (hT : p*(1-p)+q*(1-q) ≠ 0) :
    let Q := i1RatioDenominator p q z
    let H := A*p*(1-p)-(1-A)*q*(1-q)
    let v : Fin 2 → ℝ := ![p,q]
    i1FourFractionWeightPrim v z A -
      i1FourFractionWeightPrim v z (i1AdjacentRatioThreshold p q z) =
        |Q| * (A*p-z*(1-A)*q)/(2*(z-1)*p*q*Q*H) := by
  let Q := i1RatioDenominator p q z
  let H := A*p*(1-p)-(1-A)*q*(1-q)
  let T := p*(1-p)+q*(1-q)
  let A₀ := i1AdjacentRatioThreshold p q z
  let H₀ := A₀*p*(1-p)-(1-A₀)*q*(1-q)
  have he : H₀ = p*q*Q/(p+z*q) := by
    unfold H₀ A₀ Q i1RatioDenominator i1AdjacentRatioThreshold
    field_simp [hP]
    ring
  have he' : H*(p+z*q)-p*q*Q = T*(A*p-z*(1-A)*q) := by
    unfold H T Q i1RatioDenominator
    ring
  let N := A*p-z*(1-A)*q
  let D := p*q*Q
  have hd : D ≠ 0 := mul_ne_zero hpq hQ
  have he'': H*(p+z*q)-D=T*N := he'
  change -(|Q|/(2*(z-1)))/(T*H) - (- (|Q|/(2*(z-1)))/(T*H₀)) =
    |Q| * N/(2*(z-1)*p*q*Q*H)
  rw [show H₀ = D/(p+z*q) from he, i1AnchoredReciprocal hT hH hd he'']
  rw [div_mul_eq_mul_div, div_div]
  congr 1
  unfold D
  ring

end QED.ThreeLoopE
