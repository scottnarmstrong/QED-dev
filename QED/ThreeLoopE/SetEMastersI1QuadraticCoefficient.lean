/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI1QuadraticCollision

/-!
# Compact rational form of the quadratic-log coefficient

The difference of the two derivative coefficients factors through
the scale gap. A numerator quadratic in the scale remains after
that cancellation.
-/

public section

open Set

namespace QED.ThreeLoopE

/-- The gap-free numerator in the difference of the two log derivatives. -/
@[expose] def i1QuadraticLogNumerator (s A p q : ℝ) : ℝ :=
  let W := A*(1-A)
  let a := p*(1-p)
  let b := q*(1-q)
  let E := -A^2*(a+b)-W*p*q+(2*A-1)*b
  E+s*W*(E-A*a+(A-1)*b)-(s*W)^2*(A*a+(1-A)*b)

/-- Cancel the gap in the difference of the two scaled logarithmic derivatives. -/
theorem i1QuadraticLogDerivative_difference {s A p q : ℝ}
    (hs : 0 < s) (hA : A ∈ Ioo (0 : ℝ) 1) (hp : p ∈ Ioo (0 : ℝ) 1)
    (hq : q ∈ Ioo (0 : ℝ) 1)
    (hK : A*p+A*(1-A)*(1-q)*s ≠ (1-A)*q+A*(1-A)*(1-p)*s) :
    let W := A*(1-A)
    let L := A*p+W*(1-q)*s
    let M := (1-A)*q+W*(1-p)*s
    let X := L+(1-A)*(1-q)
    let Y := M+A*(1-p)
    let P := 1+s*A
    let R := 1+s*(1-A)
    let B := A*p*(1-p)/X+(1-A)*q/(A*R)
    let C := (1-A)*q*(1-q)/Y+A*p/((1-A)*P)
    (B-C)/(L-M) = i1QuadraticLogNumerator s A p q/(W*P*R*X*Y) := by
  let W := A*(1-A)
  let L := A*p+W*(1-q)*s
  let M := (1-A)*q+W*(1-p)*s
  let X := L+(1-A)*(1-q)
  let Y := M+A*(1-p)
  let P := 1+s*A
  let R := 1+s*(1-A)
  have hA₁ := sub_pos.mpr hA.2
  have hp₁ := sub_pos.mpr hp.2
  have hq₁ := sub_pos.mpr hq.2
  have hX : 0 < X := by dsimp [X,L,W]; positivity [hA.1,hp.1]
  have hY : 0 < Y := by dsimp [Y,M,W]; positivity [hA.1,hq.1]
  have hP : 0 < P := by dsimp [P]; positivity [hA.1]
  have hR : 0 < R := by dsimp [R]; positivity
  let w₀ := A^2*p*(1-p)*R+(1-A)*q*X
  let w₁ := (1-A)^2*q*(1-q)*P+A*p*Y
  let D₀ := A*R*X
  let D₁ := (1-A)*P*Y
  have hd₀ : D₀ ≠ 0 := (mul_pos (mul_pos hA.1 hR) hX).ne'
  have hd₁ : D₁ ≠ 0 := (mul_pos (mul_pos hA₁ hP) hY).ne'
  have h₀ : A*p*(1-p)/X+(1-A)*q/(A*R) = w₀/D₀ := by
    unfold w₀ D₀
    field_simp [hA.1.ne',hR.ne',hX.ne']
  have h₁ : (1-A)*q*(1-q)/Y+A*p/((1-A)*P) = w₁/D₁ := by
    unfold w₁ D₁
    field_simp [hA₁.ne',hP.ne',hY.ne']
  have hE : w₀*D₁-w₁*D₀ = (L-M)*i1QuadraticLogNumerator s A p q := by
    dsimp only [w₀,w₁,D₀,D₁,W,L,M,X,Y,P,R,i1QuadraticLogNumerator]
    ring
  change (_ - _)/(L-M) = i1QuadraticLogNumerator s A p q/(W*P*R*X*Y)
  rw [h₀,h₁,div_sub_div _ _ hd₀ hd₁,mul_comm D₀ w₁,hE]
  have hD : D₀*D₁ = W*P*R*X*Y := by dsimp only [D₀,D₁,W]; ring
  rw [hD,div_div,mul_comm (W*P*R*X*Y) (L-M),
    mul_div_mul_left _ _ (sub_ne_zero.mpr hK)]

/-- The coefficient of the logarithm of `1+s A(1-A)`, before changing fraction. -/
@[expose] noncomputable def i1QuadraticScaleCoefficient (s A p q : ℝ) : ℝ :=
  let W := A*(1-A)
  let L := A*p+W*(1-q)*s
  let M := (1-A)*q+W*(1-p)*s
  let X := L+(1-A)*(1-q)
  let Y := M+A*(1-p)
  let P := 1+s*A
  let R := 1+s*(1-A)
  let C := (1-A)*q*(1-q)/Y+A*p/((1-A)*P)
  (-(1+s*W)/(2*(p+q-1)*L*M) -
    s*W/(2*p*q)*(i1QuadraticLogNumerator s A p q/(W*P*R*X*Y*L)-C/(L*M)))

end QED.ThreeLoopE
