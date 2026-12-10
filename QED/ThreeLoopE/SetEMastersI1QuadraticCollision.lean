/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI1FractionVector

/-!
# Cancellation in the coefficient of the exceptional quadratic logarithm

The two products in its directional logarithmic derivative differ
by the scale gap times the quadratic argument. The gap can therefore
be removed before forming the reciprocal-scale boundary models.
-/

public section

namespace QED.ThreeLoopE

/-- Difference of the products in the two logarithmic derivatives. -/
theorem i1QuadraticLog_products (s A p q : ℝ) :
    let W := A*(1-A)
    let L := A*p+W*(1-q)*s
    let M := (1-A)*q+W*(1-p)*s
    A*(L+(1-A)*(1-q))*(1+(1-A)*s) -
      (1-A)*(1+A*s)*(M+A*(1-p)) = (L-M)*(1+s*W) := by
  dsimp only
  ring

/-- Derivatives of the radial scale product and the two ratio factors in the tangent. -/
theorem i1QuadraticLog_tangent (s A p q : ℝ) :
    let W := A*(1-A)
    let H := A*p*(1-p)-(1-A)*q*(1-q)
    let T := p*(1-p)+q*(1-q)
    let V := p*q+(W*T-(1-2*A)*H)*s
    let α (t : ℝ) := A+W*H*t
    let σ (t : ℝ) := s+V*t
    let φ (t : ℝ) := α t*(1-α t)*σ t
    let L (t : ℝ) := α t*p+(1-q)*φ t
    let M (t : ℝ) := (1-α t)*q+(1-p)*φ t
    HasDerivAt φ (W*p*q+W*T*(W*s)) 0 ∧
      HasDerivAt L (W*T*L 0) 0 ∧ HasDerivAt M (W*T*M 0) 0 := by
  let W := A*(1-A)
  let H := A*p*(1-p)-(1-A)*q*(1-q)
  let T := p*(1-p)+q*(1-q)
  let V := p*q+(W*T-(1-2*A)*H)*s
  let α (t : ℝ) := A+W*H*t
  let σ (t : ℝ) := s+V*t
  let φ (t : ℝ) := α t*(1-α t)*σ t
  let L (t : ℝ) := α t*p+(1-q)*φ t
  let M (t : ℝ) := (1-α t)*q+(1-p)*φ t
  have ha : HasDerivAt α (W*H) 0 := by
    simpa only [mul_one] using (((hasDerivAt_id' (0 : ℝ)).const_mul (W*H)).const_add A)
  have hs : HasDerivAt σ V 0 := by
    simpa only [mul_one] using (((hasDerivAt_id' (0 : ℝ)).const_mul V).const_add s)
  have ha₀ : α 0 = A := by simp [α]
  have hs₀ : σ 0 = s := by simp [σ]
  have hφ₀ : φ 0 = W*s := by rw [show φ 0 = α 0*(1-α 0)*σ 0 by rfl,ha₀,hs₀]
  have hφ : HasDerivAt φ (W*p*q+W*T*(W*s)) 0 := by
    refine (((ha.mul (ha.const_sub 1)).mul hs).congr_deriv ?_)
    simp only [Pi.mul_apply,ha₀,hs₀]
    unfold V W
    ring
  change HasDerivAt φ _ _ ∧ HasDerivAt L _ _ ∧ HasDerivAt M _ _
  refine ⟨hφ,?_,?_⟩
  · refine ((ha.mul_const p).add (hφ.const_mul (1-q))).congr_deriv ?_
    change _ = W*T*L 0
    unfold L
    rw [ha₀,hφ₀]
    unfold H T W
    ring
  · refine (((ha.const_sub 1).mul_const q).add (hφ.const_mul (1-p))).congr_deriv ?_
    change _ = W*T*M 0
    unfold M
    rw [ha₀,hφ₀]
    unfold H T W
    ring

/-- Factor the difference of the two reciprocal-square logarithmic coefficients. -/
theorem i1QuadraticLog_cancel_gap {B C N D Q K L M J V S : ℝ}
    (hN : N ≠ 0) (hD : D ≠ 0) (hL : L ≠ 0) (hM : M ≠ 0) (hK : K ≠ 0)
    (hLM : L-M = K) (hND : N = D+K*Q)
    (hBC : B-C = (J+K*V*Q+K*S)/N-J/D) :
    (B/L^2-C/M^2)/K =
      (V*Q+S-Q*(J/D))/(N*L^2)-C*(L+M)/(L^2*M^2) := by
  have h₁ : B-C = K*(V*Q+S-Q*(J/D))/N := by
    rw [hBC]
    field_simp [hN,hD]
    linear_combination -J*hND
  have h₂ : B = C+K*(V*Q+S-Q*(J/D))/N := by linarith
  rw [h₂]
  field_simp [hN,hD,hL,hM,hK]
  rw [← hLM]
  ring

end QED.ThreeLoopE
