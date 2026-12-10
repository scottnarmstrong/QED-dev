/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI1QuadraticCoefficient
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Directional derivative coefficients of the quadratic logarithm

The two logarithmic products have directional derivatives that
separate into their reciprocal-square scale factors.
-/

public section

open Set Real

namespace QED.ThreeLoopE

/-- The two logarithmic derivative coefficients in the polynomial tangent. -/
theorem hasDerivAt_i1QuadraticLog_direction {s A p q : ℝ}
    (hs : 0 < s) (hA : A ∈ Ioo (0 : ℝ) 1) (hp : p ∈ Ioo (0 : ℝ) 1)
    (hq : q ∈ Ioo (0 : ℝ) 1) :
    let W := A*(1-A)
    let H := A*p*(1-p)-(1-A)*q*(1-q)
    let T := p*(1-p)+q*(1-q)
    let V := p*q+(W*T-(1-2*A)*H)*s
    let a (t : ℝ) := A+W*H*t
    let σ (t : ℝ) := s+V*t
    let φ (t : ℝ) := a t*(1-a t)*σ t
    let L (t : ℝ) := a t*p+(1-q)*φ t
    let M (t : ℝ) := (1-a t)*q+(1-p)*φ t
    let U (t : ℝ) := L t+(1-a t)*(1-q)
    let Z (t : ℝ) := M t+a t*(1-p)
    let P (t : ℝ) := 1+a t*σ t
    let R (t : ℝ) := 1+(1-a t)*σ t
    HasDerivAt (fun t => log (U t)+log (R t)-log (1-a t))
      (L 0*(A*p*(1-p)/U 0+(1-A)*q/(A*R 0))) 0 ∧
    HasDerivAt (fun t => log (Z t)+log (P t)-log (a t))
      (M 0*((1-A)*q*(1-q)/Z 0+A*p/((1-A)*P 0))) 0 := by
  let W := A*(1-A)
  let H := A*p*(1-p)-(1-A)*q*(1-q)
  let T := p*(1-p)+q*(1-q)
  let V := p*q+(W*T-(1-2*A)*H)*s
  let a (t : ℝ) := A+W*H*t
  let σ (t : ℝ) := s+V*t
  let φ (t : ℝ) := a t*(1-a t)*σ t
  let L (t : ℝ) := a t*p+(1-q)*φ t
  let M (t : ℝ) := (1-a t)*q+(1-p)*φ t
  let U (t : ℝ) := L t+(1-a t)*(1-q)
  let Z (t : ℝ) := M t+a t*(1-p)
  let P (t : ℝ) := 1+a t*σ t
  let R (t : ℝ) := 1+(1-a t)*σ t
  have ha : HasDerivAt a (W*H) 0 := by
    simpa only [mul_one] using (((hasDerivAt_id' (0 : ℝ)).const_mul (W*H)).const_add A)
  have hσ : HasDerivAt σ V 0 := by
    simpa only [mul_one] using (((hasDerivAt_id' (0 : ℝ)).const_mul V).const_add s)
  have ea : a 0 = A := by simp [a]
  have es : σ 0 = s := by simp [σ]
  have ef : φ 0 = W*s := by rw [show φ 0 = a 0*(1-a 0)*σ 0 by rfl,ea,es]
  have eL : L 0 = A*p+W*(1-q)*s := by unfold L; rw [ea,ef]; ring
  have eM : M 0 = (1-A)*q+W*(1-p)*s := by unfold M; rw [ea,ef]; ring
  have hA' := sub_pos.mpr hA.2
  have hp' := sub_pos.mpr hp.2
  have hq' := sub_pos.mpr hq.2
  have hu : 0 < U 0 := by
    unfold U
    rw [eL,ea]
    dsimp [W]
    positivity [hA.1,hp.1]
  have hz : 0 < Z 0 := by
    unfold Z
    rw [eM,ea]
    dsimp [W]
    positivity [hA.1,hq.1]
  have hP : 0 < P 0 := by unfold P; rw [ea,es]; positivity [hA.1]
  have hR : 0 < R 0 := by unfold R; rw [ea,es]; positivity
  obtain ⟨_,hL,hM⟩ := i1QuadraticLog_tangent s A p q
  have hU : HasDerivAt U (W*T*L 0-W*H*(1-q)) 0 := by
    have H' := hL.add ((ha.const_sub 1).mul_const (1-q))
    exact H'.congr_deriv (by ring)
  have hZ : HasDerivAt Z (W*T*M 0+W*H*(1-p)) 0 :=
    hM.add (ha.mul_const (1-p))
  have hdP : HasDerivAt P (A*p/(1-A)*M 0) 0 := by
    refine ((ha.mul hσ).const_add 1).congr_deriv ?_
    rw [ea,es,eM]
    dsimp only [W,V,T,H]
    field_simp [hA'.ne']
    ring
  have hdR : HasDerivAt R ((1-A)*q/A*L 0) 0 := by
    refine (((ha.const_sub 1).mul hσ).const_add 1).congr_deriv ?_
    rw [ea,es,eL]
    dsimp only [W,V,T,H]
    field_simp [hA.1.ne']
    ring
  change HasDerivAt (fun t => log (U t)+log (R t)-log (1-a t)) _ 0 ∧
    HasDerivAt (fun t => log (Z t)+log (P t)-log (a t)) _ 0
  constructor
  · have hA₀ : 1-a 0 ≠ 0 := by rw [ea]; exact hA'.ne'
    have H' := ((hU.log hu.ne').add (hdR.log hR.ne')).sub ((ha.const_sub 1).log hA₀)
    refine H'.congr_deriv ?_
    change (W*T*L 0-W*H*(1-q))/U 0 + ((1-A)*q/A*L 0)/R 0 -
      (-(W*H)/(1-a 0)) = L 0*(A*p*(1-p)/U 0+(1-A)*q/(A*R 0))
    rw [ea]
    have e : W*T*L 0-W*H*(1-q)+A*H*U 0 = A*p*(1-p)*L 0 := by
      unfold U
      rw [ea]
      dsimp only [W,T,H]
      ring
    have e' : (W*T*L 0-W*H*(1-q))/U 0+A*H = A*p*(1-p)*L 0/U 0 := by
      rw [div_add' _ _ _ hu.ne',e]
    have hWH : -(-(W*H)/(1-A)) = A*H := by unfold W; field_simp [hA'.ne']
    rw [sub_eq_add_neg,hWH,add_right_comm,e']
    simp only [div_eq_mul_inv,mul_inv]
    ring
  · have hA₀ : a 0 ≠ 0 := by rw [ea]; exact hA.1.ne'
    have H' := ((hZ.log hz.ne').add (hdP.log hP.ne')).sub (ha.log hA₀)
    refine H'.congr_deriv ?_
    change (W*T*M 0+W*H*(1-p))/Z 0 + (A*p/(1-A)*M 0)/P 0 -
      W*H/(a 0) = M 0*((1-A)*q*(1-q)/Z 0+A*p/((1-A)*P 0))
    rw [ea]
    have e : W*T*M 0+W*H*(1-p)-(1-A)*H*Z 0 = (1-A)*q*(1-q)*M 0 := by
      unfold Z
      rw [ea]
      dsimp only [W,T,H]
      ring
    have e' : (W*T*M 0+W*H*(1-p))/Z 0-(1-A)*H = (1-A)*q*(1-q)*M 0/Z 0 := by
      rw [div_sub' hz.ne',mul_comm (Z 0) ((1-A)*H),e]
    have hWH : W*H/A = (1-A)*H := by unfold W; field_simp [hA.1.ne']
    rw [hWH,add_sub_right_comm,e']
    simp only [div_eq_mul_inv,mul_inv]
    ring

end QED.ThreeLoopE
