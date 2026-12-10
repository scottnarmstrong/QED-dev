/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI1ThirdPolys
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# The centered edge residue in adjacent-pair coordinates

The first edge residue has an especially simple rational dependence on
the scale. Its two simple scale-pole coefficients have opposite signs.
Using adjacent pairs, the shape factor they share is a rational derivative
in the fraction assigned to the first pair.
-/

public section

open Polynomial

namespace QED.ThreeLoopE

private theorem i1EdgePoleComplement_zero (r : Fin 2 → ℝ) :
    i1PoleComplement r 0 = (X-C (r 1))^2 := by
  unfold i1PoleComplement
  rw [show (Finset.univ : Finset (Fin 2)).erase 0 = {1} by decide, Finset.prod_singleton]

private theorem i1EdgeRoot_zero (y : Fin 8 → ℝ) :
    i1LastEdgeRoot y 0 = -(i1LastAffine y 8).1/(i1LastAffine y 8).2 := rfl

private theorem i1EdgeRoot_one (y : Fin 8 → ℝ) :
    i1LastEdgeRoot y 1 = -(i1LastAffine y 9).1/(i1LastAffine y 9).2 := rfl

/-- The simple pole at the centered photon root in terms of affine coefficients. -/
theorem i1CenteredEdgeSimple_eq (y : Fin 8 → ℝ)
    (h8 : (i1LastAffine y 8).2 ≠ 0) (h9 : (i1LastAffine y 9).2 ≠ 0)
    (hD : (i1LastAffine y 8).1*(i1LastAffine y 9).2 -
      (i1LastAffine y 9).1*(i1LastAffine y 8).2 ≠ 0) :
    let a := i1LastAffine y 0
    let b := i1LastAffine y 1
    let k := i1LastAffine y 8
    let m := i1LastAffine y 9
    i1SimplePole (i1LastEdgeRoot y) (i1LastEdgePoly y) 0 =
      (b.1*k.2-b.2*k.1+a.2*m.1-a.1*m.2)/(2*(k.1*m.2-m.1*k.2)^2) := by
  dsimp only
  unfold i1SimplePole i1DoublePole
  rw [i1EdgePoleComplement_zero]
  simp only [i1EdgeRoot_zero, i1EdgeRoot_one, i1LastEdgePoly, i1LastPoly,
    derivative_mul, derivative_add, derivative_pow, derivative_sub, derivative_X, derivative_C,
    eval_mul, eval_add, eval_pow, eval_sub, eval_X, eval_C, eval_zero, eval_one]
  generalize i1LastAffine y 0 = a
  generalize i1LastAffine y 1 = b
  generalize i1LastAffine y 8 = k at h8 hD ⊢
  generalize i1LastAffine y 9 = m at h9 hD ⊢
  have he : -k.1/k.2-(-m.1/m.2) = -(k.1*m.2-m.1*k.2)/(k.2*m.2) := by
    field_simp
    ring
  have hk : k.2*(-k.1/k.2)+k.1 = 0 := by field_simp; ring
  have hm : m.2*(-k.1/k.2)+m.1 = -(k.1*m.2-m.1*k.2)/k.2 := by field_simp; ring
  rw [he]
  simp only [hk,hm]
  norm_num
  have hD' : k.1*m.2-k.2*m.1 ≠ 0 := by simpa only [mul_comm k.2 m.1] using hD
  have hD'' : k.2*m.1-k.1*m.2 ≠ 0 := sub_ne_zero.mpr (sub_ne_zero.mp hD').symm
  field_simp [h8,h9,hD,hD',hD'']
  simp only [mul_comm m.2 k.1]
  field_simp [hD',hD'']
  ring

/-- At fixed electron amplitudes the centered scale coefficient has just two doubled poles. -/
theorem i1CenteredEdgeScale_eq {s a b c d : ℝ} (hs : 0 < s) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) :
    let y : Fin 8 → ℝ := ![s*a,s*b,1,s*c,s*d,0,0,0]
    let L := a+c*(a+b)*s
    let M := d+b*(c+d)*s
    s^3*i1SimplePole (i1LastEdgeRoot y) (i1LastEdgePoly y) 0 = -(L+M)/(2*L^2*M^2) := by
  let y : Fin 8 → ℝ := ![s*a,s*b,1,s*c,s*d,0,0,0]
  let L := a+c*(a+b)*s
  let M := d+b*(c+d)*s
  have hl : 0 < L := by dsimp [L]; positivity
  have hm : 0 < M := by dsimp [M]; positivity
  have h8 : (i1LastAffine y 8).2 ≠ 0 := by
    apply (i1LastAffine_slope_pos (y := y) _ _ _ _ _ 8 (by decide)).ne'
    all_goals (dsimp [y]; positivity)
  have h9 : (i1LastAffine y 9).2 ≠ 0 := by
    apply (i1LastAffine_slope_pos (y := y) _ _ _ _ _ 9 (by decide)).ne'
    all_goals (dsimp [y]; positivity)
  have hD : (i1LastAffine y 8).1*(i1LastAffine y 9).2 -
      (i1LastAffine y 9).1*(i1LastAffine y 8).2 = -s^2*L*M := by
    norm_num [i1LastAffine, y, L, M]
    ring
  have hN : (i1LastAffine y 1).1*(i1LastAffine y 8).2 -
      (i1LastAffine y 1).2*(i1LastAffine y 8).1 +
      (i1LastAffine y 0).2*(i1LastAffine y 9).1 -
      (i1LastAffine y 0).1*(i1LastAffine y 9).2 = -s*(L+M) := by
    norm_num [i1LastAffine, y, L, M]
    ring
  change s^3*i1SimplePole (i1LastEdgeRoot y) (i1LastEdgePoly y) 0 = _
  have hNZ : -s^2*L*M ≠ 0 :=
    mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ hs.ne')) hl.ne') hm.ne'
  rw [i1CenteredEdgeSimple_eq y h8 h9 (hD.trans_ne hNZ), hN, hD]
  change s^3 * (-s*(L+M)/(2*(-s^2*L*M)^2)) = -(L+M)/(2*L^2*M^2)
  field_simp

/-- The simple and double coefficients of the centered edge in the scale variable. -/
theorem i1CenteredEdgeScale_partialFractions {s a b c d : ℝ} (hs : 0 < s)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hD : a*b*(c+d)-c*d*(a+b) ≠ 0) :
    let α := c*(a+b)
    let β := b*(c+d)
    let D := a*b*(c+d)-c*d*(a+b)
    let L := a+α*s
    let M := d+β*s
    let x := s+a/α
    let z := s+d/β
    (-(L+M)/(2*L^2*M^2) =
      (a*c-b*d)/(2*D^2)*(z⁻¹-x⁻¹) + (2*α*D*x^2)⁻¹ - (2*β*D*z^2)⁻¹) := by
  let α := c*(a+b)
  let β := b*(c+d)
  let x := s+a/α
  let z := s+d/β
  let D := a*b*(c+d)-c*d*(a+b)
  let L := a+α*s
  let M := d+β*s
  have hα : 0 < α := by dsimp [α]; positivity
  have hβ : 0 < β := by dsimp [β]; positivity
  have hx : 0 < x := by dsimp [x]; positivity
  have hz : 0 < z := by dsimp [z]; positivity
  have hC : a*c-b*d = α-β := by dsimp [α,β]; ring
  have hL : L = α*x := by dsimp [L,x]; field_simp; ring
  have hM : M = β*z := by dsimp [M,z]; field_simp; ring
  have hΔ : D = α*β*(x-z) := by
    have H : D = a*β-d*α := by dsimp [D,α,β]; ring
    rw [H]
    dsimp [x,z]
    field_simp
    ring
  have hxz : x-z ≠ 0 := by
    intro he
    exact hD (by change D = 0; rw [hΔ,he,mul_zero])
  change -(L+M)/(2*L^2*M^2) =
    (a*c-b*d)/(2*D^2)*(z⁻¹-x⁻¹) + (2*α*D*x^2)⁻¹ - (2*β*D*z^2)⁻¹
  rw [hC,hL,hM,hΔ]
  field_simp [hα.ne', hβ.ne', hx.ne', hz.ne', hxz]
  ring

/-- The adjacent-pair Jacobian times the shared residue is a derivative in the pair fraction. -/
theorem hasDerivAt_i1AdjacentPairResiduePrim {A p q : ℝ}
    (hA₀ : 0 < A) (hA₁ : A < 1) (hp₀ : 0 < p) (hp₁ : p < 1)
    (hq₀ : 0 < q) (hq₁ : q < 1)
    (hH : A*p*(1-p)-(1-A)*q*(1-q) ≠ 0) :
    let a := A*p
    let b := A*(1-p)
    let c := (1-A)*(1-q)
    let d := (1-A)*q
    HasDerivAt (fun x : ℝ =>
      -(p-q)/((p*(1-p)+q*(1-q))*(x*p*(1-p)-(1-x)*q*(1-q))))
      (A*(1-A)*(a*c-b*d)/(a*b*(c+d)-c*d*(a+b))^2) A := by
  let u := p*(1-p)
  let v := q*(1-q)
  let h (x : ℝ) := x*p*(1-p)-(1-x)*q*(1-q)
  have hU : 0 < u+v := by dsimp [u,v]; positivity
  have hh : HasDerivAt h (u+v) A := by
    have H := ((hasDerivAt_id' A).mul_const p |>.mul_const (1-p)).sub
      (((hasDerivAt_id' A).const_sub 1).mul_const q |>.mul_const (1-q))
    exact H.congr_deriv (by dsimp [u,v]; ring)
  have H := (((hh.const_mul (u+v)).inv (mul_ne_zero hU.ne' hH)).const_mul (-(p-q)))
  simp only [div_eq_mul_inv] at ⊢
  refine H.congr_deriv ?_
  have hE : A*p*(A*(1-p))*((1-A)*(1-q)+(1-A)*q) -
      (1-A)*(1-q)*((1-A)*q)*(A*p+A*(1-p)) = A*(1-A)*h A := by
    unfold h
    ring
  have hN : A*p*((1-A)*(1-q)) - A*(1-p)*((1-A)*q) = A*(1-A)*(p-q) := by ring
  rw [hE, hN]
  field_simp [hA₀.ne', (sub_pos.mpr hA₁).ne', hU.ne', show h A ≠ 0 from hH]

end QED.ThreeLoopE
