/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI3BananaLine
public import QED.DimReg.ThreeLoopVal8BananaScale
public import QED.DimReg.BetaPrimeNested

/-!
# Radial and angular densities for I₁₂ and I₁₃

After pairing and scaling the four coordinates, the first Symanzik
polynomial is proportional to the sum of the two scaled radii.
The second contributes a linear factor in their total radius.
-/

@[expose] public section

open Complex MeasureTheory Set QED.DimReg QED.DimReg.ThreeLoop

namespace QED.ThreeLoopD

/-- The coefficient of the total radius after the two pair scalings. -/
noncomputable def bananaCombine (vac : Bool) (x y u : ℝ) : ℝ :=
  u / bananaFractionProduct x + (1 - u) *
    (if vac then 1 / bananaFractionProduct y else 1 / y) -
    (if vac then 0 else bananaFractionProduct u)

theorem bananaCombine_pos (vac : Bool) {x y u : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1) (hu : u ∈ Ioo (0 : ℝ) 1) :
    0 < bananaCombine vac x y u := by
  have hc := bananaFractionProduct_pos hx
  have hb := bananaFractionProduct_pos hy
  have hc1 : bananaFractionProduct x ≤ 1 := by
    unfold bananaFractionProduct
    nlinarith [sq_nonneg (x - 1 / 2)]
  have hu1 : u ≤ u / bananaFractionProduct x :=
    (le_div_iff₀ hc).mpr (mul_le_of_le_one_right hu.1.le hc1)
  have hU : 0 < u ^ 2 := sq_pos_of_pos hu.1
  have hpos : 0 < (1 - u) * (1 / y) :=
    mul_pos (sub_pos.mpr hu.2) (one_div_pos.mpr hy.1)
  have hpos' : 0 < (1 - u) * (1 / bananaFractionProduct y) := by
    exact mul_pos (sub_pos.mpr hu.2) (one_div_pos.mpr hb)
  cases vac <;> simp only [bananaCombine, Bool.false_eq_true, ↓reduceIte,
    show bananaFractionProduct u = u * (1 - u) from rfl, sub_zero] <;> nlinarith [hu.1]

/-- The pullback of the four unit-power propagators before removing the last radius. -/
noncomputable def bananaRawDensity (vac : Bool) (ε : ℂ) (z : (ℝ × ℝ) × (ℝ × ℝ)) : ℂ :=
  let c := bananaFractionProduct z.1.1 * bananaFractionProduct z.1.2
  let v := bananaFractionProduct z.2.2
  (c : ℂ) ^ (-ε) * (v : ℂ) ^ (ε - 1) *
    betaPrimeIntegrand (3 * ε - 2) (4 - 4 * ε) (bananaCombine vac z.1.1 z.1.2 z.2.2) z.2.1

/-- The angular density left after integrating out the last radius. -/
noncomputable def bananaAngularDensity (vac : Bool) (ε : ℂ) (z : (ℝ × ℝ) × ℝ) : ℂ :=
  ((bananaFractionProduct z.1.1 * bananaFractionProduct z.1.2 : ℝ) : ℂ) ^ (-ε) *
    (bananaFractionProduct z.2 : ℂ) ^ (ε - 1) *
      (bananaCombine vac z.1.1 z.1.2 z.2 : ℂ) ^ (2 - 3 * ε)

/-- The Laporta–Remiddi four-line angular integral in its absolute convergence strip. -/
noncomputable def bananaAngular (vac : Bool) (ε : ℂ) : ℂ :=
  ∫ z, bananaAngularDensity vac ε z ∂(bananaAngles.prod bananaAngle)

private theorem bananaPoly_pairAngular (vac : Bool) {S T r u x y : ℝ}
    (hy : y ∈ Ioo (0 : ℝ) 1) (hx : x ∈ Ioo (0 : ℝ) 1)
    (hS : S = (bananaFractionProduct x)⁻¹ * (r * u))
    (hT : T = (bananaFractionProduct y)⁻¹ * (r * (1 - u))) :
    (bananaPoly vac).eval ![S*x,S*(1-x),T*y,T*(1-y)] =
      (S * T) * (r * (1 + r * bananaCombine vac x y u)) := by
  have hc := (bananaFractionProduct_pos hx).ne'
  have hb := (bananaFractionProduct_pos hy).ne'
  have hy0 := hy.1.ne'
  have hy1 := (sub_pos.mpr hy.2).ne'
  rw [bananaPoly_factored]
  have h0 : (![S*x,S*(1-x),T*y,T*(1-y)] : Fin 4 → ℝ) 0 = S*x := rfl
  have h1 : (![S*x,S*(1-x),T*y,T*(1-y)] : Fin 4 → ℝ) 1 = S*(1-x) := rfl
  have h2 : (![S*x,S*(1-x),T*y,T*(1-y)] : Fin 4 → ℝ) 2 = T*y := rfl
  have h3 : (![S*x,S*(1-x),T*y,T*(1-y)] : Fin 4 → ℝ) 3 = T*(1-y) := rfl
  simp only [bananaU, h0, h1, h2, h3]
  rw [hS, hT]
  cases vac <;> simp only [bananaCombine, Bool.false_eq_true, ↓reduceIte]
  all_goals unfold bananaFractionProduct at *
  all_goals field_simp
  all_goals ring

private theorem banana_density_powers (ε : ℂ) {c v s r k : ℝ}
    (hc : 0 < c) (hv : 0 < v) (hr : 0 < r) (hk : 0 < k)
    (hs : s = r ^ 2 * v * c⁻¹) :
    ((r * (c⁻¹ * s) : ℝ) : ℂ) * ((s * (r * (1 + r * k)) : ℝ) : ℂ) ^ (ε - 2) =
      (c : ℂ) ^ (-ε) * (v : ℂ) ^ (ε - 1) *
        betaPrimeIntegrand (3 * ε - 2) (4 - 4 * ε) k r := by
  let c' : ℂ := c
  let v' : ℂ := v
  let r' : ℂ := r
  let w : ℂ := ((1 + r * k : ℝ) : ℂ)
  have hc' : c' ≠ 0 := ofReal_ne_zero.mpr hc.ne'
  have hv' : v' ≠ 0 := ofReal_ne_zero.mpr hv.ne'
  have hr' : r' ≠ 0 := ofReal_ne_zero.mpr hr.ne'
  have hw : 0 ≤ 1 + r * k := by positivity
  have hbase : s * (r * (1 + r * k)) =
      (r * (r * (r * (v * (1 + r * k))))) * c⁻¹ := by rw [hs]; ring
  rw [hbase, ofReal_mul_inv_cpow (by positivity) hc]
  rw [cpow_ofReal_mul hr.le (by positivity), cpow_ofReal_mul hr.le (by positivity),
    cpow_ofReal_mul hr.le (by positivity), cpow_ofReal_mul hv.le hw]
  rw [hs, betaPrimeIntegrand]
  simp only [ofReal_mul, ofReal_pow, ofReal_inv]
  have hcPow : c'⁻¹ * c'⁻¹ * c' ^ (-(ε - 2)) = c' ^ (-ε) := by
    rw [← cpow_neg_one, ← cpow_add _ _ hc', ← cpow_add _ _ hc']
    congr 1
    ring
  have hvPow : v' * v' ^ (ε - 2) = v' ^ (ε - 1) := by
    nth_rw 1 [← cpow_one v']
    rw [← cpow_add _ _ hv']
    congr 1
    ring
  have hrPow : r' * r' ^ 2 * r' ^ (ε - 2) * r' ^ (ε - 2) * r' ^ (ε - 2) =
      r' ^ (3 * ε - 2 - 1) := by
    nth_rw 1 [← cpow_one r']
    rw [← cpow_natCast, ← cpow_add _ _ hr', ← cpow_add _ _ hr',
      ← cpow_add _ _ hr', ← cpow_add _ _ hr']
    congr 1
    push_cast
    ring
  rw [show -(3 * ε - 2 + (4 - 4 * ε)) = ε - 2 by ring, ← hcPow, ← hvPow, ← hrPow]
  dsimp only [c', v', r', w]
  ring_nf

/-- The fully pulled-back LP density is the angular weight times a Beta-prime density. -/
theorem bananaRadialPull_eq (vac : Bool) (ε : ℂ) {p : (ℝ × ℝ) × (ℝ × ℝ)}
    (hx : p.1.1 ∈ Ioo (0 : ℝ) 1) (hy : p.1.2 ∈ Ioo (0 : ℝ) 1)
    (hr : 0 < p.2.1) (hu : p.2.2 ∈ Ioo (0 : ℝ) 1) :
    bananaRadialPull
      (bananaConePull (lpIntegrand (fun x : Fin 4 → ℝ => (bananaPoly vac).eval x)
        (fun _ => 1) (i3PhysDim ε))) p = bananaRawDensity vac ε p := by
  let x := p.1.1
  let y := p.1.2
  let u := p.2.2
  let r := p.2.1
  let c := bananaFractionProduct x
  let b := bananaFractionProduct y
  let S := c⁻¹ * (r * u)
  let T := b⁻¹ * (r * (1 - u))
  have hc : 0 < c := bananaFractionProduct_pos hx
  have hb : 0 < b := bananaFractionProduct_pos hy
  unfold bananaRadialPull bananaScaledPull bananaConePull pairCone lpIntegrand bananaRawDensity
  simp only [sub_self, cpow_zero, Finset.prod_const_one, one_mul, smul_smul]
  change ((r * ((c⁻¹ * b⁻¹) * (S * T)) : ℝ) : ℂ) *
    ((bananaPoly vac).eval ![S*x,S*(1-x),T*y,T*(1-y)] : ℂ) ^ (-(i3PhysDim ε / 2)) = _
  rw [bananaPoly_pairAngular vac hy hx (show S = _ from rfl) (show T = _ from rfl),
    show -(i3PhysDim ε / 2) = ε - 2 by unfold i3PhysDim; ring, ← mul_inv]
  exact banana_density_powers ε (mul_pos hc hb) (bananaFractionProduct_pos hu) hr
    (bananaCombine_pos vac hx hy hu) (by unfold S T bananaFractionProduct; rw [mul_inv]; ring)

end QED.ThreeLoopD
