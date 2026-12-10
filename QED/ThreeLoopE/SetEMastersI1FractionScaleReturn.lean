/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI1FractionCancellation
public import QED.ThreeLoopE.SetEMastersI1FractionPushback
public import QED.ThreeLoopE.SetEMastersI1FractionVector

/-!
# Adjusted density in the radial scale

Multiplication by the forward scale Jacobian restores the original
double-moment weight. The anchored primitive pulls back to two
reciprocal-square factors multiplying along-fiber derivatives.
-/

public section

open Set Real

namespace QED.ThreeLoopE

private theorem i1FourRatioJacob_fraction (v : Fin 2 → ℝ) (z A : ℝ) :
    let p := v 0
    let q := v 1
    let W := A*(1-A)
    let H := A*p*(1-p)-(1-A)*q*(1-q)
    let Q := i1RatioDenominator p q z
    i1FourRatioJacob (Fin.cons A v) z = W*(|W*H|/(W*Q)^2) := by
  let p := v 0
  let q := v 1
  let W := A*(1-A)
  let H := A*p*(1-p)-(1-A)*q*(1-q)
  let Q := i1RatioDenominator p q z
  let a := A*p
  let b := A*(1-p)
  let c := (1-A)*(1-q)
  let d := (1-A)*q
  let α := c*(a+b)
  let β := b*(c+d)
  change W*(|a*β-d*α|/(z*β-α)^2) = _
  rw [show a*β-d*α = W*H by dsimp only [α,β,a,b,c,d,W,H]; ring,
    show z*β-α = W*Q by dsimp only [α,β,a,b,c,d,W,Q,i1RatioDenominator]; ring]

private theorem i1ScaleReturnJac_product {W H Q M : ℝ} (hW : W ≠ 0) (hM : M ≠ 0)
    (hQ : Q ≠ 0) (hm : Q*M = H) :
    (W*(|W*H|/(W*Q)^2))*(|W*H|/M^2) = W := by
  rw [mul_assoc, div_mul_div_comm, ← pow_two, sq_abs, ← mul_pow, mul_assoc, hm]
  rw [div_self (pow_ne_zero 2 (mul_ne_zero hW (hm ▸ mul_ne_zero hQ hM))), mul_one]


private theorem i1RatioPoint_zero_eq_scale (v : Fin 2 → ℝ) (z A : ℝ) :
    (i1AdjacentRatioPoint (Fin.cons A v,z)) 0 = i1FractionScale v z A := by
  let p := v 0
  let q := v 1
  let a := A*p
  let b := A*(1-p)
  let c := (1-A)*(1-q)
  let d := (1-A)*q
  change i1ScaleMobiusInv a d (c*(a+b)) (b*(c+d)) z = _
  unfold i1ScaleMobiusInv i1FractionScale
  have E : z*(b*(c+d))-c*(a+b) = A*(1-A)*i1RatioDenominator p q z := by
    unfold a b c d i1RatioDenominator
    ring
  rw [E]
  congr 1
  unfold a d
  ring

/-- The adjusted density times the forward Jacobian has the two reciprocal-square weights. -/
theorem i1AdjustedFractionDensity_scaleReturn {v : Fin 2 → ℝ} (hv : v ∈ i1AdjacentPQBox)
    {z A : ℝ} (hz : 0 < z) (hz₁ : z ≠ 1)
    (hA : A ∈ i1AdjacentFractionInterval (v 0) (v 1) z) :
    let p := v 0
    let q := v 1
    let s := i1FractionScale v z A
    let W := A*(1-A)
    let H := A*p*(1-p)-(1-A)*q*(1-q)
    let L := A*p+W*(1-q)*s
    let M := (1-A)*q+W*(1-p)*s
    let G (j : Fin 2) (t : ℝ) := i1FourPhotonG (i1FourRatioElectron (Fin.cons t v) z) j
    i1AdjustedFractionDensity v z A*(|W*H|/M^2) =
      W*s^3*i1FourPhotonDoubleSum (i1FourRatioElectron (Fin.cons A v) z) -
        s*W/(2*(L-M)*p*q*L^2)*(W*H*deriv (G 0) A) +
        s*W/(2*(L-M)*p*q*M^2)*(W*H*deriv (G 1) A) := by
  let p := v 0
  let q := v 1
  let s := i1FractionScale v z A
  let W := A*(1-A)
  let H := A*p*(1-p)-(1-A)*q*(1-q)
  let L := A*p+W*(1-q)*s
  let M := (1-A)*q+W*(1-p)*s
  let Q := i1RatioDenominator p q z
  let J := |W*H|/M^2
  let P := i1FourFractionWeightPrim v z A -
    i1FourFractionWeightPrim v z (i1AdjacentRatioThreshold p q z)
  let G (j : Fin 2) (t : ℝ) := i1FourPhotonG (i1FourRatioElectron (Fin.cons t v) z) j
  obtain ⟨hw,hi⟩ := i1AdjacentFractionInterval_mem hv hz hA
  have ha : A ∈ Ioo (0 : ℝ) 1 := hw 0
  have hp := hv 0
  have hq := hv 1
  have hW : 0 < W := mul_pos ha.1 (sub_pos.mpr ha.2)
  have he := i1RatioPoint_zero_eq_scale v z A
  have hs : 0 < s := by
    change 0 < i1FractionScale v z A
    rw [← he]
    exact (i1AdjacentRatioWeightedResidues hw hz hz₁ hi).1
  have hD : W*Q ≠ 0 := by
    intro ht
    change 0 < (A*p-z*(1-A)*q)/(W*Q) at hs
    rw [ht,div_zero] at hs
    exact (lt_irrefl _ hs)
  have hQ : Q ≠ 0 := fun h => hD (by simp [h])
  have hM : 0 < M := add_pos (mul_pos (sub_pos.mpr ha.2) hq.1)
    (mul_pos (mul_pos hW (sub_pos.mpr hp.2)) hs)
  have hv' : (![p,q] : Fin 2 → ℝ) = v := by
    ext i
    fin_cases i <;> rfl
  have hm : Q*M = H := by
    simpa only [hv'] using i1FractionScale_gap (p := p) (q := q) (z := z) hW.ne' hQ
  have hH : H ≠ 0 := hm ▸ mul_ne_zero hQ hM.ne'
  have hn : s*(W*Q) = A*p-z*(1-A)*q := div_mul_cancel₀ _ hD
  have hL : L = z*M := by
    unfold L M
    have H' : A*p + W*(1-q)*s-z*((1-A)*q+W*(1-p)*s) =
        A*p-z*(1-A)*q-s*(W*Q) := by unfold Q i1RatioDenominator; ring
    exact sub_eq_zero.mp (H'.trans (sub_eq_zero.mpr hn.symm))
  have hT : 0 < p*(1-p)+q*(1-q) := add_pos (mul_pos hp.1 (sub_pos.mpr hp.2))
    (mul_pos hq.1 (sub_pos.mpr hq.2))
  have hN := i1FourFractionWeightPrim_sub_threshold (A := A) (z := z)
    (mul_pos hp.1 hq.1).ne' (add_pos hp.1 (mul_pos hz hq.1)).ne' hQ hH hT.ne'
  rw [hv', ← hn] at hN
  change P = |Q| * (s*(W*Q))/(2*(z-1)*p*q*Q*H) at hN
  have hP : P = |Q| * s*W/(2*(z-1)*p*q*H) := hN.trans (by
    field_simp [hQ,hH,show p ≠ 0 from hp.1.ne',show q ≠ 0 from hq.1.ne',
      sub_ne_zero.mpr hz₁])
  have hj : i1FourRatioJacob (Fin.cons A v) z*J = W := by
    rw [i1FourRatioJacob_fraction]
    exact i1ScaleReturnJac_product hW.ne' hM.ne' hQ hm
  obtain ⟨hwM,hwL⟩ := i1FractionPushback_weights (s := s)
    hW hM hH hp.1.ne' hq.1.ne' hz.ne' hz₁ hm hL
  change _ * J / (W*H) = _ at hwM
  change _ * J / (W*H) / z^2 = _ at hwL
  rw [← hP] at hwM hwL
  have hdM := congrArg (fun x : ℝ => x*(W*H)) hwM
  have hdL := congrArg (fun x : ℝ => x*(W*H)) hwL
  simp only [div_mul_cancel₀ _ (mul_ne_zero hW.ne' hH)] at hdM
  rw [show P*J/(W*H)/z^2*(W*H) = P*J/z^2 by
    field_simp [mul_ne_zero hW.ne' hH,hz.ne']] at hdL
  have hC (j : Fin 2) : DifferentiableAt ℝ (G j) A := by
    have hS : ContDiffAt ℝ 1 (i1FractionScale v z) A := by
      unfold i1FractionScale
      fun_prop (disch := exact hD)
    let Y (t : ℝ) := i1FourRatioElectron (Fin.cons t v) z
    have hY (i : Fin 8) : ContDiffAt ℝ 1 (fun t => Y t i) A := by
      simp only [Y,i1FourRatioElectron_fraction]
      fin_cases i <;> norm_num [i1ScaleAmplitudePoint] <;> fun_prop
    have E := i1FourRatioElectron_fraction v z A
    have h₀ : 0 < Y A 0 := by rw [show Y A = _ from E]; exact mul_pos hs (mul_pos ha.1 hp.1)
    have h₁ : 0 < Y A 1 := by
      rw [show Y A = _ from E]
      exact mul_pos hs (mul_pos ha.1 (sub_pos.mpr hp.2))
    have h₂ : 0 < Y A 2 := zero_lt_one
    have h₃ : 0 < Y A 3 := by
      rw [show Y A = _ from E]
      exact mul_pos hs (mul_pos (sub_pos.mpr ha.2) (sub_pos.mpr hq.2))
    have h₄ : 0 < Y A 4 := by
      rw [show Y A = _ from E]
      exact mul_pos hs (mul_pos (sub_pos.mpr ha.2) hq.1)
    exact (contDiffAt_i1FourPhotonG hY h₀ h₁ h₂ h₃ h₄ j).differentiableAt (by simp)
  have hd : deriv (i1FourFractionSimple v z) A = deriv (G 0) A/z^2-deriv (G 1) A :=
    (((hC 0).hasDerivAt.div_const _).sub (hC 1).hasDerivAt).deriv
  rw [i1AdjustedFractionDensity_eq,he,hd]
  change (_ - _ * P)*J = _
  rw [sub_mul, show i1FourRatioJacob (Fin.cons A v) z*s^3*
      i1FourPhotonDoubleSum (i1FourRatioElectron (Fin.cons A v) z)*J =
      W*s^3*i1FourPhotonDoubleSum (i1FourRatioElectron (Fin.cons A v) z) by
    rw [← hj]; ring]
  rw [show (deriv (G 0) A/z^2-deriv (G 1) A)*P*J =
      (P*J/z^2)*deriv (G 0) A-(P*J)*deriv (G 1) A by ring,hdL,hdM]
  ring

end QED.ThreeLoopE
