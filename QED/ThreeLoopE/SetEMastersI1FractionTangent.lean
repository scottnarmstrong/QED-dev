/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI1FractionVector
public import QED.ThreeLoopE.SetEMastersI1PhotonDifferentiable
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Electron tangent along a ratio fiber

Multiplying the fraction derivative by the affine gap and the pair
weight clears its denominators. The resulting electron tangent can be
used in place of differentiating the original rational path.
-/

public section

namespace QED.ThreeLoopE

/-- Electron tangent at fixed ratio, multiplied by the pair weight and the gap. -/
@[expose] def i1FractionElectronTangent (s A p q : ℝ) : Fin 8 → ℝ :=
  let W := A*(1-A)
  let H := A*p*(1-p)-(1-A)*q*(1-q)
  let T := p*(1-p)+q*(1-q)
  let V := p*q+(W*T-(1-2*A)*H)*s
  ![(V*A+s*(W*H))*p,(V*A+s*(W*H))*(1-p),0,
    (V*(1-A)-s*(W*H))*(1-q),(V*(1-A)-s*(W*H))*q,0,0,0]

/-- The scaled tangent is polynomial in the scale, the pair fraction and internal fractions. -/
theorem hasDerivAt_i1FractionElectron_scaled {p q z A : ℝ}
    (hW : A*(1-A) ≠ 0) (hQ : i1RatioDenominator p q z ≠ 0)
    (hH : A*p*(1-p)-(1-A)*q*(1-q) ≠ 0) :
    let v : Fin 2 → ℝ := ![p,q]
    let s := i1FractionScale v z A
    let W := A*(1-A)
    let H := A*p*(1-p)-(1-A)*q*(1-q)
    HasDerivAt (fun t => i1FourRatioElectron (Fin.cons (A+(W*H)*t) v) z)
      (i1FractionElectronTangent s A p q) 0 := by
  let v : Fin 2 → ℝ := ![p,q]
  let s := i1FractionScale v z A
  let W := A*(1-A)
  let H := A*p*(1-p)-(1-A)*q*(1-q)
  let T := p*(1-p)+q*(1-q)
  let V := p*q+(W*T-(1-2*A)*H)*s
  let α (t : ℝ) := A+(W*H)*t
  have ha : HasDerivAt α (W*H) 0 := by
    simpa only [mul_one] using (((hasDerivAt_id' (0 : ℝ)).const_mul (W*H)).const_add A)
  have he : A = α 0 := by simp [α]
  have hs : HasDerivAt (fun t => i1FractionScale v z (α t)) V 0 := by
    have H' := (hasDerivAt_i1FractionScale_affine hW hQ hH).comp_of_eq 0 ha he
    exact H'.congr_deriv (div_mul_cancel₀ _ (mul_ne_zero hW hH))
  change HasDerivAt (fun t => i1FourRatioElectron (Fin.cons (α t) v) z) _ 0
  rw [hasDerivAt_pi]
  intro i
  simp only [i1FourRatioElectron_fraction]
  have hu := (hs.mul ha).mul_const p
  have hv := (hs.mul ha).mul_const (1-p)
  have hc := (hs.mul (ha.const_sub 1)).mul_const (1-q)
  have hd := (hs.mul (ha.const_sub 1)).mul_const q
  have he' : α 0 = A := he.symm
  fin_cases i
  · change HasDerivAt (fun t => i1FractionScale v z (α t)*(α t*p))
      ((V*A+s*(W*H))*p) 0
    simpa only [Pi.mul_apply,he',← mul_assoc] using hu
  · change HasDerivAt (fun t => i1FractionScale v z (α t)*(α t*(1-p)))
      ((V*A+s*(W*H))*(1-p)) 0
    simpa only [Pi.mul_apply,he',← mul_assoc] using hv
  · exact hasDerivAt_const _ _
  · change HasDerivAt (fun t => i1FractionScale v z (α t)*((1-α t)*(1-q)))
      ((V*(1-A)-s*(W*H))*(1-q)) 0
    simpa only [Pi.mul_apply,he',← mul_assoc,mul_neg,← sub_eq_add_neg] using hc
  · change HasDerivAt (fun t => i1FractionScale v z (α t)*((1-α t)*q))
      ((V*(1-A)-s*(W*H))*q) 0
    simpa only [Pi.mul_apply,he',← mul_assoc,mul_neg,← sub_eq_add_neg] using hd
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_const _ _

/-- Along two paths with the same tangent the simple group has the same derivative. -/
theorem deriv_i1FourPhotonG_eq_of_tangent {Y Z : ℝ → Fin 8 → ℝ} {a b : ℝ}
    {d : Fin 8 → ℝ} (hY : HasDerivAt Y d a) (hZ : HasDerivAt Z d b) (he : Y a = Z b)
    (h0 : 0 < Y a 0) (h1 : 0 < Y a 1) (h2 : 0 < Y a 2) (h3 : 0 < Y a 3) (h4 : 0 < Y a 4)
    (j : Fin 2) :
    deriv (fun t => i1FourPhotonG (Y t) j) a =
      deriv (fun t => i1FourPhotonG (Z t) j) b := by
  have h := (differentiableAt_i1FourPhotonG h0 h1 h2 h3 h4 j).hasFDerivAt
  exact (h.comp_hasDerivAt a hY).deriv.trans (h.comp_hasDerivAt_of_eq b hZ he).deriv.symm

end QED.ThreeLoopE
