/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI1SecondPhoton
public import QED.ThreeLoopE.SetEMastersI1ThirdPolys

/-!
# Normalized last-photon density

Identify the physical rational weights with the normalized polynomial
expressions used by partial fractions. Separate each logarithm into the
logs of affine factors.
-/

public section

open Polynomial Real
open scoped BigOperators

namespace QED.ThreeLoopE

/-- An affine factor evaluated at the last-photon coordinate. -/
@[expose] def i1LastValue (y : Fin 8 → ℝ) (i : Fin 14) (x : ℝ) : ℝ :=
  i1AffineAt (i1LastAffine y i) x

/-- Evaluate the affine polynomial as a function of the last photon. -/
theorem i1LastPoly_eval (y : Fin 8 → ℝ) (i : Fin 14) (x : ℝ) :
    (i1LastPoly y i).eval x = i1LastValue y i x := by
  simp [i1LastPoly, i1LastValue, i1AffineAt]

/-- Every last-photon slope is nonnegative. -/
theorem i1LastAffine_slope_nonneg {y : Fin 8 → ℝ} (h0 : 0 < y 0) (h1 : 0 < y 1)
    (h2 : 0 < y 2) (h3 : 0 < y 3) (h4 : 0 < y 4) (i : Fin 14) :
    0 ≤ (i1LastAffine y i).2 := by
  by_cases hi : i = 5
  · rw [hi, i1LastAffine_five_slope]
  exact (i1LastAffine_slope_pos h0 h1 h2 h3 h4 _ hi).le

/-- Other than the affine numerator, every entry is positive on the closed photon ray. -/
theorem i1LastValue_pos {y : Fin 8 → ℝ} (h0 : 0 < y 0) (h1 : 0 < y 1)
    (h2 : 0 < y 2) (h3 : 0 < y 3) (h4 : 0 < y 4)
    (i : Fin 14) (hi : i ≠ 8) {x : ℝ} (hx : 0 ≤ x) : 0 < i1LastValue y i x := by
  unfold i1LastValue i1AffineAt
  exact add_pos_of_nonneg_of_pos (mul_nonneg (i1LastAffine_slope_nonneg h0 h1 h2 h3 h4 i) hx)
    (i1LastAffine_intercept_pos h0 h1 h2 h3 h4 i hi)

/-- Factor an affine expression into its nonzero slope times the translated variable. -/
theorem i1LastValue_multiplier {y : Fin 8 → ℝ} {i : Fin 14}
    (hi : (i1LastAffine y i).2 ≠ 0) (x : ℝ) :
    (i1LastAffine y i).2 * (x - (-(i1LastAffine y i).1 / (i1LastAffine y i).2)) =
      i1LastValue y i x := by
  unfold i1LastValue i1AffineAt
  field_simp
  ring

/-- Introduce the monic squared denominator for the determinant ratio. -/
theorem i1LastEdgeWeight_eval {y : Fin 8 → ℝ} {x : ℝ}
    (h8 : (i1LastAffine y 8).2 ≠ 0) (h9 : (i1LastAffine y 9).2 ≠ 0) :
    (i1LastEdgePoly y).eval x / (∏ i, (x-i1LastEdgeRoot y i)^2) =
      i1LastEdgeWeight (i1LastValue y 0 x, i1LastValue y 1 x)
        (i1LastValue y 8 x, i1LastValue y 9 x) := by
  have H8 : (i1LastAffine y 8).2 * (x-i1LastEdgeRoot y 0) = i1LastValue y 8 x :=
    i1LastValue_multiplier h8 x
  have H9 : (i1LastAffine y 9).2 * (x-i1LastEdgeRoot y 1) = i1LastValue y 9 x :=
    i1LastValue_multiplier h9 x
  rw [Fin.prod_univ_two]
  simp only [i1LastEdgePoly, eval_mul, eval_C, eval_add, i1LastPoly_eval, i1LastEdgeWeight]
  change _ = (_ * i1LastValue y 8 x + _ * i1LastValue y 9 x) /
    (2 * i1LastValue y 9 x^2 * i1LastValue y 8 x^2)
  rw [← H8, ← H9]
  simp only [mul_pow, mul_inv, div_eq_mul_inv]
  ring

/-- Introduce the three monic squared denominators for an affine logarithm. -/
theorem i1LastWeightPoly_eval {y : Fin 8 → ℝ} (j : Fin 4) (x : ℝ)
    (h0 : 0 < y 0) (h1 : 0 < y 1) (h2 : 0 < y 2) (h3 : 0 < y 3) (h4 : 0 < y 4)
    (hx : 0 ≤ x) (t : Fin 8 → ℝ) (ht : t = Function.update y 7 x) :
    (i1LastWeightPoly y j).eval x / (∏ i, (x-i1LastWeightRoot y j i)^2) =
      i1LastLogWeight (i1RawA t)
        ((![(i1RawA t), (i1RawB t), (i1RawC t), (i1RawD t)] : Fin 4 → ℝ × ℝ) j)
        (i1RawQ t) (i1LastExtra j) := by
  let k := (i1LastFactorIndex j).1
  let l := (i1LastFactorIndex j).2
  let r := i1LastWeightRoot y j
  have hs (i : Fin 14) (hi : i ≠ 5) : (i1LastAffine y i).2 ≠ 0 :=
    (i1LastAffine_slope_pos h0 h1 h2 h3 h4 i hi).ne'
  have hk : k ≠ 5 := by fin_cases j <;> decide
  have hl : l ≠ 5 := by fin_cases j <;> decide
  have hk8 : k ≠ 8 := by fin_cases j <;> decide
  have hl8 : l ≠ 8 := by fin_cases j <;> decide
  have h9 := hs 9 (by decide)
  have he (i : Fin 14) : i1LastOriginal t i = i1LastValue y i x := by
    exact ht ▸ i1LastOriginal_update y i x
  have hE : i1LastIntercept (i1RawA t) (i1RawQ t) = i1LastValue y 10 x * i1LastValue y 11 x := by
    rw [← he 10, ← he 11]
    exact i1RawA_center_factor t
  have hF : i1LastIntercept (![i1RawA t, i1RawB t, i1RawC t, i1RawD t] j) (i1RawQ t) =
      i1LastValue y k x * i1LastValue y l x := by
    rw [← he k, ← he l]
    fin_cases j
    · exact i1RawA_center_factor t
    · exact i1RawB_center_factor t
    · exact i1RawC_center_factor t
    · exact i1RawD_center_factor t
  have hA : (i1RawA t).2 = i1LastValue y 1 x := he 1
  have hL : (![i1RawA t, i1RawB t, i1RawC t, i1RawD t] j).2 =
      i1LastValue y (i1LastRawIndex j) x := by
    rw [← he]
    fin_cases j <;> rfl
  have hM : (i1RawQ t).2 = i1LastValue y 9 x := he 9
  have hrk : r 1 = -(i1LastAffine y k).1/(i1LastAffine y k).2 := by
    fin_cases j <;> rfl
  have hrl : r 2 = -(i1LastAffine y l).1/(i1LastAffine y l).2 := by
    fin_cases j <;> rfl
  have hm : (i1LastAffine y 9).2 * (x-r 0) = i1LastValue y 9 x :=
    i1LastValue_multiplier h9 x
  have hk' : (i1LastAffine y k).2 * (x-r 1) = i1LastValue y k x := by
    rw [hrk]
    exact i1LastValue_multiplier (hs k hk) x
  have hl' : (i1LastAffine y l).2 * (x-r 2) = i1LastValue y l x := by
    rw [hrl]
    exact i1LastValue_multiplier (hs l hl) x
  have HP : 2 * i1LastValue y 9 x^2 * (i1LastValue y k x * i1LastValue y l x)^2 =
      (2 * (i1LastAffine y 9).2^2 * (i1LastAffine y k).2^2 * (i1LastAffine y l).2^2) *
        ((x-r 0)^2*(x-r 1)^2*(x-r 2)^2) := by
    rw [← hm, ← hk', ← hl']
    ring
  have hp := i1LastValue_pos h0 h1 h2 h3 h4
  have hm0 := (hp 9 (by decide) hx).ne'
  have hkl := mul_ne_zero (hp k hk8 hx).ne' (hp l hl8 hx).ne'
  rw [i1LastLogWeight, hE, hF, hA, hL, hM, Fin.prod_univ_three]
  unfold i1LastWeightPoly
  dsimp only
  simp only [eval_mul, eval_C, eval_add, eval_pow, i1LastPoly_eval]
  change ((2 * (i1LastAffine y 9).2^2 * (i1LastAffine y k).2^2 * (i1LastAffine y l).2^2)⁻¹ *
    _) / ((x-r 0)^2*(x-r 1)^2*(x-r 2)^2) = _
  rw [show ∀ a b c : ℝ, a⁻¹*b/c = b/(a*c) by
    intro a b c
    simp only [div_eq_mul_inv, mul_inv]
    ring, ← HP]
  generalize i1LastValue y 9 x = m at hm0 ⊢
  generalize i1LastValue y k x * i1LastValue y l x = d at hkl ⊢
  field_simp [hm0, hkl]

end QED.ThreeLoopE
