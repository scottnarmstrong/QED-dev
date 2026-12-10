/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4P1OuterRatioFinite
public import QED.ThreeLoopE.SetEMastersI4P1OuterPolyEndpoint

/-!
# Set (e), master I₄: finite parts of elementary endpoint primitives

With tangential steps of magnitude one, the finite part of an affine
logarithm agrees with its endpoint value, including at the affine root.
The same simplification gives the finite parts of the elementary
single-logarithm primitives.
-/

@[expose] public section

open Real Polynomial QED.TwoLoop.UnitXClose

namespace QED.ThreeLoopE

theorem i4_outer_affine_log_finite (a e s : ℝ) (hs : s = 1 ∨ s = -1) :
    (i4OuterAffineLogPolynomial a e s).coeff 0 = log (e - a) := by
  have he : -a + 1 * e = e - a := by ring
  rw [i4OuterAffineLogPolynomial, i4_outer_ratio_log_finite, i4OuterRatioLead,
    i4OuterAffineLead, he]
  have h₁ : i4OuterAffineLead 1 0 e s = 1 := by simp [i4OuterAffineLead]
  rw [h₁, div_one]
  by_cases h : e - a = 0
  · rcases hs with rfl | rfl <;> simp [h]
  · simp [h]

private theorem i4_outer_ratio_dilog_affine_finite (a b c e s : ℝ) (hc : c ≠ 0) :
    (i4OuterRatioDilogPolynomial a b c 0 e s).coeff 0 = i4RealDilog ((a + b * e) / c) := by
  have hd : i4OuterAffineLead c 0 e s = c := by simp [i4OuterAffineLead, hc]
  rw [i4_outer_ratio_dilog_finite]
  dsimp only [i4OuterRatioOrder, i4OuterRatioLead, hd]
  rw [show i4OuterAffineOrder c 0 e = 0 by simp [i4OuterAffineOrder], sub_zero]
  by_cases hn : a + b * e = 0
  · by_cases hb : b = 0
    · have ha : a = 0 := by simpa [hb] using hn
      simp [i4OuterAffineOrder, hb, i4OuterAffineLead, ha]
    · simp [i4OuterAffineOrder, hb, hn]
  · simp [i4OuterAffineOrder, i4OuterAffineLead, hn, hc]

theorem i4_outer_pow_coeff_zero (P : Polynomial ℝ) (n : ℕ) :
    (P ^ n).coeff 0 = P.coeff 0 ^ n :=
  map_pow constantCoeff P n

theorem i4_outer_log_pole_finite (a k e s : ℝ) (hs : s = 1 ∨ s = -1) :
    (i4OuterLogPolePolynomial a k e s).coeff 0 =
      if a = k then (1 / 2) * log (e - k) ^ 2
      else log (k - a) * log (e - k) - i4RealDilog ((e - k) / (a - k)) := by
  by_cases h : a = k
  · simp only [i4OuterLogPolePolynomial, ite_eq_left h, mul_coeff_zero, i4_outer_pow_coeff_zero,
      coeff_C_zero, i4_outer_affine_log_finite k e s hs]
  · simp only [i4OuterLogPolePolynomial, ite_eq_right h, coeff_sub, mul_coeff_zero, coeff_C_zero,
      i4_outer_affine_log_finite k e s hs,
      i4_outer_ratio_dilog_affine_finite (-k) 1 (a - k) e s (sub_ne_zero.mpr h)]
    rw [one_mul, neg_add_eq_sub]

theorem i4_outer_log_poly_finite (n : Bool) (a e s : ℝ) (hs : s = 1 ∨ s = -1) :
    (i4OuterLogPolyPolynomial n a e s).coeff 0 =
      if n then (e ^ 2 - a ^ 2) / 2 * log (e - a) - (e ^ 2 / 4 + a * e / 2)
      else (e - a) * log (e - a) - e := by
  cases n <;> simp [i4OuterLogPolyPolynomial, i4_outer_affine_log_finite a e s hs]

theorem i4_outer_log_poly_over_pole_finite (n : Bool) (a b e s : ℝ) :
    (i4OuterLogPolyOverPolePolynomial n a b e s).coeff 0 =
      if n then (1 / 2) * ((i4OuterLogPolyPolynomial true a e s).coeff 0 +
        b * (i4OuterLogPolyPolynomial false a e s).coeff 0 +
        b ^ 2 * (i4OuterLogPolePolynomial a b e s).coeff 0)
      else (i4OuterLogPolyPolynomial false a e s).coeff 0 +
        b * (i4OuterLogPolePolynomial a b e s).coeff 0 := by
  cases n <;> simp only [i4OuterLogPolyOverPolePolynomial, Bool.false_eq_true, ite_false, ite_true,
    coeff_add, mul_coeff_zero, coeff_C_zero]

theorem i4_outer_log_product_poly_finite (n : Bool) (a b e s : ℝ)
    (hs : s = 1 ∨ s = -1) :
    (i4OuterLogProductPolyPolynomial n a b e s).coeff 0 =
      i4OuterPolyPrim n e * log (e - a) * log (e - b) -
        (i4OuterLogPolyOverPolePolynomial n a b e s).coeff 0 -
        (i4OuterLogPolyOverPolePolynomial n b a e s).coeff 0 := by
  simp only [i4OuterLogProductPolyPolynomial, coeff_sub, mul_coeff_zero, coeff_C_zero,
    i4_outer_affine_log_finite _ _ _ hs]

theorem i4_outer_poly_over_pole_finite (n : Bool) (b e s : ℝ) (hs : s = 1 ∨ s = -1) :
    (i4OuterPolyOverPolePolynomial n b e s).coeff 0 =
      if n then (1 / 2) * (e ^ 2 / 2 + b * e + b ^ 2 * log (e - b))
      else e + b * log (e - b) := by
  cases n <;> simp only [i4OuterPolyOverPolePolynomial, Bool.false_eq_true, ite_false, ite_true,
    coeff_add, mul_coeff_zero, coeff_C_zero, i4_outer_affine_log_finite b e s hs]

end QED.ThreeLoopE

end
