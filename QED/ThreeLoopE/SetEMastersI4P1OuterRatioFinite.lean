/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4P1OuterRatioSquareEndpoint

/-!
# Set (e), master I₄: finite parts of affine quotient functions

The constant coefficients of the logarithm and polylogarithm
expansions depend only on the leading coefficients and whether the
affine numerator or denominator vanishes at the endpoint.
-/

@[expose] public section

open Real Polynomial QED.Polylog

namespace QED.ThreeLoopE

/-- Order of a nonconstant affine factor at an endpoint. -/
noncomputable def i4OuterAffineOrder (a b e : ℝ) : ℤ :=
  if b ≠ 0 ∧ a + b * e = 0 then 1 else 0

private theorem i4_outer_affine_root_iff {a b e : ℝ} (hb : b ≠ 0) :
    -a / b = e ↔ a + b * e = 0 := by
  rw [div_eq_iff hb]
  constructor <;> intro h <;> linarith [mul_comm b e]

theorem i4_outer_ratio_order_eq (a b c d e : ℝ) :
    i4OuterLocalOrder (i4OuterRatioData a b c d).2 e =
      i4OuterAffineOrder a b e - i4OuterAffineOrder c d e := by
  by_cases hb : b = 0 <;> by_cases hd : d = 0 <;>
    by_cases hn : a + b * e = 0 <;> by_cases hm : c + d * e = 0 <;>
    simp [i4OuterLocalOrder, i4OuterRatioData, i4OuterAffineOrder, hb, hd,
      i4_outer_affine_root_iff, hn, hm]

private theorem i4_outer_affine_lead_eq (a b e s : ℝ) :
    i4OuterAffineLead a b e s =
      (if b = 0 then a else b) * (if b = 0 then 1 else i4OuterLocalAffine (-a / b) e s 0) := by
  by_cases hb : b = 0
  · subst b
    by_cases h : a = 0 <;> simp [i4OuterAffineLead, h]
  · have he : b * (e - -a / b) = a + b * e := by
      field_simp [hb]
      ring
    simp [i4OuterAffineLead, hb, i4OuterLocalAffine, i4_outer_affine_root_iff hb]
    split <;> simp_all

theorem i4_outer_ratio_unit_eq (a b c d e s : ℝ) :
    i4OuterLocalUnit (i4OuterRatioData a b c d).1 (i4OuterRatioData a b c d).2 e s 0 =
      i4OuterRatioLead a b c d e s := by
  rw [i4OuterRatioLead, i4_outer_affine_lead_eq a b, i4_outer_affine_lead_eq c d]
  by_cases hb : b = 0 <;> by_cases hd : d = 0 <;>
    simp [i4OuterLocalUnit, i4OuterRatioData, hb, hd, div_eq_mul_inv, mul_inv_rev] <;> ring

/-- Order of an affine quotient at an endpoint. -/
noncomputable def i4OuterRatioOrder (a b c d e : ℝ) : ℤ :=
  i4OuterAffineOrder a b e - i4OuterAffineOrder c d e

theorem i4_outer_ratio_log_finite (a b c d e s : ℝ) :
    (i4OuterRatioLogPolynomial a b c d e s).coeff 0 =
      log (i4OuterRatioLead a b c d e s) := by
  simp [i4OuterRatioLogPolynomial, i4OuterLogFactorPolynomial, i4_outer_ratio_unit_eq]

theorem i4_outer_ratio_dilog_finite (a b c d e s : ℝ) :
    (i4OuterRatioDilogPolynomial a b c d e s).coeff 0 =
      let n := i4OuterRatioOrder a b c d e
      let v := i4OuterRatioLead a b c d e s
      if n < 0 then
        (if 0 < v then π ^ 2 / 3 else -π ^ 2 / 6) - (1 / 2) * log v ^ 2
      else i4RealDilog (0 ^ n * v) := by
  simp only [i4OuterRatioDilogPolynomial, i4OuterDilogFactorPolynomial, i4OuterRatioOrder,
    i4OuterLogFactorPolynomial, i4_outer_ratio_unit_eq, i4_outer_ratio_order_eq]
  by_cases hn : i4OuterAffineOrder a b e - i4OuterAffineOrder c d e < 0
  · simp only [ite_eq_left hn, ← constantCoeff_apply, map_sub, map_mul, map_pow, map_add]
    simp [sub_neg.mp hn]
  · have hh : ¬ i4OuterAffineOrder a b e < i4OuterAffineOrder c d e :=
      fun h => hn (sub_neg.mpr h)
    simp [hh]

theorem i4_outer_ratio_trilog_finite (a b c d e s : ℝ) :
    (i4OuterRatioTrilogPolynomial a b c d e s).coeff 0 =
      let n := i4OuterRatioOrder a b c d e
      let v := i4OuterRatioLead a b c d e s
      if n < 0 then (-π ^ 2 / 6) * log v - (1 / 6) * log v ^ 3
      else if 0 ^ n * v = 1 then zeta3 else i4Trilog (0 ^ n * v) := by
  simp only [i4OuterRatioTrilogPolynomial, i4OuterTrilogFactorPolynomial, i4OuterRatioOrder,
    i4OuterLogFactorPolynomial, i4_outer_ratio_unit_eq, i4_outer_ratio_order_eq]
  by_cases hn : i4OuterAffineOrder a b e - i4OuterAffineOrder c d e < 0
  · simp only [ite_eq_left hn, ← constantCoeff_apply, map_sub, map_mul, map_pow, map_add]
    simp [sub_neg.mp hn]
  · have hh : ¬ i4OuterAffineOrder a b e < i4OuterAffineOrder c d e :=
      fun h => hn (sub_neg.mpr h)
    simp only [sub_neg, ite_eq_right hh]
    split <;> rename_i h <;> simp [h]

end QED.ThreeLoopE

end
