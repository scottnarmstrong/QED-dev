/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4P1OuterLogFinite

/-!
# Set (e), master I₄: finite parts of weighted products of logarithms

Project the two branches of the log-square primitive to their constant
coefficients. The formulas use only affine orders, affine leads,
and ordinary real polylogarithms.
-/

@[expose] public section

open Real Polynomial QED.Polylog

namespace QED.ThreeLoopE

/-- Finite part of the logarithm of an affine quotient at one endpoint. -/
noncomputable def i4OuterRatioLogFinite (a b c d e s : ℝ) : ℝ :=
  log (i4OuterRatioLead a b c d e s)

/-- Finite part of the real dilogarithm of an affine quotient at an endpoint. -/
noncomputable def i4OuterRatioDilogFinite (a b c d e s : ℝ) : ℝ :=
  let n := i4OuterRatioOrder a b c d e
  let v := i4OuterRatioLead a b c d e s
  if n < 0 then
    (if 0 < v then π ^ 2 / 3 else -π ^ 2 / 6) - (1 / 2) * log v ^ 2
  else i4RealDilog (0 ^ n * v)

/-- Finite part of the real trilogarithm of an affine quotient at an endpoint. -/
noncomputable def i4OuterRatioTrilogFinite (a b c d e s : ℝ) : ℝ :=
  let n := i4OuterRatioOrder a b c d e
  let v := i4OuterRatioLead a b c d e s
  if n < 0 then (-π ^ 2 / 6) * log v - (1 / 6) * log v ^ 3
  else if 0 ^ n * v = 1 then zeta3 else i4Trilog (0 ^ n * v)

private theorem i4_outer_ratio_log_finite_eq (a b c d e s : ℝ) :
    (i4OuterRatioLogPolynomial a b c d e s).coeff 0 = i4OuterRatioLogFinite a b c d e s :=
  i4_outer_ratio_log_finite a b c d e s

private theorem i4_outer_ratio_dilog_finite_eq (a b c d e s : ℝ) :
    (i4OuterRatioDilogPolynomial a b c d e s).coeff 0 = i4OuterRatioDilogFinite a b c d e s :=
  i4_outer_ratio_dilog_finite a b c d e s

private theorem i4_outer_ratio_trilog_finite_eq (a b c d e s : ℝ) :
    (i4OuterRatioTrilogPolynomial a b c d e s).coeff 0 = i4OuterRatioTrilogFinite a b c d e s :=
  i4_outer_ratio_trilog_finite a b c d e s

/-- Finite part in each branch of the log-square primitive. -/
noncomputable def i4OuterLogSqFinite (a b c d k e s : ℝ) : ℝ :=
  let L := i4OuterRatioLogFinite a b c d e s
  if k = 0 then (1 / 3) * L ^ 3
  else if k < 0 ∨ i4OuterRatioLead (a - k * c) (b - k * d) c d e s < 0 then
    let M := i4OuterRatioLogFinite (k * c - a) (k * d - b) (k * c) (k * d) e s
    let D := i4OuterRatioDilogFinite a b (k * c) (k * d) e s
    let T := i4OuterRatioTrilogFinite a b (k * c) (k * d) e s
    L ^ 2 * M + 2 * (L * D) - 2 * T
  else
    let M := i4OuterRatioLogFinite (a - k * c) (b - k * d) a b e s
    let D := i4OuterRatioDilogFinite (k * c) (k * d) a b e s
    let T := i4OuterRatioTrilogFinite (k * c) (k * d) a b e s
    (1 / 3) * L ^ 3 + L ^ 2 * M - 2 * (L * D) - 2 * T

theorem i4_outer_logsq_finite (a b c d k e s : ℝ) :
    (i4OuterLogSqPolynomial a b c d k e s).coeff 0 =
      i4OuterLogSqFinite a b c d k e s := by
  by_cases hk : k = 0
  · simp only [i4OuterLogSqPolynomial, i4OuterLogSqFinite, ite_eq_left hk, mul_coeff_zero,
      coeff_C_zero, i4_outer_pow_coeff_zero, i4_outer_ratio_log_finite_eq]
  · by_cases h : k < 0 ∨ i4OuterRatioLead (a - k * c) (b - k * d) c d e s < 0
    · simp only [i4OuterLogSqPolynomial, i4OuterLogSqFinite, ite_eq_right hk, ite_eq_left h,
        i4OuterLogSqSmallPolynomial, mul_coeff_zero, coeff_C_zero, coeff_add, coeff_sub,
        i4_outer_pow_coeff_zero, i4_outer_ratio_log_finite_eq, i4_outer_ratio_dilog_finite_eq,
        i4_outer_ratio_trilog_finite_eq]
    · simp only [i4OuterLogSqPolynomial, i4OuterLogSqFinite, ite_eq_right hk, ite_eq_right h,
        i4OuterLogSqLargePolynomial, mul_coeff_zero, coeff_C_zero, coeff_add, coeff_sub,
        i4_outer_pow_coeff_zero, i4_outer_ratio_log_finite_eq, i4_outer_ratio_dilog_finite_eq,
        i4_outer_ratio_trilog_finite_eq]

/-- Finite part of the primitive of a squared ratio logarithm over a pole. -/
noncomputable def i4OuterLogSqRatioFinite (a b c d k e s : ℝ) : ℝ :=
  if b * c - a * d = 0 then log (if d = 0 then a / c else b / d) ^ 2 * log (e - k)
  else if d = 0 then i4OuterLogSqFinite a b c d ((a + b * k) / c) e s
  else if c + d * k = 0 then -i4OuterLogSqFinite a b c d (b / d) e s
  else i4OuterLogSqFinite a b c d ((a + b * k) / (c + d * k)) e s -
    i4OuterLogSqFinite a b c d (b / d) e s

theorem i4_outer_logsq_ratio_finite (a b c d k e s : ℝ) (hs : s = 1 ∨ s = -1) :
    (i4OuterLogSqRatioPolynomial a b c d k e s).coeff 0 =
      i4OuterLogSqRatioFinite a b c d k e s := by
  by_cases hdet : b * c - a * d = 0
  · simp only [i4OuterLogSqRatioPolynomial, i4OuterLogSqRatioFinite, ite_eq_left hdet,
      mul_coeff_zero, coeff_C_zero]
    rw [← i4OuterAffineLogPolynomial, i4_outer_affine_log_finite _ _ _ hs]
  · by_cases hd : d = 0
    · simp only [i4OuterLogSqRatioPolynomial, i4OuterLogSqRatioFinite, ite_eq_right hdet,
        ite_eq_left hd, i4_outer_logsq_finite]
    · by_cases hk : c + d * k = 0
      · simp only [i4OuterLogSqRatioPolynomial, i4OuterLogSqRatioFinite, ite_eq_right hdet,
          ite_eq_right hd, ite_eq_left hk, coeff_neg, i4_outer_logsq_finite]
      · simp only [i4OuterLogSqRatioPolynomial, i4OuterLogSqRatioFinite, ite_eq_right hdet,
          ite_eq_right hd, ite_eq_right hk, coeff_sub, i4_outer_logsq_finite]

/-- Finite part of a product of two affine logarithms integrated over a pole. -/
noncomputable def i4OuterLogProductPoleFinite (a b k e s : ℝ) : ℝ :=
  let A := i4OuterBoundarySign a e s
  let B := i4OuterBoundarySign b e s
  (1 / 2) * (i4OuterLogSqRatioFinite (-A * a) A 1 0 k e s +
    i4OuterLogSqRatioFinite (-B * b) B 1 0 k e s -
    i4OuterLogSqRatioFinite (-A * a) A (-B * b) B k e s)

theorem i4_outer_log_product_pole_finite (a b k e s : ℝ) (hs : s = 1 ∨ s = -1) :
    (i4OuterLogProductPolePolynomial a b k e s).coeff 0 =
      i4OuterLogProductPoleFinite a b k e s := by
  simp only [i4OuterLogProductPolePolynomial, i4OuterLogProductPoleFinite, mul_coeff_zero,
    coeff_C_zero, coeff_add, coeff_sub, i4_outer_logsq_ratio_finite _ _ _ _ _ _ _ hs]

end QED.ThreeLoopE

end
