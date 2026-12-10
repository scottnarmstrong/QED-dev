/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI1ThirdAlphabet
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Logarithms and dilogarithms in the photon endpoint

Separate the rational coefficients from the logarithms when a negative root
is used in the photon primitive. At a coincident affine root the divided
difference has its derivative value.
-/

public section

open Real
open QED.TwoLoop.UnitXClose (dilogI)

namespace QED.ThreeLoopE

private theorem i1MomentSlope_zero : i1LogSlope 0 = 1 := by
  rw [i1LogSlope, dslope_same]
  simpa using (((hasDerivAt_id' (0 : ℝ)).const_add 1).log (by norm_num)).deriv

private theorem i1MomentSlope_ne {t : ℝ} (ht : t ≠ 0) :
    i1LogSlope t = log (1 + t) / t := by
  rw [i1LogSlope, dslope_of_ne _ ht]
  simp [slope_def_field]

/-- At positive slope the endpoint uses the dimensionless ratio of intercept to shifted slope. -/
theorem i1LastPoleMoment_eq_ratio {p s x : ℝ} (hp : 0 < p) (hs : 0 < s) (hx : 0 < x)
    (a b : ℝ) :
    i1LastPoleMoment p s (-x) a b =
      a * (-log p * log x - log x ^ 2 / 2 - dilogI (1 - s / (p*x))) +
        b * (log s + i1LogSlope (s / (p*x) - 1)) / x := by
  have hpx := mul_pos hp hx
  have harg : -((s + p * -x) / (p*x)) = 1 - s / (p*x) := by
    field_simp
    ring
  simp only [i1LastPoleMoment, ite_eq_right hp.ne', i1ThirdReciprocalPrim, neg_neg, harg]
  by_cases hq : s + p * -x = 0
  · have hsp : s = p*x := by linarith
    rw [i1ThirdDoublePrim, ite_eq_left hq, hq]
    simp only [div_zero, hsp, div_self hpx.ne', sub_self,
      i1MomentSlope_zero]
    ring
  · have huv : s / (p*x) - 1 = (s + p * -x) / (p*x) := by
      field_simp
      ring
    have hu : s / (p*x) - 1 ≠ 0 := by
      rw [huv]
      exact div_ne_zero hq hpx.ne'
    have hlog : log (1 + (s / (p*x) - 1)) = log s - (log p + log x) := by
      rw [show 1 + (s / (p*x) - 1) = s / (p*x) by ring,
        Real.log_div hs.ne' hpx.ne', Real.log_mul hp.ne' hx.ne']
    have hL : p*x+(s+p * -x) = s := by ring
    rw [i1MomentSlope_ne hu, hlog, huv]
    simp only [i1ThirdDoublePrim, ite_eq_right hq, hL]
    field_simp [hx.ne', hp.ne', hq]
    ring

/-- At zero slope only ordinary logarithms remain. -/
theorem i1LastPoleMoment_zero_slope (s x a b : ℝ) :
    i1LastPoleMoment 0 s (-x) a b =
      a * (-log s * log x) + b * log s / x := by
  simp only [i1LastPoleMoment, ite_true, neg_neg]
  ring

/-- Put the centered endpoint into a single dilogarithm and a logarithmic divided difference. -/
theorem i1LastCenteredMoment_eq_ratio (p s r a b : ℝ) :
    i1LastCenteredMoment p s r a b =
      let k := p / (s + p*r)
      a * (π^2 / 6 + log k ^ 2 / 2 + dilogI (k*r)) +
        b*k * (i1LogSlope (-(k*r)) + log (1 - k*r) - log k) := by
  simp only [i1LastCenteredMoment, i1ThirdCenteredOne, i1ThirdCenteredTwo, mul_neg,
    neg_neg, ← sub_eq_add_neg]
  ring

end QED.ThreeLoopE
