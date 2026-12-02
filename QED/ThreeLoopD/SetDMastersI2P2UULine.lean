/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import QED.ThreeLoopD.SetDMastersI3FValPhoton
import QED.ThreeLoopD.SetDMastersI2P1FRect

/-!
# Radial and affine integrals for the squared log-𝒰 moment

A quadratic polynomial of log applied to a positive affine function,
divided by the square of that function, is integrated by elementary
differentiation. The radial and last line integrals of the squared log
moment are two instances of this calculation.
-/

public section

open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace QED.ThreeLoopD

private theorem i2P2UU_lintegral_log_quadratic {p q c α β : ℝ} (hp : 0 < p)
    (hQ : 0 < p * c + q) (hβ : α ^ 2 / 4 ≤ β) :
    (∫⁻ y in Ioi c, ENNReal.ofReal
      ((log (p * y + q) ^ 2 + α * log (p * y + q) + β) / (p * y + q) ^ 2)) =
      ENNReal.ofReal ((log (p * c + q) ^ 2 + (α + 2) * log (p * c + q) + (β + α + 2)) /
        (p * (p * c + q))) := by
  let A (y : ℝ) := p * (y + c) + q
  rw [← i2P1FRect_shift c]
  change (∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal
    ((log (A y) ^ 2 + α * log (A y) + β) / (A y) ^ 2)) = _
  have hA : ∀ y ∈ Ici (0 : ℝ), 0 < A y := by
    intro y hy
    dsimp [A]
    nlinarith [mul_nonneg hp.le hy]
  let P (y : ℝ) := -(log (A y) ^ 2 + (α + 2) * log (A y) + (β + α + 2)) / (p * A y)
  have hd : ∀ y ∈ Ici (0 : ℝ), HasDerivAt P
      ((log (A y) ^ 2 + α * log (A y) + β) / (A y) ^ 2) y := by
    intro y hy
    have hAy := hA y hy
    have dA : HasDerivAt A p y := by
      simpa only [A, id_eq, mul_one] using (((hasDerivAt_id y).add_const c).const_mul p).add_const q
    have dl := dA.log hAy.ne'
    refine (((dl.pow 2).add (dl.const_mul (α + 2))).add_const (β + α + 2)).neg.div
      (dA.const_mul p) (mul_ne_zero hp.ne' hAy.ne') |>.congr_deriv ?_
    simp only [Pi.pow_apply, Pi.neg_apply, Pi.add_apply]
    field_simp [hp.ne', hAy.ne']
    ring
  have hn : ∀ y ∈ Ioi (0 : ℝ), 0 ≤
      (log (A y) ^ 2 + α * log (A y) + β) / (A y) ^ 2 := by
    intro y _
    exact div_nonneg (by nlinarith [sq_nonneg (log (A y) + α / 2)]) (sq_nonneg _)
  have hf : Tendsto A atTop atTop :=
    tendsto_atTop_add_const_right _ q
      ((tendsto_atTop_add_const_right _ c tendsto_id).const_mul_atTop hp)
  have hlog (n : ℕ) : Tendsto (fun t : ℝ => log t ^ n / t) atTop (𝓝 0) := by
    simpa only [one_mul, add_zero] using tendsto_pow_log_div_mul_add_atTop 1 0 n one_ne_zero
  have hl : Tendsto P atTop (𝓝 0) := by
    have h := ((((hlog 2).add ((hlog 1).const_mul (α + 2))).add
      ((hlog 0).const_mul (β + α + 2))).const_mul (-p⁻¹)).comp hf
    simp only [mul_zero, add_zero] at h
    refine h.congr fun y => ?_
    simp only [Function.comp_apply, pow_one, pow_zero, P]
    ring
  rw [i3V_lintegral_Ioi_eq hd hn hl]
  congr 1
  simp only [P, A, zero_add, zero_sub, neg_div, neg_neg]

/-- The radial logarithm square after extracting the line homogeneity. -/
theorem i2P2UU_lintegral_radial {U : ℝ} (hU : 0 < U) :
    (∫⁻ r in Ioi (1 : ℝ), ENNReal.ofReal (log (r ^ 2 * U) ^ 2 / (r ^ 2 * U ^ 2))) =
      ENNReal.ofReal ((log U ^ 2 + 4 * log U + 8) / U ^ 2) := by
  have h := i2P2UU_lintegral_log_quadratic
    (p := 1) (q := 0) (c := 1) (α := log U) (β := log U ^ 2 / 4)
    one_pos (by norm_num) le_rfl
  simp only [one_mul, add_zero, log_one, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero,
    zero_add, div_one] at h
  calc
    _ = ENNReal.ofReal (4 / U ^ 2) *
        ∫⁻ r in Ioi (1 : ℝ), ENNReal.ofReal
          ((log r ^ 2 + log U * log r + log U ^ 2 / 4) / r ^ 2) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_congr_fun measurableSet_Ioi fun r (hr : 1 < r) => ?_
        have hr0 : 0 < r := zero_lt_one.trans hr
        rw [← ENNReal.ofReal_mul (by positivity), log_mul (pow_pos hr0 2).ne' hU.ne',
          log_pow, Nat.cast_ofNat]
        congr 1
        ring
    _ = _ := by
      rw [h, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring

/-- The last affine line integral for the chamber with the first line fixed. -/
theorem i2P2UU_lintegral_lastLine {a b C : ℝ} (ha : 0 < a) (hb : 0 < b) (hC : 0 < C) :
    (∫⁻ c in Ioi C, ENNReal.ofReal
      ((log (a * b + (a + b) * c) ^ 2 + 4 * log (a * b + (a + b) * c) + 8) /
        (a * b + (a + b) * c) ^ 2)) =
      ENNReal.ofReal ((log (a * b + (a + b) * C) ^ 2 + 6 * log (a * b + (a + b) * C) + 14) /
        ((a + b) * (a * b + (a + b) * C))) := by
  have h := i2P2UU_lintegral_log_quadratic (p := a + b) (q := a * b) (c := C)
    (α := 4) (β := 8) (add_pos ha hb) (by positivity) (by norm_num)
  rw [add_comm (a * b) ((a + b) * C)]
  simpa only [← add_comm (a * b) _, show (4 : ℝ) + 2 = 6 by norm_num,
    show (8 : ℝ) + 4 + 2 = 14 by norm_num] using h

end QED.ThreeLoopD
