/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI12RHighSBadBulkNumerator
import QED.ThreeLoopD.SetDMastersI12RHighPt
import QED.Polylog.HPLLowWeight

/-!
# Set (d), master I₁₂: exact Taylor coefficients of the bulk core

Both contributions use the same geometric factor. Combining the
other exponential factors with the gamma ratios yields the
convolution for the central and noncentral contributions.
-/

public section

open Set Real Complex Filter QED.Polylog.HPL QED.Polylog.ParamHPL
open scoped Topology

namespace QED.ThreeLoopD

/-- Slope for the central bulk term. -/
@[expose] noncomputable def i12HSBadBulkPlusSlope (x : ℝ) : ℝ :=
  i12HSBadBulkSlope x + 4 * Real.log 2

/-- Slope for the noncentral bulk term. -/
@[expose] noncomputable def i12HSBadBulkMinusSlope (x : ℝ) : ℝ :=
  i12HSBadBulkSlope x + (-6 * Real.log x + -2 * Real.log 2)

/-- An exponential multiplied by a rescaled balanced gamma ratio. -/
@[expose] noncomputable def i12HSBadBulkGammaExp (s c : ℝ) (e : ℂ) : ℂ :=
  exp ((s : ℂ) * e) * i12HSBadGammaBB ((c : ℂ) * e)

/-- Convolution of the elementary exponential and the balanced gamma ratio. -/
@[expose] noncomputable def i12HSBadBulkGammaExpCoeff (s c : ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), s ^ i / i.factorial * (c ^ (n - i) *
    i12HSBadBulkGammaCoeff (n - i))

theorem analyticAt_i12HSBadBulkGammaExp (s c : ℝ) :
    AnalyticAt ℂ (i12HSBadBulkGammaExp s c) 0 := by
  have h : AnalyticAt ℂ (fun e => i12HSBadGammaBB ((c : ℂ) * e)) 0 :=
    analyticAt_i12HSBadGammaBB.comp_of_eq
    (f := fun e => (c : ℂ) * e) (by fun_prop) (by simp : (c : ℂ) * 0 = 0)
  exact (show AnalyticAt ℂ (fun e => exp ((s : ℂ) * e)) 0 by fun_prop).mul h

private theorem i12HSBadCoeff_bulkGammaExp (s c : ℝ) {n : ℕ} (hn : n < 6) :
    i12HSBadCoeff (i12HSBadBulkGammaExp s c) n = (i12HSBadBulkGammaExpCoeff s c n : ℂ) := by
  have h : AnalyticAt ℂ (fun e => i12HSBadGammaBB ((c : ℂ) * e)) 0 :=
    analyticAt_i12HSBadGammaBB.comp_of_eq
    (f := fun e => (c : ℂ) * e) (by fun_prop) (by simp : (c : ℂ) * 0 = 0)
  unfold i12HSBadBulkGammaExp
  rw [i12HSBadCoeff_mul (by fun_prop) h, i12HSBadBulkGammaExpCoeff]
  push_cast
  apply Finset.sum_congr rfl
  intro i hi
  rw [i12HSBadCoeff_exp, i12HSBadCoeff_rescale analyticAt_i12HSBadGammaBB,
    i12HSBadCoeff_gammaBB (show n - i < 6 by omega)]

/-- Core of the normalized regulator-cleared bulk integrand. -/
@[expose] noncomputable def i12HSBadBulkCore (x : ℝ) (e : ℂ) : ℂ :=
  (1 / 4 : ℂ) * (i12HSBadBulkGammaExp (i12HSBadBulkPlusSlope x) 1 e * i12HSBadBulkN x e) -
    e * ((x : ℂ) ^ 4 * i12HSBadBulkGammaExp (i12HSBadBulkMinusSlope x) (-1 / 2) e)

theorem analyticAt_i12HSBadBulkCore (x : ℝ) : AnalyticAt ℂ (i12HSBadBulkCore x) 0 := by
  have ha := analyticAt_i12HSBadBulkGammaExp (i12HSBadBulkPlusSlope x) 1
  have hb := analyticAt_i12HSBadBulkGammaExp (i12HSBadBulkMinusSlope x) (-1 / 2)
  have hc := analyticAt_i12HSBadBulkN x
  unfold i12HSBadBulkCore
  fun_prop

theorem i12HSBadBulkCleared_eventually {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    i12HSBadBulkCleared 5 x =ᶠ[𝓝 0] fun e =>
      (i12HSBadBulkRational x : ℂ) *
        (i12HSBadBulkU x e * ((1 - 2 * e)⁻¹ * i12HSBadBulkCore x e)) := by
  have hne : ∀ᶠ e : ℂ in 𝓝 0, 1 - 2 * e ≠ 0 := by
    have hc : ContinuousAt (fun e : ℂ => 1 - 2 * e) 0 := by fun_prop
    exact hc.eventually (isOpen_ne.mem_nhds (by norm_num))
  filter_upwards [hne, i12HSBadKBaseNormalized_eventually] with e he hbase
  have hx2 := sq_pos_of_pos hx.1
  have hpow : ((x : ℂ) ^ 2) ^ (2 - 3 * e) =
      (x : ℂ) ^ 4 * exp (((-6 * Real.log x : ℝ) : ℂ) * e) := by
    have hp := i12_cpow_two_sub_three_mul hx2 e
    have hl : -3 * Real.log (x ^ 2) = -6 * Real.log x := by
      rw [Real.log_pow]
      norm_num
      ring
    rw [hl] at hp
    simpa only [ofReal_pow, ← pow_mul] using hp
  rw [i12HSBadBulkCleared_factor _ hx, i12HSBadKBracket_eq_bulkN hx he, hpow,
    i12HSBadKScalar_factor, hbase]
  unfold i12HSBadBulkCore i12HSBadBulkGammaExp i12HSBadBulkPlusSlope i12HSBadBulkMinusSlope
  push_cast
  simp only [add_mul, Complex.exp_add, one_mul]
  ring

private theorem i12HSBadBulkNCoeff_zero (x : ℝ) : i12HSBadBulkNCoeff x 0 = 0 := by
  simp [i12HSBadBulkNCoeff, i12HSBadBulkECoeff, i12HSBadKFCoeff_zero]

theorem i12HSBadBulkCore_zero (x : ℝ) : i12HSBadBulkCore x 0 = 0 := by
  have h := i12HSBadCoeff_bulkN x (show (0 : ℕ) < 5 by decide)
  rw [i12HSBadCoeff_zero, i12HSBadBulkNCoeff_zero, ofReal_zero] at h
  simp [i12HSBadBulkCore, h]

/-- At successor order, a zero constant coefficient removes the final convolution term. -/
theorem i12HSBadCoeff_mul_succ_of_zero {a b : ℂ → ℂ}
    (ha : AnalyticAt ℂ a 0) (hb : AnalyticAt ℂ b 0) (h0 : b 0 = 0) (n : ℕ) :
    i12HSBadCoeff (fun e => a e * b e) (n + 1) =
      ∑ i ∈ Finset.range (n + 1), i12HSBadCoeff a i * i12HSBadCoeff b (n + 1 - i) := by
  rw [i12HSBadCoeff_mul ha hb, Finset.sum_range_succ, Nat.sub_self, i12HSBadCoeff_zero, h0,
    mul_zero, add_zero]

/-- The nonconstant core coefficients, indexed after removing the initial zero. -/
@[expose] noncomputable def i12HSBadBulkCoreCoeff (x : ℝ) (n : ℕ) : ℝ :=
  (1 / 4) * ∑ i ∈ Finset.range (n + 1),
    i12HSBadBulkGammaExpCoeff (i12HSBadBulkPlusSlope x) 1 i * i12HSBadBulkNCoeff x (n + 1 - i)
  - x ^ 4 * i12HSBadBulkGammaExpCoeff (i12HSBadBulkMinusSlope x) (-1 / 2) n

theorem i12HSBadCoeff_bulkCore_succ (x : ℝ) {n : ℕ} (hn : n < 4) :
    i12HSBadCoeff (i12HSBadBulkCore x) (n + 1) = (i12HSBadBulkCoreCoeff x n : ℂ) := by
  let A := i12HSBadBulkGammaExp (i12HSBadBulkPlusSlope x) 1
  let B := i12HSBadBulkGammaExp (i12HSBadBulkMinusSlope x) (-1 / 2)
  have ha : AnalyticAt ℂ A 0 := analyticAt_i12HSBadBulkGammaExp _ _
  have hb : AnalyticAt ℂ B 0 := analyticAt_i12HSBadBulkGammaExp _ _
  have hc := analyticAt_i12HSBadBulkN x
  have hn0 : i12HSBadBulkN x 0 = 0 := by
    simpa [i12HSBadCoeff_zero, i12HSBadBulkNCoeff_zero] using
      i12HSBadCoeff_bulkN x (show (0 : ℕ) < 5 by decide)
  have h₁ : AnalyticAt ℂ (fun e => (1 / 4 : ℂ) * (A e * i12HSBadBulkN x e)) 0 := by
    fun_prop
  have h₂ : AnalyticAt ℂ (fun e => (x : ℂ) ^ 4 * B e) 0 := by fun_prop
  have h₃ : AnalyticAt ℂ (fun e => e * ((x : ℂ) ^ 4 * B e)) 0 := by fun_prop
  change i12HSBadCoeff (fun e => (1 / 4 : ℂ) * (A e * i12HSBadBulkN x e) -
    e * ((x : ℂ) ^ 4 * B e)) (n + 1) = _
  rw [i12HSBadCoeff_sub h₁ h₃, i12HSBadCoeff_const_mul,
    i12HSBadCoeff_mul_succ_of_zero ha hc hn0, i12HSBadCoeff_id_mul h₂,
    i12HSBadCoeff_const_mul, i12HSBadCoeff_bulkGammaExp _ _ (by omega : n < 6)]
  unfold i12HSBadBulkCoreCoeff
  push_cast
  congr 2
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  change i12HSBadCoeff (i12HSBadBulkGammaExp (i12HSBadBulkPlusSlope x) 1) i * _ = _
  rw [i12HSBadCoeff_bulkGammaExp _ _ (by omega : i < 6),
    i12HSBadCoeff_bulkN x (by omega : n + 1 - i < 5)]

private theorem i12HSBadBulkNCoeff_one {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    i12HSBadBulkNCoeff x 1 = 4 * x ^ 4 := by
  have hq : i12HSBadKUnit x = (1 - x) * (1 + x) := by unfold i12HSBadKUnit; ring
  have hl : Real.log (i12HSBadKUnit x) = Real.log (1 - x) + Real.log (1 + x) := by
    rw [hq, Real.log_mul (sub_pos.mpr hx.2).ne' (by linarith [hx.1])]
  have hf : i12HSBadKFCoeff 1 x = i12HSBadBulkECoeff x 1 := by
    simp [i12HSBadKFCoeff, i12HSBadKWords, i12HSBadKScaleWords, prepend, hplSum,
      i12HSBadBulkECoeff, i12HSBadBulkUnitSlope, hl,
      hpl_one hx, hpl_negOne hx]
    ring
  simp [i12HSBadBulkNCoeff, hf, i12HSBadKFCoeff_zero, i12HSBadKSCoeff_zero, i12HSBadBulkECoeff,
    i12HSBadBulkP, i12HSBadKUnit]
  ring

theorem i12HSBadBulkCoreCoeff_zero {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    i12HSBadBulkCoreCoeff x 0 = 0 := by
  simp [i12HSBadBulkCoreCoeff, i12HSBadBulkGammaExpCoeff, i12HSBadBulkGammaCoeff,
    i12HSBadBulkNCoeff_one hx]

end QED.ThreeLoopD
