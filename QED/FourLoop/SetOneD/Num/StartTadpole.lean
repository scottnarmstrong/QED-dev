/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetECtMasters
import QED.DimReg.DilValOne
import QED.ThreeLoopE.SetESplitBlocks
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# The value of the unit tadpole

For `2 < d < 4` the integral of `x ^ (-d / 2) exp (-x)` diverges at `x = 0`. Without the divergent
term `x ^ (-d / 2)`, which has the value zero, it is `Γ(1 - d / 2)` by partial integration
(`integral_rpow_mul_exp_sub_one`). So the unit tadpole `ctTFacet` has the value `Γ(1 - d / 2)`
(`tadpole_value`).
-/

public section

open MeasureTheory Set Filter Topology QED.DimReg QED.DimReg.Sector QED.DimReg.LineCont
open QED.DimReg.DilVal QED.ThreeLoopE
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.QuenchedLoop.Num

variable {p : ℝ}

private theorem abs_exp_sub_one {x : ℝ} (hx : 0 < x) :
    |Real.exp (-x) - 1| ≤ x ∧ |Real.exp (-x) - 1| ≤ 1 := by
  have h1 := Real.add_one_le_exp (-x)
  have h2 := Real.exp_pos (-x)
  have h3 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  rw [abs_of_nonpos (by linarith)]
  constructor <;> linarith

theorem integrableOn_rpow_mul_exp_sub_one (h1 : -2 < p) (h2 : p < -1) :
    IntegrableOn (fun x : ℝ => x ^ p * (Real.exp (-x) - 1)) (Ioi 0) := by
  have hm : Measurable fun x : ℝ => x ^ p * (Real.exp (-x) - 1) := by fun_prop
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ?_ ?_
  · have h : IntegrableOn (fun x : ℝ => x ^ (p + 1)) (Ioc 0 1) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))
    refine h.mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx.1 _),
      Real.rpow_add_one hx.1.ne']
    exact mul_le_mul_of_nonneg_left (abs_exp_sub_one hx.1).1 (Real.rpow_nonneg hx.1.le _)
  · refine (integrableOn_Ioi_rpow_of_lt h2 one_pos).mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have h0 : 0 < x := one_pos.trans hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos h0 _)]
    exact mul_le_of_le_one_right (Real.rpow_nonneg h0.le _) (abs_exp_sub_one h0).2

/-- **The Gamma function below zero** as a convergent integral. -/
theorem integral_rpow_mul_exp_sub_one (h1 : -2 < p) (h2 : p < -1) :
    ∫ x in Ioi (0 : ℝ), x ^ p * (Real.exp (-x) - 1) = Real.Gamma (p + 1) := by
  have h0 : p + 1 ≠ 0 := by linarith
  have hG := Real.GammaIntegral_convergent (s := p + 2) (by linarith)
  have hI := integrableOn_rpow_mul_exp_sub_one h1 h2
  have h := integral_Ioi_of_hasDerivAt_of_tendsto (a := 0) (m := 0)
    (f := fun x : ℝ => x ^ (p + 1) * (Real.exp (-x) - 1))
    (f' := fun x : ℝ => (p + 1) * (x ^ p * (Real.exp (-x) - 1)) -
      Real.exp (-x) * x ^ (p + 2 - 1)) ?_ (fun x hx => ?_) ((hI.const_mul _).sub hG) ?_
  · rw [integral_sub (hI.const_mul _) hG, integral_const_mul,
      ← Real.Gamma_eq_integral (by linarith), show p + 2 = p + 1 + 1 by ring,
      Real.Gamma_add_one h0] at h
    simp only [neg_zero, Real.exp_zero, sub_self, mul_zero] at h
    exact mul_left_cancel₀ h0 (sub_eq_zero.1 h)
  · rw [ContinuousWithinAt, neg_zero, Real.exp_zero, sub_self, mul_zero,
      tendsto_zero_iff_abs_tendsto_zero]
    have h3 : Tendsto (fun x : ℝ => x ^ (p + 2)) (𝓝[≥] 0) (𝓝 0) := by
      have := (Real.continuousAt_rpow_const 0 (p + 2) (.inr (by linarith))).tendsto
      rw [Real.zero_rpow (by linarith)] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine squeeze_zero' (.of_forall fun _ => abs_nonneg _) ?_ h3
    filter_upwards [self_mem_nhdsWithin] with x hx
    rcases (show (0 : ℝ) ≤ x from hx).eq_or_lt with rfl | hx
    · simp [Real.zero_rpow (show p + 2 ≠ 0 by linarith)]
    · simp only [Function.comp_apply]
      rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx _), show p + 2 = p + 1 + 1 by ring,
        Real.rpow_add_one hx.ne' (p + 1)]
      exact mul_le_mul_of_nonneg_left (abs_exp_sub_one hx).1 (Real.rpow_nonneg hx.le _)
  · have hx : (0 : ℝ) < x := hx
    have e1 := (Real.hasDerivAt_rpow_const (p := p + 1) (.inl hx.ne')).mul
      (((hasDerivAt_id x).neg.exp).sub_const 1)
    refine e1.congr_deriv ?_
    simp only [id, Pi.neg_apply]
    rw [show p + 1 - 1 = p by ring, show p + 2 - 1 = p + 1 by ring]
    ring
  · rw [tendsto_zero_iff_abs_tendsto_zero]
    have h3 : Tendsto (fun x : ℝ => x ^ (p + 1)) atTop (𝓝 0) := by
      simpa using tendsto_rpow_neg_atTop (y := -(p + 1)) (by linarith)
    refine squeeze_zero' (.of_forall fun _ => abs_nonneg _) ?_ h3
    filter_upwards [eventually_gt_atTop 0] with x hx
    simp only [Function.comp_apply]
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx _)]
    exact mul_le_of_le_one_right (Real.rpow_nonneg hx.le _) (abs_exp_sub_one hx).2

theorem hasVal_rpow_mul_exp (h1 : -2 < p) (h2 : p < -1) :
    HasVal (fun b : Fin 1 → ℝ => ((b 0 ^ p * Real.exp (-b 0) : ℝ) : ℂ))
      (Real.Gamma (p + 1) : ℂ) := by
  obtain ⟨i, e⟩ := Engine.integral_one _ (integrableOn_rpow_mul_exp_sub_one h1 h2)
  have h := (HasVal.of_integrableOn (i.ofReal (𝕜 := ℂ))).add (hasVal_rpow (p := p) h2.ne)
  rw [add_zero, integral_ofReal, e, integral_rpow_mul_exp_sub_one h1 h2] at h
  refine h.congr fun b _ => ?_
  simp only [RCLike.ofReal_eq_complex_ofReal]
  push_cast
  ring

/-- **The value of the unit tadpole** is `Γ(1 - d / 2)`. -/
theorem tadpole_value {d : ℝ} (hd : Irr d) (h2 : 2 < d) (h4 : d < 4) :
    ctTFacet.one d = Complex.Gamma (1 - d / 2) := by
  have h := ctTSplit.hasVal_one hd (by linarith) (by
    rw [FacetFamily.Split.s, show ctTFacet.Lp = 2 from rfl]
    simp
    linarith)
  have h' := hasVal_rpow_mul_exp (p := -(d / 2)) (by linarith) (by linarith)
  rw [h.unique (h'.congr fun b hb => ?_), ← Complex.Gamma_ofReal]
  · congr 1
    push_cast
    ring
  · have hb := mem_orth.1 hb 0
    have hU : ctTSplit.U.eval b = b 0 := by
      simp [ctTSplit, FacetFamily.Split.ofCheck, ctTU, NPoly.eval, mono]
    have hΦ : ctTSplit.Φ.eval b = b 0 ^ 2 := by
      simp [ctTSplit, FacetFamily.Split.ofCheck, ctTΦ, NPoly.eval, mono]
    rw [FacetFamily.Split.schw, hU, hΦ, show b 0 ^ 2 / b 0 = b 0 by field_simp]
    simp

end QED.FourLoop.QuenchedLoop.Num

end
