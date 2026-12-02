/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI12RHighSBadSplit
public import QED.ThreeLoopD.SetDMastersI12RHighSBadQregBound
public import QED.ThreeLoopD.SetDMastersI12RHighSBadF1Pos
import QED.DimReg.BetaPrimeNested

/-!
# Set (d), master I₁₂: exact regularized bulk Mellin integral

The unweighted Mellin kernel supplies the constant part of the positive
kernel. Its difference leaves one power at large ratio, whose integral
is the subtracted positive Mellin value multiplied by an outer beta factor.
-/

public section

open Set Filter MeasureTheory Complex

namespace QED.ThreeLoopD

/-- The absolutely convergent remainder of the bulk Mellin integral. -/
@[expose] noncomputable def i12HSBadQregKernel (ε : ℂ) (p : ℝ × ℝ) : ℂ :=
  let c := p.1 * (1 - p.1)
  (c : ℂ) ^ (-ε - 1) * (p.2 : ℂ) ^ (2 * ε - 1) *
    (i12Phi0 ε (p.2 / c) 1 - (2 - 3 * ε) * ((p.2 / c : ℝ) : ℂ) ^ (-3 * ε)) *
      (i12HSUParam ε (i12HSWofZ p.2) - 1 / (1 - ε))

/-- The regularized two-dimensional Mellin remainder. -/
@[expose] noncomputable def i12HSBadQreg (ε : ℂ) : ℂ :=
  ∫ p in Ioo (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ), i12HSBadQregKernel ε p

private theorem i12HSBadQreg_factor (ε : ℂ) {c z : ℝ} (hc : 0 < c) (hz : 0 < z) :
    (c : ℂ) ^ (-ε - 1) * (z : ℂ) ^ (2 * ε - 1) * ((z / c : ℝ) : ℂ) ^ (-3 * ε) =
      (c : ℂ) ^ (2 * ε - 1) * (z : ℂ) ^ (-ε - 1) := by
  rw [div_eq_mul_inv, DimReg.cpow_ofReal_mul hz.le (inv_nonneg.mpr hc.le),
    DimReg.ofReal_inv_cpow hc]
  have hC := cpow_add (-ε - 1) (-(-3 * ε)) (ofReal_ne_zero.mpr hc.ne')
  have hZ := cpow_add (2 * ε - 1) (-3 * ε) (ofReal_ne_zero.mpr hz.ne')
  rw [show -ε - 1 + -(-3 * ε) = 2 * ε - 1 by ring] at hC
  rw [show 2 * ε - 1 + -3 * ε = -ε - 1 by ring] at hZ
  rw [hC, hZ]
  ring

/-- Exact cancellation and absolute convergence for the regularized Mellin remainder. -/
theorem i12HSBadQreg_eq_mellin {ε : ℂ} (h0 : 0 < ε.re) (h1 : ε.re < 1 / 3) :
    IntegrableOn (i12HSBadQregKernel ε) (Ioo 0 1 ×ˢ Ioi 0) ∧
    i12HSBadMellinPos ε - i12HSBeta ε ε * i12HSMphi ε / (1 - ε) =
      i12HSBadQreg ε + i12HSBeta (2 * ε) (2 * ε) * (2 - 3 * ε) *
        (i12HSBeta (1 - ε) (1 + ε) * (-2 * i12HSBeta (1 - ε) 2 / ε)) := by
  let S := Ioo (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ)
  let μ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  let ν : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let C : ℝ → ℂ := fun y => ((y * (1 - y) : ℝ) : ℂ) ^ (2 * ε - 1)
  let F : ℝ × ℝ → ℂ := fun p => i12HSR1Mellin ε (p.1 * (1 - p.1)) p.2
  let U : ℝ → ℂ := fun z => i12HSUParam ε (i12HSWofZ z)
  let A : ℝ × ℝ → ℂ := fun p => F p * U p.2
  let D : ℝ × ℝ → ℂ := fun p => C p.1 * ((2 - 3 * ε) * i12HSF1PosMellin ε p.2)
  obtain ⟨hF, hvF⟩ := integral_i12HSR1Mellin_unweighted h0 h1
  have hm : MeasurableSet S := measurableSet_Ioo.prod measurableSet_Ioi
  have hMA : Measurable A := by
    refine Measurable.mul ?_ ((measurable_i12HSUParam_wofz ε).comp measurable_snd)
    unfold F i12HSR1Mellin i12Phi0
    fun_prop
  have hAi : IntegrableOn A S := by
    refine (hF.norm.mul_const (1 / (1 - ε.re))).mono' hMA.aestronglyMeasurable
      (ae_restrict_of_forall_mem hm fun p hp => ?_)
    change ‖F p * U p.2‖ ≤ ‖F p‖ * (1 / (1 - ε.re))
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_i12HSUParam_wofz_le h1
      (mem_Ioi.mp hp.2).le) (norm_nonneg _)
  have heA : (∫ p in S, A p) = i12HSBadMellinPos ε := by
    have h : Integrable A (μ.prod ν) := by
      dsimp only [μ, ν]
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact hAi
    rw [show (volume.restrict S) = μ.prod ν by
      dsimp only [S, μ, ν]
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod], integral_prod A h]
    rfl
  obtain ⟨hCi, hCv⟩ := i12HS_beta_c (p := 2 * ε) (by simp; linarith)
  obtain ⟨hMi, hMv⟩ := integral_i12HSF1PosMellin h0 (h1.trans (by norm_num))
  have hDi : IntegrableOn D S := by
    unfold IntegrableOn
    rw [show volume.restrict S = μ.prod ν by
      dsimp only [S, μ, ν]
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]]
    exact hCi.mul_prod (hMi.const_mul _)
  have hDv : (∫ p in S, D p) =
      i12HSBeta (2 * ε) (2 * ε) * (2 - 3 * ε) *
        (i12HSBeta (1 - ε) (1 + ε) * (-2 * i12HSBeta (1 - ε) 2 / ε)) := by
    rw [show volume.restrict S = μ.prod ν by
      dsimp only [S, μ, ν]
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]]
    change (∫ p, C p.1 * ((2 - 3 * ε) * i12HSF1PosMellin ε p.2) ∂(μ.prod ν)) = _
    rw [integral_prod_mul C (fun z => (2 - 3 * ε) * i12HSF1PosMellin ε z), integral_const_mul]
    change (∫ y in Ioo (0 : ℝ) 1, C y) *
      ((2 - 3 * ε) * (∫ z in Ioi (0 : ℝ), i12HSF1PosMellin ε z)) = _
    rw [hCv, hMv]
    ring
  have he : EqOn (fun p => A p - F p / (1 - ε) - D p) (i12HSBadQregKernel ε) S := by
    intro p hp
    have hc := mul_pos hp.1.1 (sub_pos.mpr hp.1.2)
    have hz : 0 < p.2 := hp.2
    have hf := i12HSBadQreg_factor ε hc hz
    unfold A F D C U i12HSR1Mellin i12HSF1PosMellin i12HSBadQregKernel
    dsimp only
    linear_combination
      ((2 - 3 * ε) * (i12HSUParam ε (i12HSWofZ p.2) - 1 / (1 - ε))) * hf
  refine ⟨IntegrableOn.congr_fun ((hAi.sub (hF.div_const _)).sub hDi) he hm, ?_⟩
  have hh := setIntegral_congr_fun (μ := volume) hm he
  have hFi : IntegrableOn (fun p => F p / (1 - ε)) S := hF.div_const _
  have hsub : IntegrableOn (fun p => A p - F p / (1 - ε)) S := hAi.sub hFi
  change (∫ p in S, F p) = _ at hvF
  rw [integral_sub hsub hDi, integral_sub hAi hFi, integral_div, heA, hvF, hDv] at hh
  change _ - _ - _ = i12HSBadQreg ε at hh
  linear_combination hh

end QED.ThreeLoopD
