/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI12RHighSBadF1PosCov
public import QED.ThreeLoopD.SetDMastersI12RHighSBadMellin
public import QED.ThreeLoopD.SetDMastersI12RHighSBadR1Elem
import QED.ThreeLoopD.SetDMastersI12RHighSParU
import QED.DimReg.BetaPrimeNested

/-!
# Set (d), master I₁₂: bounds for the regularized Mellin decomposition

The positive density bounds its inner integral uniformly. The absolute
norm of the homogeneous Mellin factor separates by scaling on the
ratio half-line.
-/

public section

open Set Filter MeasureTheory Complex

namespace QED.ThreeLoopD

/-- Uniform bound for the positive inner integral in the Mellin variable. -/
theorem norm_i12HSUParam_wofz_le {ε : ℂ} (h1 : ε.re < 1 / 3) {z : ℝ} (hz : 0 ≤ z) :
    ‖i12HSUParam ε (i12HSWofZ z)‖ ≤ 1 / (1 - ε.re) := by
  let b : ℝ → ℝ := fun x => x ^ (-ε.re)
  have he : -1 < -ε.re := by linarith
  have hb : IntervalIntegrable b volume 0 1 := intervalIntegral.intervalIntegrable_rpow' he
  have hbi : IntegrableOn b (Ioo 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1 hb
  have hbv : (∫ x in Ioo (0 : ℝ) 1, b x) = 1 / (1 - ε.re) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    dsimp only [b]
    rw [integral_rpow (Or.inl he), Real.one_rpow, Real.zero_rpow (by linarith), sub_zero,
      neg_add_eq_sub]
  rw [i12HSUParam_eq_positive_density ε hz, ← hbv]
  refine norm_integral_le_of_norm_le hbi ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioo fun x hx => ?_
  let w := i12HSWofZ (z * (1 - x))
  have hw : 0 ≤ w := i12HSWofZ_nonneg (mul_nonneg hz (sub_nonneg.mpr hx.2.le))
  have hw₁ : 0 < 1 + w := by positivity
  let t := w / (1 + w)
  have ht0 : 0 ≤ t := div_nonneg hw hw₁.le
  have ht1 : t < 1 := (div_lt_one hw₁).2 (by linarith)
  have hv := sub_pos.mpr ht1
  have hp : 0 ≤ (3 - 2 * ε).re := by simp; linarith
  have ht₂ : 1 ≤ 1 + t := by linarith
  change ‖(x : ℂ) ^ (-ε) * ((1 - t : ℝ) : ℂ) ^ (3 - 2 * ε) / ((1 + t : ℝ) : ℂ)‖ ≤ b x
  rw [norm_div, norm_mul, norm_cpow_eq_rpow_re_of_pos hx.1,
    norm_cpow_eq_rpow_re_of_pos hv, norm_real, Real.norm_of_nonneg (zero_le_one.trans ht₂),
    neg_re]
  have H := Real.rpow_le_one hv.le (show 1 - t ≤ 1 by linarith) hp
  change x ^ (-ε.re) * (1 - t) ^ (3 - 2 * ε).re / (1 + t) ≤ x ^ (-ε.re)
  rw [div_le_iff₀ (zero_lt_one.trans_le ht₂)]
  calc
    _ ≤ x ^ (-ε.re) * 1 := mul_le_mul_of_nonneg_left H (Real.rpow_nonneg hx.1.le _)
    _ ≤ _ := mul_le_mul_of_nonneg_left ht₂ (Real.rpow_nonneg hx.1.le _)

/-- Measurability of the exact complex inner integral. -/
theorem measurable_i12HSUParam_wofz (ε : ℂ) :
    Measurable (fun z : ℝ => i12HSUParam ε (i12HSWofZ z)) := by
  have hm : Measurable (fun p : ℝ × ℝ =>
      (((1 + i12HSWofZ p.1 * p.2 : ℝ) : ℂ) ^ 2)⁻¹ *
        exp ((i12HSUL (i12HSWofZ p.1) p.2 : ℂ) * ε)) := by
    unfold i12HSWofZ i12HSUL
    fun_prop
  unfold i12HSUParam
  exact (by unfold i12HSWofZ; fun_prop : Measurable (fun z : ℝ =>
    (((1 + i12HSWofZ z : ℝ) : ℂ))⁻¹)).mul
      ((hm.stronglyMeasurable.integral_prod_right'
        (ν := volume.restrict (Ioo (0 : ℝ) 1))).measurable)

private theorem i12HS_mellin_fibre {ε : ℂ} (h0 : 0 < ε.re) (h1 : ε.re < 1 / 3) {c : ℝ}
    (hc : 0 < c) :
    IntegrableOn (i12HSR1Mellin ε c) (Ioi 0) ∧
    (∫ z in Ioi (0 : ℝ), i12HSR1Mellin ε c z) = (c : ℂ) ^ (ε - 1) * i12HSMphi ε ∧
    (∫ z in Ioi (0 : ℝ), ‖i12HSR1Mellin ε c z‖) = ‖(c : ℂ) ^ (ε - 1)‖ *
      (∫ r in Ioi (0 : ℝ), ‖(r : ℂ) ^ (2 * ε - 1) * i12Phi0 ε r 1‖) := by
  obtain ⟨hi, hv, hn⟩ := i12HS_scale_mellin h0 h1 (inv_pos.mpr hc)
  let F : ℝ → ℂ := fun z => (z : ℂ) ^ (2 * ε - 1) * i12Phi0 ε (c⁻¹ * z) 1
  have he : i12HSR1Mellin ε c = fun z => (c : ℂ) ^ (-ε - 1) * F z := by
    funext z
    unfold i12HSR1Mellin F
    rw [div_eq_mul_inv, mul_comm z c⁻¹, mul_assoc]
  have hP : (c : ℂ) ^ (-ε - 1) * ((c⁻¹ : ℝ) : ℂ) ^ (-2 * ε) = (c : ℂ) ^ (ε - 1) := by
    rw [DimReg.ofReal_inv_cpow hc, ← cpow_add _ _ (ofReal_ne_zero.mpr hc.ne')]
    congr 1
    ring
  rw [he]
  refine ⟨hi.const_mul _, ?_, ?_⟩
  · rw [integral_const_mul, hv, ← mul_assoc, hP]
  · simp_rw [norm_mul ((c : ℂ) ^ (-ε - 1))]
    rw [integral_const_mul, hn, ← mul_assoc, ← norm_mul, hP]

/-- Joint absolute convergence and exact integral of the unweighted Mellin kernel. -/
theorem integral_i12HSR1Mellin_unweighted {ε : ℂ} (h0 : 0 < ε.re) (h1 : ε.re < 1 / 3) :
    IntegrableOn (fun p : ℝ × ℝ => i12HSR1Mellin ε (p.1 * (1 - p.1)) p.2)
      (Ioo 0 1 ×ˢ Ioi 0) ∧
    (∫ p in Ioo (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ), i12HSR1Mellin ε (p.1 * (1 - p.1)) p.2) =
      i12HSBeta ε ε * i12HSMphi ε := by
  let μ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  let ν : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let C : ℝ → ℂ := fun y => ((y * (1 - y) : ℝ) : ℂ) ^ (ε - 1)
  let F : ℝ × ℝ → ℂ := fun p => i12HSR1Mellin ε (p.1 * (1 - p.1)) p.2
  obtain ⟨hC, hCv⟩ := i12HS_beta_c h0
  have hC' : Integrable C μ := hC
  have hm : Measurable F := by unfold F i12HSR1Mellin i12Phi0; fun_prop
  have hF : Integrable F (μ.prod ν) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with y hy
      exact (i12HS_mellin_fibre h0 h1 (mul_pos hy.1 (sub_pos.mpr hy.2))).1
    · refine (hC'.norm.mul_const
        (∫ r in Ioi (0 : ℝ), ‖(r : ℂ) ^ (2 * ε - 1) * i12Phi0 ε r 1‖)).congr ?_
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with y hy
      exact (i12HS_mellin_fibre h0 h1 (mul_pos hy.1 (sub_pos.mpr hy.2))).2.2.symm
  have hV : (∫ p, F p ∂(μ.prod ν)) = i12HSBeta ε ε * i12HSMphi ε := by
    rw [integral_prod F hF]
    have he : (fun y => ∫ z, F (y, z) ∂ν) =ᵐ[μ] fun y => C y * i12HSMphi ε := by
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with y hy
      exact (i12HS_mellin_fibre h0 h1 (mul_pos hy.1 (sub_pos.mpr hy.2))).2.1
    rw [integral_congr_ae he, integral_mul_const]
    change (∫ y in Ioo (0 : ℝ) 1, C y) * i12HSMphi ε = _
    rw [hCv]
  dsimp only [μ, ν] at hF hV
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod] at hF hV
  exact ⟨hF, hV⟩

end QED.ThreeLoopD
