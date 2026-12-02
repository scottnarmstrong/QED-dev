/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI12RHighSBadFaceTailVal
import QED.ThreeLoopD.SetDMastersI12RHighSBadFaceTailPower
import QED.DimReg.BetaPrime

/-!
# Set (d), master I₁₂: the asymptotic term of the fixed-scale face

Replacing the homogeneous kernel by its large-ratio power makes the
ratio integral a beta-prime integral. The remaining scale integral is a
difference of powers on ((1,infty)).
-/

public section

open Set Filter MeasureTheory Complex

namespace QED.ThreeLoopD

private noncomputable def i12HSFaceTailAsymKernel (ε : ℂ) (p : ℝ × ℝ) : ℂ :=
  (2 - 3 * ε) * (p.2 : ℂ) ^ (-2 * ε) *
    ((p.1 + i12H 0 * p.2 : ℝ) : ℂ) ^ (ε - 2) * ((1 - (p.1 : ℂ) ^ (-ε)) / ε)

private noncomputable def i12HSFaceTailAsymScale (ε : ℂ) (s : ℝ) : ℂ :=
  (s : ℂ) ^ (-ε - 1) * ((1 - (s : ℂ) ^ (-ε)) / ε)

private noncomputable def i12HSFaceTailAsymRatio (ε : ℂ) (r : ℝ) : ℂ :=
  (2 - 3 * ε) * ((r : ℂ) ^ (-2 * ε) * ((1 + i12H 0 * r : ℝ) : ℂ) ^ (ε - 2))

private theorem i12HSFaceTailAsym_scale {ε : ℂ} (h0 : 0 < ε.re) :
    IntegrableOn (i12HSFaceTailAsymScale ε) (Ioi 1) ∧
    (∫ s in Ioi (1 : ℝ), i12HSFaceTailAsymScale ε s) = 1 / (2 * ε ^ 2) := by
  let f : ℝ → ℂ := fun s => (s : ℂ) ^ (-ε - 1)
  let g : ℝ → ℂ := fun s => (s : ℂ) ^ (-2 * ε - 1)
  have hf : (-ε - 1).re < -1 := by simp; linarith
  have hg : (-2 * ε - 1).re < -1 := by simp; linarith
  have hif : IntegrableOn f (Ioi 1) := integrableOn_Ioi_cpow_of_lt hf zero_lt_one
  have hig : IntegrableOn g (Ioi 1) := integrableOn_Ioi_cpow_of_lt hg zero_lt_one
  have hn : ε ≠ 0 := by
    intro h
    simp [h] at h0
  have he : EqOn (i12HSFaceTailAsymScale ε) (fun s => (f s - g s) / ε) (Ioi 1) := by
    intro s hs
    have hs₀ := zero_lt_one.trans (mem_Ioi.mp hs)
    have h := cpow_add (-ε - 1) (-ε) (ofReal_ne_zero.mpr hs₀.ne')
    rw [show -ε - 1 + -ε = -2 * ε - 1 by ring] at h
    unfold i12HSFaceTailAsymScale f g
    dsimp only
    rw [h]
    ring
  refine ⟨IntegrableOn.congr_fun ((hif.sub hig).div_const _) he.symm measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi he, integral_div, integral_sub hif hig]
  dsimp only [f, g]
  rw [integral_Ioi_cpow_of_lt hf zero_lt_one, integral_Ioi_cpow_of_lt hg zero_lt_one,
    sub_add_cancel, sub_add_cancel, ofReal_one, one_cpow, one_cpow]
  field_simp
  ring

private theorem i12HSFaceTailAsym_ratio {ε : ℂ} (h0 : 0 < ε.re) (h1 : ε.re < 1 / 2) :
    IntegrableOn (i12HSFaceTailAsymRatio ε) (Ioi 0) ∧
    (∫ r in Ioi (0 : ℝ), i12HSFaceTailAsymRatio ε r) =
      ((i12H 0 : ℝ) : ℂ) ^ (2 * ε - 1) * ((2 - 3 * ε) * i12HSBw ε) := by
  have ha : 0 < (1 - 2 * ε).re := by simp; linarith
  have hb : 0 < (1 + ε).re := by simp; linarith
  have hH : 0 < i12H 0 := by norm_num [i12H]
  have hA : 1 - 2 * ε - 1 = -2 * ε := by ring
  have hB : 1 - 2 * ε + (1 + ε) = 2 - ε := by ring
  have hC : -(2 - ε) = ε - 2 := by ring
  have hD : -(1 - 2 * ε) = 2 * ε - 1 := by ring
  have hi := DimReg.integrableOn_betaPrime ha hb hH
  have hv := DimReg.integral_betaPrime ha hb hH
  unfold DimReg.betaPrimeIntegrand at hi hv
  rw [hA, hB, hC] at hi hv
  refine ⟨hi.const_mul _, ?_⟩
  unfold i12HSFaceTailAsymRatio i12HSBw
  rw [integral_const_mul, hv, hD]
  ring

private theorem i12HSFaceTailAsym_factor (ε : ℂ) {s r : ℝ} (hs : 0 < s) (hr : 0 < r) :
    i12HSFaceTailAsymKernel ε (s, r) =
      ((s : ℂ)⁻¹ * i12HSFaceTailAsymScale ε s) * i12HSFaceTailAsymRatio ε (r * s⁻¹) := by
  have hH : 0 < i12H 0 := by norm_num [i12H]
  have hsI := inv_pos.mpr hs
  have hrI := mul_pos hr hsI
  have h1 : 0 < 1 + i12H 0 * (r * s⁻¹) := by positivity
  have he : s + i12H 0 * r = s * (1 + i12H 0 * (r * s⁻¹)) := by
    field_simp
  have hterm : (s : ℂ)⁻¹ * (s : ℂ) ^ (-ε - 1) * (s : ℂ) ^ (-(-2 * ε)) =
      (s : ℂ) ^ (ε - 2) := by
    have h : (s : ℂ) ^ (-1 : ℂ) * (s : ℂ) ^ (-ε - 1) * (s : ℂ) ^ (-(-2 * ε)) =
        (s : ℂ) ^ (ε - 2) := by
      rw [← cpow_add _ _ (ofReal_ne_zero.mpr hs.ne'),
        ← cpow_add _ _ (ofReal_ne_zero.mpr hs.ne')]
      congr 1
      ring
    simpa only [cpow_neg, cpow_one, neg_neg] using h
  unfold i12HSFaceTailAsymKernel i12HSFaceTailAsymScale i12HSFaceTailAsymRatio
  dsimp only
  rw [he, DimReg.cpow_ofReal_mul hs.le h1.le, DimReg.cpow_ofReal_mul hr.le hsI.le,
    DimReg.ofReal_inv_cpow hs]
  linear_combination
    -((2 - 3 * ε) * (r : ℂ) ^ (-2 * ε) * ((1 + i12H 0 * (r * s⁻¹) : ℝ) : ℂ) ^ (ε - 2) *
      ((1 - (s : ℂ) ^ (-ε)) / ε)) * hterm

private theorem i12HSFaceTailAsym_fibre (ε : ℂ) {s : ℝ} (hs : 0 < s)
    (hi : IntegrableOn (i12HSFaceTailAsymRatio ε) (Ioi 0)) :
    IntegrableOn (fun r => i12HSFaceTailAsymKernel ε (s, r)) (Ioi 0) ∧
    (∫ r in Ioi (0 : ℝ), i12HSFaceTailAsymKernel ε (s, r)) =
      i12HSFaceTailAsymScale ε s * (∫ r in Ioi (0 : ℝ), i12HSFaceTailAsymRatio ε r) ∧
    (∫ r in Ioi (0 : ℝ), ‖i12HSFaceTailAsymKernel ε (s, r)‖) =
      ‖i12HSFaceTailAsymScale ε s‖ * (∫ r in Ioi (0 : ℝ), ‖i12HSFaceTailAsymRatio ε r‖) := by
  let G := i12HSFaceTailAsymRatio ε
  let C := (s : ℂ)⁻¹ * i12HSFaceTailAsymScale ε s
  have hsI := inv_pos.mpr hs
  have h := fun r (hr : r ∈ Ioi (0 : ℝ)) => i12HSFaceTailAsym_factor ε hs (mem_Ioi.mp hr)
  have h' := (integrableOn_Ioi_comp_mul_right_iff G 0 hsI).2 (by simpa only [zero_mul] using hi)
  refine ⟨IntegrableOn.congr_fun (h'.const_mul C) (fun r hr => (h r hr).symm)
    measurableSet_Ioi, ?_, ?_⟩
  · rw [setIntegral_congr_fun measurableSet_Ioi h, integral_const_mul,
      integral_comp_mul_right_Ioi G 0 hsI, zero_mul, inv_inv, Complex.real_smul]
    change ((s : ℂ)⁻¹ * i12HSFaceTailAsymScale ε s) *
      ((s : ℂ) * (∫ r in Ioi (0 : ℝ), G r)) = _
    have hn := ofReal_ne_zero.mpr hs.ne'
    calc
      _ = ((s : ℂ)⁻¹ * (s : ℂ)) * (i12HSFaceTailAsymScale ε s *
          (∫ r in Ioi (0 : ℝ), G r)) := by ring
      _ = _ := by rw [inv_mul_cancel₀ hn, one_mul]
  · have hn : EqOn (fun r => ‖i12HSFaceTailAsymKernel ε (s, r)‖)
        (fun r => ‖C‖ * ‖G (r * s⁻¹)‖) (Ioi 0) := by
      intro r hr
      dsimp only
      rw [h r hr, norm_mul]
    rw [setIntegral_congr_fun measurableSet_Ioi hn, integral_const_mul,
      integral_comp_mul_right_Ioi (fun r => ‖G r‖) 0 hsI, zero_mul, inv_inv, smul_eq_mul]
    dsimp only [C]
    rw [norm_mul, norm_inv, norm_real, Real.norm_of_nonneg hs.le]
    calc
      _ = (s⁻¹ * s) * (‖i12HSFaceTailAsymScale ε s‖ *
          (∫ r in Ioi (0 : ℝ), ‖G r‖)) := by ring
      _ = _ := by rw [inv_mul_cancel₀ hs.ne', one_mul]

/-- The subtracted power term of the fixed-scale face and its beta value. -/
theorem i12HSFaceTail_asymptotic_integral {ε : ℂ} (h0 : 0 < ε.re) (h1 : ε.re < 1 / 2) :
    IntegrableOn (fun r : ℝ => (2 - 3 * ε) * (r : ℂ) ^ (-2 * ε) * i12HSFaceTailMoment ε r)
      (Ioi 0) ∧
    (∫ r in Ioi (0 : ℝ), (2 - 3 * ε) * (r : ℂ) ^ (-2 * ε) * i12HSFaceTailMoment ε r) =
      ((i12H 0 : ℝ) : ℂ) ^ (2 * ε - 1) * ((2 - 3 * ε) * i12HSBw ε) / (2 * ε ^ 2) := by
  let μ : Measure ℝ := volume.restrict (Ioi (1 : ℝ))
  let ν : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let F := i12HSFaceTailAsymKernel ε
  let G := i12HSFaceTailAsymRatio ε
  let A := i12HSFaceTailAsymScale ε
  obtain ⟨hiA, hvA⟩ := i12HSFaceTailAsym_scale h0
  obtain ⟨hiG, hvG⟩ := i12HSFaceTailAsym_ratio h0 h1
  have hm : Measurable F := by
    unfold F i12HSFaceTailAsymKernel
    fun_prop
  have hF : Integrable F (μ.prod ν) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with s hs
      exact (i12HSFaceTailAsym_fibre ε (zero_lt_one.trans hs) hiG).1
    · refine (hiA.norm.mul_const (∫ r, ‖G r‖ ∂ν)).congr ?_
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with s hs
      exact (i12HSFaceTailAsym_fibre ε (zero_lt_one.trans hs) hiG).2.2.symm
  have hv : (∫ p, F p ∂(μ.prod ν)) =
      ((i12H 0 : ℝ) : ℂ) ^ (2 * ε - 1) * ((2 - 3 * ε) * i12HSBw ε) / (2 * ε ^ 2) := by
    rw [integral_prod F hF]
    have he : (fun s => ∫ r, F (s, r) ∂ν) =ᵐ[μ] fun s => A s * (∫ r, G r ∂ν) := by
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with s hs
      exact (i12HSFaceTailAsym_fibre ε (zero_lt_one.trans hs) hiG).2.1
    rw [integral_congr_ae he, integral_mul_const]
    change (∫ s in Ioi (1 : ℝ), A s) * (∫ r in Ioi (0 : ℝ), G r) = _
    rw [hvA, hvG]
    ring
  have hK : EqOn (fun r => ∫ s, F (s, r) ∂μ)
      (fun r => (2 - 3 * ε) * (r : ℂ) ^ (-2 * ε) * i12HSFaceTailMoment ε r) (Ioi 0) := by
    intro r hr
    have hH : 0 < i12H 0 := by norm_num [i12H]
    have hy := mul_pos hH (mem_Ioi.mp hr)
    have he (s : ℝ) :
        F (s, r) = ((2 - 3 * ε) * (r : ℂ) ^ (-2 * ε)) *
          (((s + i12H 0 * r : ℝ) : ℂ) ^ (ε - 2) * ((1 - (s : ℂ) ^ (-ε)) / ε)) := by
      unfold F i12HSFaceTailAsymKernel
      dsimp only
      ring
    simp_rw [he]
    rw [integral_const_mul]
    exact congrArg (((2 - 3 * ε) * (r : ℂ) ^ (-2 * ε)) * ·)
      (integral_i12HSFaceTailPower h0 (h1.trans (by norm_num)) hy).2
  have hi : IntegrableOn (fun r => ∫ s, F (s, r) ∂μ) (Ioi 0) := hF.integral_prod_right
  refine ⟨hi.congr_fun hK measurableSet_Ioi, ?_⟩
  have hx := integral_prod_symm F hF
  exact (setIntegral_congr_fun measurableSet_Ioi hK).symm.trans (hx.symm.trans hv)

end QED.ThreeLoopD
