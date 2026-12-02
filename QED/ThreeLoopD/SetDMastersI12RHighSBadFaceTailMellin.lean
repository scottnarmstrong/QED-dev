/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI12RHighSBadFaceTail
import QED.ThreeLoopD.SetDMastersI12RHighSDom
import QED.DimReg.BetaPrime

/-!
# Set (d), master I₁₂: Mellin substitution on the fixed-scale face

At fixed (s>1), the coordinate (r=us/((1-u)h(0))) normalizes
the second argument of the homogeneous kernel to one.
-/

public section

open Set Filter MeasureTheory Complex

namespace QED.ThreeLoopD

/-- Fixed-scale face after changing the angular coordinate to the half-line. -/
@[expose] noncomputable def i12HSFaceTailMellinKernel (ε : ℂ) (p : ℝ × ℝ) : ℂ :=
  (p.2 : ℂ) ^ ε * ((p.1 + i12H 0 * p.2 : ℝ) : ℂ) ^ (ε - 2) *
    i12Phi0 ε p.2 1 * ((1 - (p.1 : ℂ) ^ (-ε)) / ε)

private theorem i12HSFaceTailMellin_point (ε : ℂ) {s u : ℝ} (hs : 0 < s)
    (hu : u ∈ Ioo (0 : ℝ) 1) :
    |DimReg.betaPrimeSubstDeriv (i12H 0 / s) u| •
      i12HSFaceTailMellinKernel ε (s, DimReg.betaPrimeSubst (i12H 0 / s) u) =
      i12HSFaceTailKernel ε (s, u) := by
  let H := i12H 0
  have hH : 0 < H := by change 0 < i12H 0; norm_num [i12H]
  have hv : 0 < 1 - u := sub_pos.mpr hu.2
  have hr : DimReg.betaPrimeSubst (H / s) u = (u * s) / ((1 - u) * H) := by
    unfold DimReg.betaPrimeSubst
    field_simp
  have hd : DimReg.betaPrimeSubstDeriv (H / s) u = s / (H * (1 - u) ^ 2) := by
    unfold DimReg.betaPrimeSubstDeriv
    field_simp
  have hd₀ : 0 < s / (H * (1 - u) ^ 2) := by positivity
  have hq : s + H * ((u * s) / ((1 - u) * H)) = s / (1 - u) := by
    field_simp
    ring
  have hΦ := i12Phi0_mul_mul ε (mul_pos hv hH)
    (div_pos (mul_pos hu.1 hs) (mul_pos hv hH)) one_pos
  rw [show (1 - u) * H * (u * s / ((1 - u) * H)) = u * s by field_simp, mul_one] at hΦ
  rw [i12HSFaceTailMellinKernel, i12HSFaceTailKernel, i12HSG1]
  change |DimReg.betaPrimeSubstDeriv (H / s) u| •
    (_ * _ * _ * _) = (s : ℂ) ^ (2 * ε - 1) *
      ((H : ℂ) ^ (2 * ε - 1) * (↑(u * (1 - u)) : ℂ) ^ ε *
        i12Phi0 ε (u * s) ((1 - u) * H)) * _
  rw [hr, hd, abs_of_pos hd₀, hq, hΦ, Complex.real_smul]
  have he : ((s / (H * (1 - u) ^ 2) : ℝ) : ℂ) =
      exp (Real.log (s / (H * (1 - u) ^ 2)) : ℝ) := by
    rw [← ofReal_exp, Real.exp_log hd₀]
  rw [he, i12_cpow_lin (div_pos (mul_pos hu.1 hs) (mul_pos hv hH)),
    i12_cpow_lin (div_pos hs hv), i12_cpow_lin hs (2 * ε - 1), i12_cpow_lin hH,
    i12_cpow_lin (mul_pos hu.1 hv), i12_cpow_lin (mul_pos hv hH)]
  have he' : exp (Real.log (s / (H * (1 - u) ^ 2)) : ℝ) *
        (exp (ε * ↑(Real.log (u * s / ((1 - u) * H)))) *
          exp ((ε - 2) * ↑(Real.log (s / (1 - u))))) =
      exp ((2 * ε - 1) * ↑(Real.log s)) *
        (exp ((2 * ε - 1) * ↑(Real.log H)) *
          (exp (ε * ↑(Real.log (u * (1 - u)))) *
            exp ((-3 * ε) * ↑(Real.log ((1 - u) * H))))) := by
    simp only [← exp_add]
    congr 1
    rw [Real.log_div hs.ne' (by positivity : 0 < H * (1 - u) ^ 2).ne',
      Real.log_div (mul_pos hu.1 hs).ne' (mul_pos hv hH).ne', Real.log_div hs.ne' hv.ne',
      Real.log_mul hH.ne' (by positivity : 0 < (1 - u) ^ 2).ne',
      Real.log_pow, Real.log_mul hu.1.ne' hs.ne', Real.log_mul hv.ne' hH.ne',
      Real.log_mul hu.1.ne' hv.ne']
    push_cast
    ring
  linear_combination (norm := ring_nf)
    i12Phi0 ε (u * s / ((1 - u) * H)) 1 * ((1 - (s : ℂ) ^ (-ε)) / ε) * he'

private theorem i12HSFaceTailMellin_fibre (ε : ℂ) {s : ℝ} (hs : 1 < s)
    (hi : IntegrableOn (fun u => i12HSFaceTailKernel ε (s, u)) (Ioo 0 1)) :
    IntegrableOn (fun r => i12HSFaceTailMellinKernel ε (s, r)) (Ioi 0) ∧
    (∫ r in Ioi (0 : ℝ), i12HSFaceTailMellinKernel ε (s, r)) =
      (∫ u in Ioo (0 : ℝ) 1, i12HSFaceTailKernel ε (s, u)) ∧
    (∫ r in Ioi (0 : ℝ), ‖i12HSFaceTailMellinKernel ε (s, r)‖) =
      (∫ u in Ioo (0 : ℝ) 1, ‖i12HSFaceTailKernel ε (s, u)‖) := by
  let c := i12H 0 / s
  have hs₀ := zero_lt_one.trans hs
  have hc : 0 < c := div_pos (by norm_num [i12H]) hs₀
  have hd : ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt (DimReg.betaPrimeSubst c)
      (DimReg.betaPrimeSubstDeriv c u) (Ioo 0 1) u := fun _ hu =>
    DimReg.hasDerivWithinAt_betaPrimeSubst hc hu
  have hj := DimReg.injOn_betaPrimeSubst hc
  have himg := DimReg.image_betaPrimeSubst hc
  have he := fun u (hu : u ∈ Ioo (0 : ℝ) 1) => i12HSFaceTailMellin_point ε hs₀ hu
  refine ⟨?_, ?_, ?_⟩
  · rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hd hj]
    exact hi.congr_fun (fun u hu => (he u hu).symm) measurableSet_Ioo
  · rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd hj]
    exact setIntegral_congr_fun measurableSet_Ioo he
  · rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd hj]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
    have h := congrArg norm (he u hu)
    simpa only [norm_smul, Real.norm_eq_abs, abs_abs, smul_eq_mul] using h

/-- The absolutely convergent fixed-scale face on the half-line in both variables. -/
theorem i12HSFaceTailMellin_integral {ε : ℂ} (hε : ‖ε‖ < 1 / 100) (h0 : 0 < ε.re) :
    IntegrableOn (i12HSFaceTailMellinKernel ε) (Ioi 1 ×ˢ Ioi 0) ∧
    (∫ p in i12HSFullRegion \ i12HSReg, i12HSFaceTailMain ε p) =
      ∫ p in Ioi (1 : ℝ) ×ˢ Ioi (0 : ℝ), i12HSFaceTailMellinKernel ε p := by
  let μ : Measure ℝ := volume.restrict (Ioi (1 : ℝ))
  let ν : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  let ξ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let F := i12HSFaceTailKernel ε
  let G := i12HSFaceTailMellinKernel ε
  obtain ⟨hi, hv⟩ := i12HSFaceTail_integrable_integral hε h0
  have hF : Integrable F (μ.prod ν) := by
    change Integrable F ((volume.restrict (Ioi (1 : ℝ))).prod (volume.restrict (Ioo (0 : ℝ) 1)))
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact hi
  have hm : Measurable G := by
    unfold G i12HSFaceTailMellinKernel i12Phi0
    fun_prop
  have hae : ∀ᵐ s ∂μ, 1 < s ∧ Integrable (fun u => F (s, u)) ν := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hF.prod_right_ae] with s hs hi'
    exact ⟨hs, hi'⟩
  have hG : Integrable G (μ.prod ξ) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · filter_upwards [hae] with s hs
      exact (i12HSFaceTailMellin_fibre ε hs.1 hs.2).1
    · refine hF.integral_norm_prod_left.congr ?_
      filter_upwards [hae] with s hs
      exact (i12HSFaceTailMellin_fibre ε hs.1 hs.2).2.2.symm
  have he : (∫ p, F p ∂(μ.prod ν)) = ∫ p, G p ∂(μ.prod ξ) := by
    rw [integral_prod F hF, integral_prod G hG]
    apply integral_congr_ae
    filter_upwards [hae] with s hs
    exact (i12HSFaceTailMellin_fibre ε hs.1 hs.2).2.1.symm
  dsimp only [μ, ν, ξ] at hG he
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod] at hG
  rw [Measure.prod_restrict, Measure.prod_restrict, ← Measure.volume_eq_prod] at he
  exact ⟨hG, hv.trans he⟩

end QED.ThreeLoopD
