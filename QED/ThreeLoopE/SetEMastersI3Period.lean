/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI3PhotonSplit
import QED.ThreeLoopD.SetDMastersI3FValX

/-!
# Reduction to the weight-five I₃ period

The two-photon density contains twice the constant-order density. Its
integral supplies the weight-four term in the derivative. The remaining
period has the two electron parameters and the bubble parameter.
-/

public section

open Real Set MeasureTheory QED.ThreeLoopD
open scoped ENNReal

namespace QED.ThreeLoopE

/-- Domain of the two electron parameters and the bubble parameter. -/
abbrev i3eElectronDom : Set (ℝ × ℝ × ℝ) :=
  Ioo 0 1 ×ˢ (Ioi 0 ×ˢ Ioi 0)

private noncomputable abbrev μx : Measure ℝ := volume.restrict (Ioo 0 1)
private noncomputable abbrev μp : Measure ℝ := volume.restrict (Ioi 0)
private noncomputable abbrev μe : Measure (ℝ × ℝ × ℝ) := μx.prod (μp.prod μp)

private theorem i3eElectronMeasure_eq : volume.restrict i3eElectronDom = μe := by
  unfold i3eElectronDom
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
    Measure.volume_eq_prod, ← Measure.prod_restrict]

private theorem ae_i3eElectronDom : ∀ᵐ z ∂μe, z ∈ i3eElectronDom := by
  rw [← i3eElectronMeasure_eq]
  exact ae_restrict_mem (measurableSet_Ioo.prod (measurableSet_Ioi.prod measurableSet_Ioi))

private theorem ae_i3e_coincidence_excluded :
    ∀ᵐ z : ℝ × ℝ × ℝ ∂μe, z.1 * (1 - z.1) ≠ z.2.1 * z.2.2 := by
  apply (Measure.ae_prod_iff_ae_ae (by measurability)).2
  filter_upwards with x
  apply (Measure.ae_prod_iff_ae_ae (by measurability)).2
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with e he
  have he0 : 0 < e := he
  have hne : ∀ᵐ f ∂(volume : Measure ℝ), f ≠ x * (1 - x) / e := by rw [ae_iff]; simp
  filter_upwards [ae_restrict_of_ae hne] with f hf
  intro h
  exact hf ((eq_div_iff he0.ne').2 (by rw [mul_comm, ← h]))

private theorem i3e_integral_electron_prod {g : ℝ × ℝ × ℝ → ℝ} (hg : Integrable g μe) :
    ∫ z, g z ∂μe = ∫ x in Ioo (0 : ℝ) 1, ∫ e in Ioi (0 : ℝ), ∫ f in Ioi (0 : ℝ), g (x, e, f) := by
  rw [integral_prod _ hg]
  apply integral_congr_ae
  filter_upwards [hg.prod_right_ae] with x hx
  exact integral_prod _ hx

private theorem i3e_integrable_after_photons :
    Integrable (fun z : ℝ × ℝ × ℝ => i3eAfterPhotons (z.1 * (1 - z.1)) z.2.1 z.2.2) μe := by
  let g := fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ) =>
    i3ePhotonWeight (z.1.1 * (1 - z.1.1)) z.2.2 z.1.2.1 z.2.1 z.1.2.2
  have hi : Integrable g (μe.prod (μp.prod μp)) := integrable_i3e_photon_grouped
  refine hi.integral_prod_left.congr ?_
  filter_upwards [hi.prod_right_ae, ae_i3eElectronDom] with z hz hpos
  obtain ⟨x, e, f⟩ := z
  obtain ⟨hx, he, hf⟩ := hpos
  have hc : 0 < x * (1 - x) := mul_pos hx.1 (sub_pos.mpr hx.2)
  change (∫ p, g ((x, e, f), p) ∂μp.prod μp) = _
  rw [integral_prod _ hz]
  calc
    _ = ∫ d3 in Ioi (0 : ℝ), i3eAfterFirstPhoton (x * (1 - x)) e d3 f := by
      refine setIntegral_congr_fun measurableSet_Ioi fun d3 hd3 => ?_
      exact integral_i3e_photon_d1 hc he hd3 hf
    _ = _ := integral_i3e_photon_d3 hc he hf

private theorem i3e_integrable_constant_part :
    let g : ℝ × ℝ × ℝ → ℝ := fun z => i3VF2 (z.1 * (1 - z.1)) z.2.1 z.2.2
    Integrable g μe ∧ ∫ z, g z ∂μe = 2 * π ^ 4 / 15 := by
  intro g
  have hm : Measurable g := by unfold g i3VF2 i3VLI i3VDel; fun_prop
  have hpos : 0 ≤ᵐ[μe] g := by
    filter_upwards [ae_i3eElectronDom, ae_i3e_coincidence_excluded] with z hz he
    have hc : 0 < z.1 * (1 - z.1) := mul_pos hz.1.1 (sub_pos.mpr hz.1.2)
    exact i3E_F2_nonneg hc hz.2.1 hz.2.2 he
  have hflat : ∫⁻ z, ENNReal.ofReal (g z) ∂μe =
      ∫⁻ x in Ioo (0 : ℝ) 1, ∫⁻ e in Ioi (0 : ℝ), ∫⁻ f in Ioi (0 : ℝ),
        ENNReal.ofReal (i3VF2 (x * (1 - x)) e f) := by
    rw [lintegral_prod _ hm.ennreal_ofReal.aemeasurable]
    refine lintegral_congr fun x => ?_
    have hmx : Measurable (fun y => ENNReal.ofReal (g (x, y))) := by fun_prop
    rw [lintegral_prod _ hmx.aemeasurable]
  have hv := i3FInt_zero_eq_lintegral_f2
  rw [← hflat, i3FInt_zero_eq] at hv
  have hv' : (∫⁻ z, ENNReal.ofReal (g z) ∂μe).toReal = 2 * π ^ 4 / 15 := by
    apply Complex.ofReal_injective
    push_cast
    exact hv.symm
  have hfin : ∫⁻ z, ENNReal.ofReal (g z) ∂μe ≠ ∞ := by
    intro ht
    rw [ht, ENNReal.toReal_top] at hv'
    exact (ne_of_gt (by positivity : 0 < (2 * π ^ 4 / 15 : ℝ))) hv'.symm
  exact ⟨(lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable hpos).1 hfin,
    (integral_eq_lintegral_of_nonneg_ae hpos hm.aestronglyMeasurable).trans hv'⟩

private theorem i3e_after_photons_ae :
    (fun z : ℝ × ℝ × ℝ => i3eAfterPhotons (z.1 * (1 - z.1)) z.2.1 z.2.2) =ᵐ[μe]
      (fun z => 2 * i3VF2 (z.1 * (1 - z.1)) z.2.1 z.2.2 +
        i3ePhotonLogPeriod (z.1 * (1 - z.1)) z.2.1 z.2.2) := by
  filter_upwards [ae_i3eElectronDom, ae_i3e_coincidence_excluded] with z hz he
  exact i3eAfterPhotons_eq_two_i3VF2_add (mul_pos hz.1.1 (sub_pos.mpr hz.1.2)) hz.2.1 hz.2.2 he

/-- The subtracted logarithmic period is absolutely integrable. -/
theorem integrableOn_i3ePhotonLogPeriod :
    IntegrableOn (fun z => i3ePhotonLogPeriod (z.1 * (1 - z.1)) z.2.1 z.2.2) i3eElectronDom := by
  rw [IntegrableOn, i3eElectronMeasure_eq]
  have hi := i3e_integrable_after_photons.congr i3e_after_photons_ae
  have hzero := i3e_integrable_constant_part.1.const_mul 2
  refine (hi.sub hzero).congr (Filter.Eventually.of_forall fun z => ?_)
  simp only [Pi.sub_apply, add_sub_cancel_left]

/-- The exact derivative with its weight-four term evaluated. -/
theorem deriv_setDI3F_zero_eq_log_period :
    deriv setDI3F 0 = 2 * (π : ℂ) ^ 4 / 15 +
      ((∫ z in i3eElectronDom,
        i3ePhotonLogPeriod (z.1 * (1 - z.1)) z.2.1 z.2.2) : ℝ) / 2 := by
  have h := i3e_integral_electron_prod i3e_integrable_after_photons
  rw [deriv_setDI3F_zero_eq_electron_integral, ← h, integral_congr_ae i3e_after_photons_ae]
  have hlog := integrableOn_i3ePhotonLogPeriod
  rw [IntegrableOn, i3eElectronMeasure_eq] at hlog
  rw [integral_add (i3e_integrable_constant_part.1.const_mul 2) hlog, integral_const_mul,
    i3e_integrable_constant_part.2, i3eElectronMeasure_eq]
  push_cast
  ring

/-- The excluded electron coincidence is a null set. -/
theorem ae_i3eElectron_noncoincident :
    ∀ᵐ z ∂volume.restrict i3eElectronDom,
      z.1 * (1 - z.1) ≠ z.2.1 * z.2.2 := by
  rw [i3eElectronMeasure_eq]
  exact ae_i3e_coincidence_excluded

end QED.ThreeLoopE
