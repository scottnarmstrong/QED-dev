/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI3PhotonFirst

/-!
# Reduction of the I₃ derivative after one photon integration

Transport of the two signed parts gives absolute integrability in photon
coordinates. Fubini then permits evaluation of the innermost photon integral.
-/

public section

open Real Set MeasureTheory QED.ThreeLoopD
open scoped ENNReal

namespace QED.ThreeLoopE

private noncomputable abbrev i3eXMeasure : Measure ℝ := volume.restrict (Ioo 0 1)
private noncomputable abbrev i3ePosMeasure : Measure ℝ := volume.restrict (Ioi 0)

private noncomputable def i3ePhotonMeasure : Measure (ℝ × ℝ × ℝ × ℝ × ℝ) :=
  i3eXMeasure.prod (i3ePosMeasure.prod (i3ePosMeasure.prod (i3ePosMeasure.prod i3ePosMeasure)))

private noncomputable def i3ePhotonDensity (z : ℝ × ℝ × ℝ × ℝ × ℝ) : ℝ :=
  i3ePhotonWeight (z.1 * (1 - z.1)) z.2.2.2.2 z.2.1 z.2.2.2.1 z.2.2.1

@[fun_prop] private theorem measurable_i3ePhotonDensity : Measurable i3ePhotonDensity := by
  unfold i3ePhotonDensity i3ePhotonWeight i3VDens i3VF i3VU
  fun_prop

private theorem i3e_photon_signed_measure (k : ℝ) :
    ∫⁻ z, ENNReal.ofReal (k * i3ePhotonDensity z) ∂i3ePhotonMeasure =
      ∫⁻ z in i3FDom, ENNReal.ofReal (k * i3eLogWeight z) := by
  rw [i3e_photon_signed_part_all k]
  let g := fun z => ENNReal.ofReal (k * i3ePhotonDensity z)
  have hg : Measurable g := by unfold g; fun_prop
  unfold i3ePhotonMeasure
  change ∫⁻ z, g z ∂_ = _
  rw [lintegral_prod _ hg.aemeasurable]
  refine lintegral_congr fun x => ?_
  rw [lintegral_prod _ (show Measurable (fun y => g (x, y)) by fun_prop).aemeasurable]
  refine lintegral_congr fun e1 => ?_
  rw [lintegral_prod _ (show Measurable (fun y => g (x, e1, y)) by fun_prop).aemeasurable]
  refine lintegral_congr fun e3 => ?_
  rw [lintegral_prod _ (show Measurable (fun y => g (x, e1, e3, y)) by fun_prop).aemeasurable]
  rfl

private theorem integrable_i3ePhotonDensity : Integrable i3ePhotonDensity i3ePhotonMeasure := by
  have hmax (a : ℝ≥0∞) : max a 0 = a := max_eq_left zero_le
  have hpart (k : ℝ) : Integrable (fun z => max (k * i3ePhotonDensity z) 0) i3ePhotonMeasure := by
    have hmeas : Measurable (fun z => max (k * i3ePhotonDensity z) 0) := by fun_prop
    apply (lintegral_ofReal_ne_top_iff_integrable hmeas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun _ => le_max_right _ _)).mp
    simp only [ENNReal.ofReal_max, ENNReal.ofReal_zero, hmax]
    rw [i3e_photon_signed_measure]
    have hi := (integrableOn_i3eLogWeight.const_mul k).pos_part
    have hm : 0 ≤ᵐ[volume.restrict i3FDom] fun z => max (k * i3eLogWeight z) 0 :=
      Filter.Eventually.of_forall fun _ => le_max_right _ _
    have hfin := (lintegral_ofReal_ne_top_iff_integrable hi.aestronglyMeasurable hm).mpr hi
    simpa only [ENNReal.ofReal_max, ENNReal.ofReal_zero, hmax] using hfin
  have hp := (hpart 1).sub (hpart (-1))
  refine hp.congr (Filter.Eventually.of_forall fun z => ?_)
  simp only [Pi.sub_apply, one_mul, neg_mul, max_zero_sub_eq_self]

private theorem integral_i3ePhotonDensity :
    ∫ z in i3FDom, i3eLogWeight z = ∫ z, i3ePhotonDensity z ∂i3ePhotonMeasure := by
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part integrableOn_i3eLogWeight,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part integrable_i3ePhotonDensity]
  simpa only [one_mul, neg_mul] using congrArg₂
    (fun p n : ℝ≥0∞ => p.toReal - n.toReal)
    (i3e_photon_signed_measure 1).symm (i3e_photon_signed_measure (-1)).symm

/-- The density after evaluating the d₁ integral. -/
@[expose] noncomputable def i3eAfterFirstPhoton (c e1 d3 e3 : ℝ) : ℝ :=
  let a := d3 + c + e3
  let b := (c + e1) * d3 + i3VDel c e1 e3
  let a' := a + e3 ^ 2
  let b' := (c + e1 + e1 ^ 2) * d3 + (1 + e1 + e3) * i3VDel c e1 e3
  let k := (e1 * d3 + i3VDel c e1 e3) ^ 2
  i3ePhotonPrimitive a a' k (a / a') - i3ePhotonPrimitive a a' k (b / b')

/-- The derivative integral reduced by exactly one photon integration. -/
theorem deriv_i3FInt_zero_eq_photon_integral :
    deriv i3FInt 0 = ((∫ x in Ioo (0 : ℝ) 1, ∫ e1 in Ioi (0 : ℝ),
      ∫ e3 in Ioi (0 : ℝ), ∫ d3 in Ioi (0 : ℝ),
        i3eAfterFirstPhoton (x * (1 - x)) e1 d3 e3) : ℝ) := by
  rw [deriv_i3FInt_zero_eq_integral, integral_complex_ofReal, integral_i3ePhotonDensity]
  congr 1
  have hi := integrable_i3ePhotonDensity
  unfold i3ePhotonMeasure at hi ⊢
  rw [integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards [hi.prod_right_ae, ae_restrict_mem (μ := volume) measurableSet_Ioo] with x hx hx'
  rw [integral_prod _ hx]
  apply integral_congr_ae
  filter_upwards [hx.prod_right_ae, ae_restrict_mem (μ := volume) measurableSet_Ioi]
    with e1 he1 he1'
  rw [integral_prod _ he1]
  apply integral_congr_ae
  filter_upwards [he1.prod_right_ae, ae_restrict_mem (μ := volume) measurableSet_Ioi]
    with e3 he3 he3'
  rw [integral_prod _ he3]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with d3 hd3
  have hc : 0 < x * (1 - x) := mul_pos hx'.1 (sub_pos.mpr hx'.2)
  exact integral_i3e_photon_d1 hc he1' hd3 he3'

/-- Absolute integrability in photon coordinates, with the two photon variables grouped. -/
theorem integrable_i3e_photon_grouped :
    Integrable (fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ) =>
      i3ePhotonWeight (z.1.1 * (1 - z.1.1)) z.2.2 z.1.2.1 z.2.1 z.1.2.2)
      (((volume.restrict (Ioo (0 : ℝ) 1)).prod
        ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ))))).prod
        ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ))))) := by
  let μx := i3eXMeasure
  let μ := i3ePosMeasure
  let A := measurePreserving_prodAssoc μx (μ.prod μ) (μ.prod μ)
  let B := (MeasurePreserving.id μx).prod (measurePreserving_prodAssoc μ μ (μ.prod μ))
  exact (B.comp A).integrable_comp_of_integrable integrable_i3ePhotonDensity

end QED.ThreeLoopE
