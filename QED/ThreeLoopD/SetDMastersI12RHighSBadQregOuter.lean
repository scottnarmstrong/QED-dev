/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI12RHighSBadQregJet
public import QED.ThreeLoopD.SetDMastersI12RHighSBadKCov
import QED.ThreeLoopD.SetDMastersI12RHighSBadF1PosCov
import QED.ThreeLoopD.SetDMastersI12RHighDeriv
import QED.ThreeLoopD.SetDMastersI12RHighSMel

/-!
# Set (d), master I₁₂: outer Taylor integral for the regular bulk

The absolute product majorant allows the scale to be integrated last.
At fixed scale the remaining two factors give the quadratic kernel
and the subtracted normalized inner moment.
-/

public section

open Set Filter MeasureTheory Complex Metric
open scoped Topology

namespace QED.ThreeLoopD

/-- Fixed-scale integrand of the regular bulk after both unit fibres are integrated. -/
@[expose] noncomputable def i12HSBadQregOuter (ε : ℂ) (z : ℝ) : ℂ :=
  (z : ℂ) ^ (2 * ε - 1) * i12HSBadKParam ε z *
    (i12HSUParam ε (i12HSWofZ z) - 1 / (1 - ε))

private noncomputable def i12HSBadUnitVolume : Measure ℝ := volume.restrict (Ioo 0 1)

private noncomputable def i12HSBadRayVolume : Measure ℝ := volume.restrict (Ioi 0)

private instance : IsFiniteMeasure i12HSBadUnitVolume := by
  unfold i12HSBadUnitVolume
  infer_instance

private instance : SigmaFinite i12HSBadRayVolume := by
  unfold i12HSBadRayVolume
  infer_instance

private def i12HSBadOuterPerm : ℝ × (ℝ × ℝ) ≃ᵐ ℝ × (ℝ × ℝ) :=
  MeasurableEquiv.prodAssoc.symm.trans
    ((MeasurableEquiv.prodCongr (MeasurableEquiv.prodComm : ℝ × ℝ ≃ᵐ ℝ × ℝ)
      (MeasurableEquiv.refl ℝ)).trans
      MeasurableEquiv.prodAssoc)

private theorem i12HSBadOuterPerm_preserving :
    MeasurePreserving i12HSBadOuterPerm (i12HSBadRayVolume.prod
      (i12HSBadUnitVolume.prod i12HSBadUnitVolume))
      (i12HSBadUnitVolume.prod (i12HSBadRayVolume.prod i12HSBadUnitVolume)) := by
  unfold i12HSBadOuterPerm
  exact (measurePreserving_prodAssoc _ _ _).comp
    ((Measure.measurePreserving_swap.prod (MeasurePreserving.id _)).comp
      (measurePreserving_prodAssoc _ _ _).symm)

private theorem i12HSBad_product_restrict :
    volume.restrict (Ioo (0 : ℝ) 1 ×ˢ (Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) 1)) =
      i12HSBadUnitVolume.prod (i12HSBadRayVolume.prod i12HSBadUnitVolume) := by
  unfold i12HSBadUnitVolume i12HSBadRayVolume
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod,
    Measure.prod_restrict, ← Measure.volume_eq_prod]

private theorem i12HSBad_fibre_restrict :
    volume.restrict (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) =
      i12HSBadUnitVolume.prod i12HSBadUnitVolume := by
  unfold i12HSBadUnitVolume
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]

private theorem i12HSBad_QregTriple_meas (ε : ℂ) : Measurable (i12HSBadQregTriple ε) := by
  unfold i12HSBadQregTriple i12HSBadPhiSub i12Phi0 i12HSF1PosDensity i12HSF1PosT i12HSWofZ
  fun_prop

private theorem i12HSBad_QregTriple_diff {y z v : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) (hz : 0 < z)
    (hv : v ∈ Ioo (0 : ℝ) 1) (e : ℂ) :
    DifferentiableAt ℂ (fun ε => i12HSBadQregTriple ε (y, z, v)) e := by
  let c := y * (1 - y)
  let t := i12HSF1PosT z v
  have hc : 0 < c := mul_pos hy.1 (sub_pos.mpr hy.2)
  have ht : 0 < 1 - t := by
    let w := i12HSWofZ (z * (1 - v))
    have hw : 0 ≤ w := i12HSWofZ_nonneg (mul_nonneg hz.le (sub_nonneg.mpr hv.2.le))
    apply sub_pos.mpr
    change w / (1 + w) < 1
    exact (div_lt_one (by positivity)).2 (by linarith)
  have ha := i12HSBad_analytic_cpow_exponent hc (f := fun ε => -ε - 1) (e := e) (by fun_prop)
  have hb := i12HSBad_analytic_cpow_exponent hz (f := fun ε => 2 * ε - 1) (e := e) (by fun_prop)
  have hχ := analyticAt_i12HSBadPhiSub (div_pos hz hc) e
  have hd := i12HSBad_analytic_cpow_exponent ht (f := fun ε => 3 - 2 * ε) (e := e) (by fun_prop)
  have hV := i12HSBad_analytic_cpow_exponent hv.1 (f := fun ε => -ε) (e := e) (by fun_prop)
  apply AnalyticAt.differentiableAt
  change AnalyticAt ℂ (fun ε => (c : ℂ) ^ (-ε - 1) * (z : ℂ) ^ (2 * ε - 1) *
    i12HSBadPhiSub ε (z / c) *
      ((v : ℂ) ^ (-ε) * ((1 - t : ℝ) : ℂ) ^ (3 - 2 * ε) / ((1 + t : ℝ) : ℂ) -
        (v : ℂ) ^ (-ε))) e
  fun_prop

private theorem i12HSBad_QregOuter_density {z : ℝ} (hz : 0 < z) {ε : ℂ}
    (hε : ‖ε‖ < 1 / 100) :
    (∫ v, i12HSF1PosDensity ε z v - (v : ℂ) ^ (-ε) ∂i12HSBadUnitVolume) =
      i12HSUParam ε (i12HSWofZ z) - 1 / (1 - ε) := by
  obtain ⟨hb, he⟩ := i12HS_cpow_unit (r := -ε) (by
    simp only [neg_re, neg_lt_neg_iff]
    linarith [re_le_norm ε])
  have hb' : Integrable (fun v : ℝ => (v : ℂ) ^ (-ε)) i12HSBadUnitVolume := hb
  have hpow : IntegrableOn (fun v : ℝ => v ^ (-(1 / 2) : ℝ)) (Ioo 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
  have hm : Measurable (fun v => i12HSF1PosDensity ε z v - (v : ℂ) ^ (-ε)) := by
    unfold i12HSF1PosDensity i12HSF1PosT i12HSWofZ
    fun_prop
  have hi : Integrable (fun v => i12HSF1PosDensity ε z v - (v : ℂ) ^ (-ε)) i12HSBadUnitVolume :=
    (hpow.const_mul (5 * min z 1)).mono' hm.aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioo fun v hv =>
        norm_i12HSBadQreg_density_sub_le hε hz.le hv)
  have hD := (hi.add hb').congr (Eventually.of_forall fun v => sub_add_cancel _ _)
  rw [integral_sub hD hb']
  unfold i12HSBadUnitVolume
  rw [← i12HSUParam_eq_positive_density ε hz.le, he, neg_add_eq_sub]

private theorem i12HSBad_QregOuter_integral {z : ℝ} (hz : 0 < z) {ε : ℂ} (hε : ‖ε‖ < 1 / 100)
    (hi : Integrable (fun p : ℝ × ℝ => i12HSBadQregTriple ε (p.1, z, p.2))
      (i12HSBadUnitVolume.prod i12HSBadUnitVolume)) :
    (∫ p : ℝ × ℝ, i12HSBadQregTriple ε (p.1, z, p.2)
        ∂(i12HSBadUnitVolume.prod i12HSBadUnitVolume)) = i12HSBadQregOuter ε z := by
  rw [integral_prod _ hi]
  simp only [i12HSBadQregTriple, integral_const_mul, i12HSBad_QregOuter_density hz hε]
  change (∫ y, (((y * (1 - y) : ℝ) : ℂ) ^ (-ε - 1)) * (z : ℂ) ^ (2 * ε - 1) *
      i12HSBadPhiSub ε (z / (y * (1 - y))) * _ ∂i12HSBadUnitVolume) = _
  unfold i12HSBadQregOuter i12HSBadKParam
  rw [← integral_const_mul, ← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  ring

/-- The order-(n) bulk derivative is the outer integral of the fixed-scale derivative. -/
theorem i12HSBadQreg_outer_jet (n : ℕ) :
    IntegrableOn (fun z => iteratedDeriv n (fun ε => i12HSBadQregOuter ε z) 0) (Ioi 0) ∧
      iteratedDeriv n i12HSBadQreg 0 =
        ∫ z in Ioi (0 : ℝ), iteratedDeriv n (fun ε => i12HSBadQregOuter ε z) 0 := by
  let μ := i12HSBadUnitVolume
  let ν := i12HSBadRayVolume
  let dm := fun p : ℝ × ℝ × ℝ => iteratedDeriv n (fun ε => i12HSBadQregTriple ε p) 0
  have hMain :
      Integrable dm (μ.prod (ν.prod μ)) := by
    change Integrable dm (i12HSBadUnitVolume.prod (i12HSBadRayVolume.prod i12HSBadUnitVolume))
    rw [← i12HSBad_product_restrict]
    refine (i12_iteratedDeriv_integral_center (z₁ := 0) n
      (R := 1 / 100) (by norm_num) integrableOn_i12HSBadQregMaj
      (fun e _ => (i12HSBad_QregTriple_meas e).aestronglyMeasurable) ?_ ?_).1
    · refine ae_restrict_of_forall_mem
        (measurableSet_Ioo.prod (measurableSet_Ioi.prod measurableSet_Ioo)) fun _ hp _ he => ?_
      exact norm_i12HSBadQregTriple_le (by simpa using he) hp
    · refine ae_restrict_of_forall_mem
        (measurableSet_Ioo.prod (measurableSet_Ioi.prod measurableSet_Ioo)) fun p hp e _ => ?_
      exact (i12HSBad_QregTriple_diff hp.1 hp.2.1 hp.2.2 e).differentiableWithinAt
  let f := dm ∘ i12HSBadOuterPerm
  have hF : Integrable f (ν.prod (μ.prod μ)) :=
    (i12HSBadOuterPerm_preserving.integrable_comp_emb i12HSBadOuterPerm.measurableEmbedding).2 hMain
  have hB : Integrable (i12HSBadQregMaj ∘ i12HSBadOuterPerm) (ν.prod (μ.prod μ)) := by
    refine (i12HSBadOuterPerm_preserving.integrable_comp_emb
      i12HSBadOuterPerm.measurableEmbedding).2 ?_
    rw [← i12HSBad_product_restrict]
    exact integrableOn_i12HSBadQregMaj
  have hEq : (fun z => ∫ p, f (z, p) ∂(μ.prod μ)) =ᵐ[ν]
      fun z => iteratedDeriv n (fun ε => i12HSBadQregOuter ε z) 0 := by
    filter_upwards [hB.prod_right_ae, ae_restrict_mem (μ := volume) measurableSet_Ioi] with z hb hz
    let F (e : ℂ) (p : ℝ × ℝ) := i12HSBadQregTriple e (p.1, z, p.2)
    have hm (e : ℂ) : Measurable (F e) := (i12HSBad_QregTriple_meas e).comp (by fun_prop)
    have hDom : ∀ᵐ p ∂(μ.prod μ), ∀ e : ℂ, ‖e‖ < 1 / 100 →
        ‖F e p‖ ≤ i12HSBadQregMaj (p.1, z, p.2) := by
      change ∀ᵐ p ∂(i12HSBadUnitVolume.prod i12HSBadUnitVolume), _
      rw [← i12HSBad_fibre_restrict]
      exact ae_restrict_of_forall_mem (measurableSet_Ioo.prod measurableSet_Ioo) fun p hp e he =>
        norm_i12HSBadQregTriple_le he ⟨hp.1, hz, hp.2⟩
    have hDiff : ∀ᵐ p ∂(μ.prod μ), DifferentiableOn ℂ (fun e => F e p) (ball 0 (1 / 100)) := by
      change ∀ᵐ p ∂(i12HSBadUnitVolume.prod i12HSBadUnitVolume), _
      rw [← i12HSBad_fibre_restrict]
      exact ae_restrict_of_forall_mem (measurableSet_Ioo.prod measurableSet_Ioo) fun p hp e _ =>
        (i12HSBad_QregTriple_diff hp.1 hz hp.2 e).differentiableWithinAt
    have hBound : Integrable (fun p : ℝ × ℝ => i12HSBadQregMaj (p.1, z, p.2)) (μ.prod μ) := hb
    have hj := (i12_iteratedDeriv_integral_center (z₁ := 0) n (R := 1 / 100)
      (by norm_num) hBound (fun e _ => (hm e).aestronglyMeasurable)
      (hDom.mono fun _ hp _ he => hp _ (by simpa using he)) hDiff).2
    have hloc : (fun e => ∫ p, F e p ∂(μ.prod μ)) =ᶠ[𝓝 0] fun e => i12HSBadQregOuter e z := by
      filter_upwards [ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 100)] with e hE
      have he : ‖e‖ < 1 / 100 := by simpa using hE
      apply i12HSBad_QregOuter_integral hz he
      exact hBound.mono' (hm e).aestronglyMeasurable (hDom.mono fun _ hp => hp e he)
    exact hj.symm.trans (hloc.iteratedDeriv_eq n)
  refine ⟨hF.integral_prod_left.congr hEq, ?_⟩
  rw [i12HSBadQreg_analytic_and_jet.2 n, i12HSBad_product_restrict]
  have hcv := i12HSBadOuterPerm_preserving.integral_comp
    i12HSBadOuterPerm.measurableEmbedding dm
  change (∫ p, dm p ∂(μ.prod (ν.prod μ))) = _
  rw [← hcv]
  change (∫ p, f p ∂(ν.prod (μ.prod μ))) = _
  rw [integral_prod f hF]
  exact integral_congr_ae hEq

end QED.ThreeLoopD
