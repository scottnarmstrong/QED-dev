/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI3DotMeasure

/-!
# Identification of the dotted I₃ in the IBP certificate

The original LP integral converges at the physical dotted label.
The three cone substitutions and radial beta-prime integration give
the source integral of `QED/ThreeLoopD/SetDMastersI3F.lean`.
-/

public section

open Complex Filter MeasureTheory Set QED.Algebra.IBPCert
open QED.DimReg QED.DimReg.ThreeLoop

namespace QED.ThreeLoopD

private theorem i3DotReGt {ε : ℂ} (hε : |ε.re| < 1 / 40) :
    i3ActiveSector.ReGt (i3PhysNu true) i3PhysDim 0 ε := by
  intro T ps hp k
  rw [i3LeafS_phys]
  simp only [sub_re, mul_re, intCast_re, intCast_im, zero_mul, sub_zero]
  let f := i3LeafForm T ps k
  obtain ⟨_, _, h1, h2, h3⟩ := i3Form_bounds hp k
  have ha : |(f.2.2 : ℝ)| ≤ 4 := abs_le.mpr ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  have hb : (1 : ℝ) ≤ i3PhysBase true f := by exact_mod_cast h3
  have hc : |(f.2.2 : ℝ) * ε.re| < 1 / 10 := by
    rw [abs_mul]
    nlinarith [mul_le_mul_of_nonneg_right ha (abs_nonneg ε.re)]
  change 0 < (i3PhysBase true f : ℝ) - (f.2.2 : ℝ) * ε.re
  linarith [(abs_lt.mp hc).2]

theorem integrable_i3DotLPIntegrand {ε : ℂ} (hε : |ε.re| < 1 / 40) :
    IntegrableOn (i3DotLPIntegrand ε) (posOrthant 6) :=
  i3ActiveSector.lpConvergent_of_re differentiable_i3PhysDim (i3DotReGt hε)

private theorem i3DotPair_ae (ε : ℂ) :
    (fun z => i3PairPull (i3DotLPIntegrand ε) z) =ᵐ[
      Measure.pi (fun _ : Fin 3 => pairConeMeasure)]
      fun z => i3DotPairIntegrand ε (z 2).2 (z 0).2 (z 1).2 (z 0).1 (z 1).1 (z 2).1 := by
  have h (i : Fin 3) : ∀ᵐ z ∂Measure.pi (fun _ : Fin 3 => pairConeMeasure),
      z i ∈ Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) 1 :=
    (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin 3 => pairConeMeasure) (i := i)).eventually
      (ae_restrict_mem (μ := volume) (measurableSet_Ioi.prod measurableSet_Ioo))
  filter_upwards [eventually_all.mpr h] with z hz
  exact i3PairPull_dot ε z (fun i => (hz i).1) (fun i => (hz i).2)

/-- The absolute LP integral of the dotted I₃ as a beta factor times the source integral. -/
theorem i3DotLPIntegral_eq {ε : ℂ} (hε : ‖ε‖ < 1 / 40) :
    lpIntegral (fun x => i3ActivePoly.eval x) (i3PhysNu true ε) (i3PhysDim ε) =
      (i3FInt ε / 2) * (Gamma (1 + 3 * ε) * Gamma (1 - 4 * ε) / Gamma (2 - ε)) := by
  let inst : SigmaFinite i3RadiiMeasure := by unfold i3RadiiMeasure; infer_instance
  have hRe := (abs_re_le_norm ε).trans_lt hε
  obtain ⟨hi, he⟩ :=
    integral_i3PairPull (measurable_i3DotLPIntegrand ε) (integrable_i3DotLPIntegrand hRe)
  have he' := integral_congr_ae (i3DotPair_ae ε)
  have hI := hi.congr (i3DotPair_ae ε)
  rw [lpIntegral]
  change (∫ x in posOrthant 6, i3DotLPIntegrand ε x) = _
  rw [he, he']
  let e := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin 3)
  have hP : MeasurePreserving e (Measure.pi (fun _ : Fin 3 => pairConeMeasure))
      (i3RadiiMeasure.prod i3AnglesMeasure) := by
    simp_rw [i3PairConeMeasure_eq]
    exact measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin 3)
      (fun _ => i3RadiusMeasure) (fun _ => i3RatioMeasure)
  let g (z : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :=
    i3DotPairIntegrand ε (z.2 2) (z.2 0) (z.2 1) (z.1 0) (z.1 1) (z.1 2)
  have hg : Integrable g (i3RadiiMeasure.prod i3AnglesMeasure) :=
    (hP.integrable_comp_emb e.measurableEmbedding).mp hI
  change (∫ z, g (e z) ∂Measure.pi (fun _ : Fin 3 => pairConeMeasure)) = _
  rw [hP.integral_comp' g, integral_prod_symm _ hg,
    ← integral_i3F_fraction_order ε (hε.trans (by norm_num)), ← integral_mul_const]
  apply integral_congr_ae
  have hX : ∀ᵐ a ∂i3AnglesMeasure, a 2 ∈ Ioo (0 : ℝ) 1 :=
    (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin 3 => i3RatioMeasure) (i := 2)).eventually
      (ae_restrict_mem (μ := volume) measurableSet_Ioo)
  filter_upwards [hg.prod_left_ae, hX] with a ha hx
  exact integral_i3DotPairIntegrand ε hx hRe ha

/-- The normalized dotted certificate value is the analytic source function. -/
theorem setDI3F_eq_val8Normalized_of_nonreal {ε : ℂ} (hε : ‖ε‖ < 1 / 40) (him : ε.im ≠ 0) :
    setDI3F ε = setDVal8Normalized SetDCertI3.sdTarget_0.head!.1 ε := by
  have hr := (abs_lt.mp ((abs_re_le_norm ε).trans_lt hε))
  have hG1 : Gamma (2 - ε) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp [sub_re]; linarith [hr.2])
  have hG2 : Gamma (1 - 4 * ε) ≠ 0 :=
    Gamma_ne_zero_of_re_pos (by norm_num [sub_re, mul_re]; linarith [hr.2])
  unfold setDVal8Normalized setDI3F
  change _ = val8 (toVec 9 SetDCertI3.sdTarget_0.head!.1) (i3PhysDim ε) / Gamma (1 + ε) ^ 3
  rw [val8_i3Dot_eq_integral ((abs_re_le_norm ε).trans_lt hε) him, i3DotLPIntegral_eq hε,
    show i3PhysDim ε / 2 = 2 - ε by unfold i3PhysDim; ring,
    show 2 * i3PhysDim ε - 7 = 1 - 4 * ε by unfold i3PhysDim; ring]
  have hG3 : Gamma (1 + ε) ≠ 0 :=
    Gamma_ne_zero_of_re_pos (by simp; linarith [hr.1])
  ring_nf at hG1 hG2 hG3 ⊢
  field_simp [hG1,hG2,hG3]

end QED.ThreeLoopD
