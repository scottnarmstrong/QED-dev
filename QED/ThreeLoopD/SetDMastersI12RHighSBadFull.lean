/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI12RHighSBadCancel
public import QED.ThreeLoopD.SetDMastersI12RHighSBadR1Elem
import QED.ThreeLoopD.SetDMastersI12RHighSBadRho

/-!
# Set (d), master `I₁₂`: exact integral of the unweighted main term

The `s` fibre of the full chart uses the Mellin formula in
`QED/ThreeLoopD/SetDMastersI12RHighSBadMellin.lean`. Its norm integral
has the same beta factors, allowing absolute Fubini on the full region.
-/

public section

open Set Filter MeasureTheory Complex

namespace QED.ThreeLoopD

/-- Full chart region with unbounded (s). -/
abbrev i12HSFullRegion : Set (ℝ × ℝ × ℝ) :=
  Ioo (0 : ℝ) 1 ×ˢ (Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) 1)

/-- The unweighted main term on the full chart. -/
@[expose] noncomputable def i12HSMain (ε : ℂ) (p : ℝ × ℝ × ℝ) : ℂ :=
  i12SecWt ε p.1 p.2.1 * i12HSG1 ε p.1 p.2.1 p.2.2

private theorem i12HS_main_fibre {ε : ℂ} (h0 : 0 < ε.re) (h1 : ε.re < 1 / 3)
    {x u : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hu : u ∈ Ioo (0 : ℝ) 1) :
    let c := x * i12H x
    let C := (c : ℂ) ^ (ε - 1) * (u : ℂ) ^ (-ε)
    IntegrableOn (fun s => i12HSMain ε (x, s, u)) (Ioi 0) ∧
    (∫ s in Ioi (0 : ℝ), i12HSMain ε (x, s, u)) = C * i12HSMphi ε ∧
    (∫ s in Ioi (0 : ℝ), ‖i12HSMain ε (x, s, u)‖) =
      ‖C‖ * (∫ r in Ioi (0 : ℝ), ‖(r : ℂ) ^ (2 * ε - 1) * i12Phi0 ε r 1‖) := by
  dsimp only
  let c := x * i12H x
  have hc : 0 < c := mul_pos hx.1 (i12HS_h_pos (hx.2.trans (by norm_num)))
  obtain ⟨hi, hv, hn⟩ := i12HS_full_negative_fibre h0 h1 hc hu
  let F : ℝ → ℂ := fun t => i12HSR1FullNegative ε c t u
  have he : ∀ s ∈ Ioi (0 : ℝ), i12HSMain ε (x, s, u) = (x : ℂ) * F (s * x) := by
    intro s hs
    rw [mul_comm s x]
    exact i12HS_main_chart ε hx hs hu
  have hsI : IntegrableOn (fun s => F (s * x)) (Ioi 0) :=
    (integrableOn_Ioi_comp_mul_right_iff F 0 hx.1).2 (by simpa only [zero_mul] using hi)
  refine ⟨IntegrableOn.congr_fun (hsI.const_mul _) (fun s hs => (he s hs).symm)
    measurableSet_Ioi, ?_, ?_⟩
  · rw [setIntegral_congr_fun measurableSet_Ioi he, integral_const_mul,
      integral_comp_mul_right_Ioi F 0 hx.1, zero_mul, Complex.real_smul, ofReal_inv, ← mul_assoc,
      mul_inv_cancel₀ (ofReal_ne_zero.mpr hx.1.ne'), one_mul]
    exact hv
  · have hh : ∀ s ∈ Ioi (0 : ℝ), ‖i12HSMain ε (x, s, u)‖ = x * ‖F (s * x)‖ := by
      intro s hs
      rw [he s hs, norm_mul, norm_real, Real.norm_of_nonneg hx.1.le]
    rw [setIntegral_congr_fun measurableSet_Ioi hh, integral_const_mul,
      integral_comp_mul_right_Ioi (fun t => ‖F t‖) 0 hx.1, zero_mul, smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ hx.1.ne', one_mul]
    exact hn

private def i12HS_swap12 : ℝ × ℝ × ℝ ≃ᵐ ℝ × ℝ × ℝ :=
  (MeasurableEquiv.prodAssoc.symm.trans
    (MeasurableEquiv.prodCongr MeasurableEquiv.prodComm (MeasurableEquiv.refl ℝ))).trans
      MeasurableEquiv.prodAssoc

private theorem i12HS_swap12_preserving : MeasurePreserving i12HS_swap12 volume volume := by
  have hs := (Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
    (ν := (volume : Measure ℝ))).prod (MeasurePreserving.id (volume : Measure ℝ))
  have ha : MeasurePreserving
      (MeasurableEquiv.prodAssoc : (ℝ × ℝ) × ℝ ≃ᵐ ℝ × ℝ × ℝ) volume volume :=
    volume_preserving_prodAssoc
  exact ha.comp (hs.comp ha.symm)

private theorem measurable_i12HSMain (ε : ℂ) : Measurable (i12HSMain ε) := by
  unfold i12HSMain i12SecWt i12HSG1 i12H i12Phi0
  fun_prop

/-- The full main chart integral equals a beta factor times the Mellin value. -/
theorem i12HS_main_full_integral {ε : ℂ} (h0 : 0 < ε.re) (h1 : ε.re < 1 / 3) :
    IntegrableOn (i12HSMain ε) i12HSFullRegion ∧
    (∫ p in i12HSFullRegion, i12HSMain ε p) =
      i12HSBeta ε ε * i12HSMphi ε / (1 - ε) := by
  let U := Ioo (0 : ℝ) 1
  let S := Ioi (0 : ℝ)
  let μ : Measure ℝ := volume.restrict U
  let ν : Measure (ℝ × ℝ) := μ.prod μ
  let F : ℝ × ℝ × ℝ → ℂ := i12HSMain ε ∘ i12HS_swap12
  let C : ℝ × ℝ → ℂ := fun p => ((p.1 * i12H p.1 : ℝ) : ℂ) ^ (ε - 1) * (p.2 : ℂ) ^ (-ε)
  have he : i12HS_swap12 ⁻¹' i12HSFullRegion = S ×ˢ (U ×ˢ U) := by
    ext p
    change (p.2.1 ∈ U ∧ p.1 ∈ S ∧ p.2.2 ∈ U) ↔ (p.1 ∈ S ∧ p.2.1 ∈ U ∧ p.2.2 ∈ U)
    tauto
  have hm : (volume.restrict S).prod ν = volume.restrict (S ×ˢ (U ×ˢ U)) := by
    dsimp [ν, μ]
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod, Measure.prod_restrict]
    rfl
  have hae : ∀ᵐ p ∂ν, p ∈ U ×ˢ U := by
    have H : ν = volume.restrict (U ×ˢ U) := by dsimp [ν, μ]; rw [Measure.prod_restrict]; rfl
    rw [H]
    exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)
  obtain ⟨hci, hcv⟩ := i12HS_beta_c h0
  obtain ⟨hxi, hxv⟩ := i12HS_symmetrize_c_fibre (f := fun c => (c : ℂ) ^ (ε - 1)) hci
  have hunit := i12HS_cpow_unit (r := -ε) (by rw [neg_re]; linarith)
  have hC : Integrable C ν := hxi.mul_prod hunit.1
  have hF : Integrable F ((volume.restrict S).prod ν) := by
    refine (integrable_prod_iff' ((measurable_i12HSMain ε).comp
      i12HS_swap12.measurable).aestronglyMeasurable).2 ⟨?_, ?_⟩
    · filter_upwards [hae] with p hp
      exact (i12HS_main_fibre h0 h1 hp.1 hp.2).1
    · refine (hC.norm.mul_const
        (∫ r in Ioi (0 : ℝ), ‖(r : ℂ) ^ (2 * ε - 1) * i12Phi0 ε r 1‖)).congr ?_
      filter_upwards [hae] with p hp
      exact (i12HS_main_fibre h0 h1 hp.1 hp.2).2.2.symm
  have hMain : IntegrableOn (i12HSMain ε) i12HSFullRegion := by
    apply (i12HS_swap12_preserving.integrableOn_comp_preimage
      i12HS_swap12.measurableEmbedding).1
    rw [he, IntegrableOn, ← hm]
    exact hF
  refine ⟨hMain, ?_⟩
  rw [← i12HS_swap12_preserving.setIntegral_preimage_emb i12HS_swap12.measurableEmbedding,
    he, ← hm]
  change (∫ p, F p ∂((volume.restrict S).prod ν)) = _
  rw [integral_prod_symm F hF]
  have hEq : (fun p : ℝ × ℝ => ∫ s in S, F (s, p)) =ᵐ[ν]
      fun p => C p * i12HSMphi ε := by
    filter_upwards [hae] with p hp
    exact (i12HS_main_fibre h0 h1 hp.1 hp.2).2.1
  rw [integral_congr_ae hEq, integral_mul_const]
  change ((∫ p, ((p.1 * i12H p.1 : ℝ) : ℂ) ^ (ε - 1) * (p.2 : ℂ) ^ (-ε) ∂(μ.prod μ)) *
    i12HSMphi ε) = _
  rw [integral_prod_mul (fun x : ℝ => ((x * i12H x : ℝ) : ℂ) ^ (ε - 1))
    (fun u : ℝ => (u : ℂ) ^ (-ε)), ← hxv, hcv, hunit.2, neg_add_eq_sub]
  ring

end QED.ThreeLoopD
