/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI12RHighSBadFaceJoin
import QED.ThreeLoopD.SetDMastersI12RHighSBadDom
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Set (d), master I₁₂: the fixed-scale tail over two variables

For \(s>1\) and fixed \(u\), the tail of the chart has \(x\) between \(1/s\)
and \(1\). Its \(x\) integral is a single subtracted power. The integrability
of the tail from the preceding module supplies the absolute Fubini step.
-/

public section

open Set Filter MeasureTheory Complex

namespace QED.ThreeLoopD

private theorem i12HSFaceTail_x_integral {ε : ℂ} (hε : ε ≠ 0) {s : ℝ} (hs : 1 < s) :
    (∫ x in Ioo s⁻¹ (1 : ℝ), (x : ℂ) ^ (ε - 1)) = (1 - (s : ℂ) ^ (-ε)) / ε := by
  have hs₀ := zero_lt_one.trans hs
  have hle := (inv_lt_one_of_one_lt₀ hs).le
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hle,
    integral_cpow (Or.inr ⟨by
      intro h
      apply hε
      linear_combination h, by
      rw [uIcc_of_le hle]
      intro h
      exact (inv_pos.mpr hs₀).not_ge h.1⟩),
    sub_add_cancel, ofReal_one, one_cpow, DimReg.ofReal_inv_cpow hs₀]

private def i12HSFaceTailPerm : (ℝ × ℝ) × ℝ ≃ᵐ ℝ × ℝ × ℝ :=
  MeasurableEquiv.prodComm

private theorem i12HSFaceTailPerm_preserving :
    MeasurePreserving i12HSFaceTailPerm volume volume :=
  Measure.measurePreserving_swap

/-- The two-dimensional kernel for the fixed-scale face. -/
@[expose] noncomputable def i12HSFaceTailKernel (ε : ℂ) (q : ℝ × ℝ) : ℂ :=
  (q.1 : ℂ) ^ (2 * ε - 1) * i12HSG1 ε 0 q.1 q.2 *
    ((1 - (q.1 : ℂ) ^ (-ε)) / ε)

/-- Two-dimensional integral and absolute convergence for the remaining fixed-scale face. -/
theorem i12HSFaceTail_integrable_integral {ε : ℂ} (hε : ‖ε‖ < 1 / 100) (h0 : 0 < ε.re) :
    IntegrableOn (i12HSFaceTailKernel ε) (Ioi 1 ×ˢ Ioo 0 1) ∧
    (∫ p in i12HSFullRegion \ i12HSReg, i12HSFaceTailMain ε p) =
      ∫ q in Ioi (1 : ℝ) ×ˢ Ioo (0 : ℝ) 1, i12HSFaceTailKernel ε q := by
  let S := Ioi (1 : ℝ) ×ˢ Ioo (0 : ℝ) 1
  let X := Ioo (0 : ℝ) 1
  let J : Set ((ℝ × ℝ) × ℝ) := {p | p.1.1⁻¹ ≤ p.2}
  let E := i12HSFaceTailPerm
  let F : (ℝ × ℝ) × ℝ → ℂ := i12HSFaceTailMain ε ∘ E
  let G := J.indicator F
  have he : E ⁻¹' (i12HSFaceRegion \ i12HSDom) = (S ×ˢ X) ∩ J := by
    ext ⟨⟨s,u⟩,x⟩
    change ((x,s,u) ∈ i12HSFaceRegion ∧ (x,s,u) ∉ i12HSDom) ↔ _
    rw [i12HSDom_eq]
    change ((x ∈ Ioo (0 : ℝ) 1 ∧ s ∈ Ioi (1 : ℝ) ∧ u ∈ Ioo (0 : ℝ) 1) ∧
        ¬ (x ∈ Ioo (0 : ℝ) 1 ∧ s ∈ Ioo 1 x⁻¹ ∧ u ∈ Ioo (0 : ℝ) 1)) ↔
      ((s ∈ Ioi (1 : ℝ) ∧ u ∈ Ioo (0 : ℝ) 1) ∧ x ∈ Ioo (0 : ℝ) 1) ∧ s⁻¹ ≤ x
    constructor
    · rintro ⟨⟨hx, hs, hu⟩, hn⟩
      have hs' : 1 < s := hs
      have hn' : ¬ s < x⁻¹ := fun ht => hn ⟨hx, ⟨hs', ht⟩, hu⟩
      refine ⟨⟨⟨hs, hu⟩, hx⟩, le_of_not_gt ?_⟩
      rwa [lt_inv_comm₀ hx.1 (zero_lt_one.trans hs')]
    · rintro ⟨⟨⟨hs, hu⟩, hx⟩, hle⟩
      refine ⟨⟨hx, hs, hu⟩, ?_⟩
      rintro ⟨_, hss, _⟩
      exact hle.not_gt ((lt_inv_comm₀ hx.1 (zero_lt_one.trans hss.1)).2 hss.2)
  have hJ : MeasurableSet J := measurableSet_le (by fun_prop) measurable_snd
  have hR := Measure.restrict_congr_set i12HSFaceTail_region
  have hi := (i12HSFaceJoin hε h0).1
  have hi' : IntegrableOn (i12HSFaceTailMain ε) (i12HSFaceRegion \ i12HSDom) := by
    unfold IntegrableOn at *
    rwa [← hR]
  have hI := (i12HSFaceTailPerm_preserving.integrableOn_comp_preimage
    E.measurableEmbedding).2 hi'
  change IntegrableOn F (E ⁻¹' (i12HSFaceRegion \ i12HSDom)) at hI
  rw [he] at hI
  have hiG : Integrable G ((volume.restrict S).prod (volume.restrict X)) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod, integrable_indicator_iff hJ,
      IntegrableOn, Measure.restrict_restrict hJ, inter_comm]
    exact hI
  have hT : (∫ p in i12HSFullRegion \ i12HSReg, i12HSFaceTailMain ε p) =
      ∫ p, G p ∂((volume.restrict S).prod (volume.restrict X)) := by
    rw [hR, ← i12HSFaceTailPerm_preserving.setIntegral_preimage_emb E.measurableEmbedding]
    change (∫ p in E ⁻¹' (i12HSFaceRegion \ i12HSDom), F p) = _
    rw [he, Measure.prod_restrict, ← Measure.volume_eq_prod, integral_indicator hJ,
      Measure.restrict_restrict hJ, inter_comm]
  have hK : EqOn (fun q => ∫ x in X, G (q, x)) (i12HSFaceTailKernel ε) S := by
    intro q hq
    unfold i12HSFaceTailKernel
    have hs : 1 < q.1 := hq.1
    have hs₀ := zero_lt_one.trans hs
    have hε₀ : ε ≠ 0 := fun h => by rw [h, zero_re] at h0; exact h0.false
    have hG : (fun x => G (q, x)) = (Ici q.1⁻¹).indicator (fun x => F (q, x)) := by
      funext x
      simp only [G, J, indicator_apply, mem_ofPred_eq, mem_Ici]
    change (∫ x in X, G (q, x)) = _
    rw [hG, setIntegral_indicator measurableSet_Ici]
    have hS : X ∩ Ici q.1⁻¹ = Ico q.1⁻¹ 1 := by
      ext x
      change ((0 < x ∧ x < 1) ∧ q.1⁻¹ ≤ x) ↔ (q.1⁻¹ ≤ x ∧ x < 1)
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨(inv_pos.mpr hs₀).trans_le h.1, h.2⟩, h.1⟩⟩
    rw [hS, integral_Ico_eq_integral_Ioo]
    change (∫ x in Ioo q.1⁻¹ (1 : ℝ), (x : ℂ) ^ (ε - 1) *
        (q.1 : ℂ) ^ (2 * ε - 1) * i12HSG1 ε 0 q.1 q.2) = _
    simp_rw [mul_assoc]
    rw [integral_mul_const, i12HSFaceTail_x_integral hε₀ hs]
    ring
  have hiK : IntegrableOn (fun q => ∫ x in X, G (q, x)) S := hiG.integral_prod_left
  have hm : MeasurableSet S := measurableSet_Ioi.prod measurableSet_Ioo
  refine ⟨hiK.congr_fun hK hm, ?_⟩
  rw [hT, integral_prod G hiG]
  exact setIntegral_congr_fun hm hK

/-- Two-dimensional integral for the remaining fixed-scale face. -/
theorem i12HSFaceTail_integral {ε : ℂ} (hε : ‖ε‖ < 1 / 100) (h0 : 0 < ε.re) :
    (∫ p in i12HSFullRegion \ i12HSReg, i12HSFaceTailMain ε p) =
      ∫ q in Ioi (1 : ℝ) ×ˢ Ioo (0 : ℝ) 1,
        (q.1 : ℂ) ^ (2 * ε - 1) * i12HSG1 ε 0 q.1 q.2 *
          ((1 - (q.1 : ℂ) ^ (-ε)) / ε) :=
  (i12HSFaceTail_integrable_integral hε h0).2

end QED.ThreeLoopD
