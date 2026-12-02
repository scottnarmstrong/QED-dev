/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.TwoLoopBridgeLPChange
import QED.DimReg.OneLoopQuadratic

/-!
# Cone coordinates for a pair of positive parameters

This is the two-parameter specialization of the simplex change of
variables from `QED/DimReg/TwoLoopBridgeLPChange.lean`. The real
coordinates are the sum of the pair and its first barycentric fraction.
-/

@[expose] public section

open MeasureTheory Set QED.Integration.ChengWu
open QED.Integration.Feynman (simplexPoint)
open QED.Integration.TwoLoop (simplexPoint_castSucc simplexPoint_last)

namespace QED.DimReg

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The transformed integrand in the sum and fraction variables. -/
noncomputable def pairCone (f : ℝ × ℝ → E) (p : ℝ × ℝ) : E :=
  p.1 • f (p.1 * p.2, p.1 * (1 - p.2))

private noncomputable def pairConeCoord : (ℝ × (Fin 1 → ℝ)) ≃ᵐ ℝ × ℝ :=
  MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) (MeasurableEquiv.funUnique (Fin 1) ℝ)

private theorem pairConeCoord_mp : MeasurePreserving pairConeCoord volume volume :=
  (MeasurePreserving.id volume).prod (volume_preserving_funUnique (Fin 1) ℝ)

private theorem pairConeCoord_dom :
    pairConeCoord ⁻¹' (Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) 1) =
      Ioi (0 : ℝ) ×ˢ openSimplex 1 := by
  ext p
  change (0 < p.1 ∧ p.2 0 ∈ Ioo (0 : ℝ) 1) ↔
    (0 < p.1 ∧ p.2 ∈ openSimplex 1)
  simp [mem_openSimplex, Fin.forall_fin_one]

private theorem pairCone_eq_coneIntegrand (f : ℝ × ℝ → E) :
    LPChange.coneIntegrand (f ∘ MeasurableEquiv.finTwoArrow) =
      pairCone f ∘ pairConeCoord := by
  funext p
  have h0 := simplexPoint_castSucc (x := p.2) (0 : Fin 1)
  have h1 := simplexPoint_last (x := p.2)
  change simplexPoint p.2 0 = p.2 0 at h0
  change simplexPoint p.2 1 = 1 - ∑ i, p.2 i at h1
  change (p.1 ^ 1) • f (p.1 * simplexPoint p.2 0, p.1 * simplexPoint p.2 1) =
    p.1 • f (p.1 * p.2 0, p.1 * (1 - p.2 0))
  simp [h0, h1]

/-- Absolute integrability is preserved by the pair change of variables. -/
theorem integrableOn_pairCone_iff (f : ℝ × ℝ → E) :
    IntegrableOn (pairCone f) (Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) 1) ↔
      IntegrableOn f (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := by
  have hp := (volume_preserving_finTwoArrow ℝ).integrableOn_comp_preimage
    (f := f) (s := Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))
    MeasurableEquiv.finTwoArrow.measurableEmbedding
  rw [preimage_finTwoArrow_Ioi_prod, LPChange.integrableOn_posOrthant_iff,
    pairCone_eq_coneIntegrand, ← pairConeCoord_dom] at hp
  exact (pairConeCoord_mp.integrableOn_comp_preimage
    pairConeCoord.measurableEmbedding).symm.trans hp

/-- The integral is preserved by the pair change of variables. -/
theorem integral_eq_pairCone (f : ℝ × ℝ → E) :
    (∫ p in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), f p) =
      ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) 1, pairCone f p := by
  rw [← (volume_preserving_finTwoArrow ℝ).setIntegral_preimage_emb
    MeasurableEquiv.finTwoArrow.measurableEmbedding,
    preimage_finTwoArrow_Ioi_prod, LPChange.integral_posOrthant_eq_prod, ← pairConeCoord_dom]
  change (∫ p in pairConeCoord ⁻¹' (Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) 1),
    LPChange.coneIntegrand (f ∘ MeasurableEquiv.finTwoArrow) p ∂(volume.prod volume)) = _
  rw [pairCone_eq_coneIntegrand]
  exact pairConeCoord_mp.setIntegral_preimage_emb pairConeCoord.measurableEmbedding _ _

section Product

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ]

/-- Cone coordinates in one pair of a product integral. -/
theorem integral_prod_pairCone {f : α × (ℝ × ℝ) → E}
    (hf : Integrable f (μ.prod (volume.restrict (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)))))
    (hg : AEStronglyMeasurable (fun z : α × (ℝ × ℝ) => pairCone (fun p => f (z.1, p)) z.2)
      (μ.prod (volume.restrict (Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) 1)))) :
    Integrable (fun z : α × (ℝ × ℝ) => pairCone (fun p => f (z.1, p)) z.2)
      (μ.prod (volume.restrict (Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) 1))) ∧
    (∫ z, f z ∂(μ.prod (volume.restrict (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))))) =
      ∫ z : α × (ℝ × ℝ), pairCone (fun p => f (z.1, p)) z.2
        ∂(μ.prod (volume.restrict (Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) 1))) := by
  let g (z : α × (ℝ × ℝ)) := pairCone (fun p => f (z.1, p)) z.2
  have hn (a : α) :
      (∫ p in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), ‖f (a, p)‖) =
        ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) 1, ‖g (a, p)‖ := by
    rw [integral_eq_pairCone (fun p => ‖f (a,p)‖)]
    refine setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun p hp => ?_
    have hpos : 0 < p.1 := hp.1
    simp [pairCone, g, norm_smul, Real.norm_of_nonneg hpos.le]
  have hi := (integrable_prod_iff hf.aestronglyMeasurable).mp hf
  have hi' : Integrable g (μ.prod (volume.restrict (Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) 1))) := by
    refine (integrable_prod_iff hg).2 ⟨?_, ?_⟩
    · filter_upwards [hi.1] with a ha
      exact (integrableOn_pairCone_iff (fun p => f (a, p))).mpr ha
    · change Integrable (fun a => ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) 1, ‖g (a, p)‖) μ
      rw [← funext hn]
      exact hi.2
  refine ⟨hi', ?_⟩
  rw [integral_prod _ hf, integral_prod _ hi']
  exact integral_congr_ae (Filter.Eventually.of_forall fun a =>
    integral_eq_pairCone (fun p => f (a,p)))

end Product

end QED.DimReg
