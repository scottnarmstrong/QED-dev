/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Integration.LoopParamLimit
import QED.ChainProof.SetDWardParamSlice
import QED.ChainProof.SetDWardParamEuclidean
import Mathlib.MeasureTheory.Group.Prod

/-! # The mixed spatial exchange from the Euclidean absolute majorant -/

public section

open Complex Matrix MeasureTheory Set Filter
open QED.Integration.LoopParam QED.Integration.LoopWick
open QED.Integration.Feynman (simplexPoint simplexSet simplexPoint_mem_stdSimplex)

namespace QED.ChainProof.SetDWard

private noncomputable def sdLoopSplit (L : ℕ) :
    (Fin L → Fin 4 → ℝ) ≃ᵐ ((Fin L → ℝ) × (Fin L → Fin 3 → ℝ)) :=
  (MeasurableEquiv.piCongrRight (fun _ : Fin L =>
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) 0)).trans
      (MeasurableEquiv.arrowProdEquivProdArrow ℝ (Fin 3 → ℝ) (Fin L))

private theorem sd_loopMomenta_mp (L : ℕ) :
    MeasurePreserving
      (fun z : (Fin L → Fin 3 → ℝ) × (Fin L → ℝ) => loopMomenta z.2 z.1)
      (volume.prod volume) volume := by
  have h₁ := volume_preserving_pi (ι := Fin L) (fun _ =>
    volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) 0)
  have h₂ := volume_measurePreserving_arrowProdEquivProdArrow ℝ (Fin 3 → ℝ) (Fin L)
  have h : MeasurePreserving (sdLoopSplit L) volume (volume.prod volume) := h₂.comp h₁
  have hcomp := (h.symm (sdLoopSplit L)).comp Measure.measurePreserving_swap
  convert hcomp using 1
  funext z
  apply (sdLoopSplit L).injective
  rw [Function.comp_apply, MeasurableEquiv.apply_symm_apply]
  apply Prod.ext
  · funext i
    rfl
  · funext i j
    rfl

private theorem sd_paramSpace_shift_mp {L n : ℕ}
    (a : Fin (n + 1) → Fin L → ℝ) (p : Fin (n + 1) → Fin 4 → ℝ)
    (μ : Measure (Fin n → ℝ)) [SFinite μ] :
    MeasurePreserving
      (fun z : (Fin n → ℝ) × (Fin L → Fin 3 → ℝ) × (Fin L → ℝ) =>
        (z.1, loopMomenta z.2.2 (z.2.1 + spatialShift a p (simplexPoint z.1))))
      (μ.prod (volume.prod volume)) (μ.prod volume) := by
  have hs : Measurable fun x => spatialShift a p (simplexPoint x) := by
    refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => ?_
    have h := sd_measurable_loopParamShift a p
    exact measurable_pi_iff.mp (measurable_pi_iff.mp h i) j.succ
  refine (MeasurePreserving.id μ).skew_product
    (g := fun x (z : (Fin L → Fin 3 → ℝ) × (Fin L → ℝ)) =>
    loopMomenta z.2 (z.1 + spatialShift a p (simplexPoint x))) ?_ ?_
  · exact (sd_loopMomenta_mp L).measurable.comp
      ((measurable_fst.comp measurable_snd).add (hs.comp measurable_fst) |>.prodMk
        (measurable_snd.comp measurable_snd))
  · exact Eventually.of_forall fun x => ((sd_loopMomenta_mp L).comp
      ((measurePreserving_add_right volume (spatialShift a p (simplexPoint x))).prod
        (MeasurePreserving.id volume))).map_eq

private theorem sd_norm_euclKernel_le {L n : ℕ} (a : Fin (n + 1) → Fin L → ℝ)
    (p : Fin (n + 1) → Fin 4 → ℝ) (M : Fin (n + 1) → ℝ)
    (P : MvPolynomial (Fin L × Fin 4) ℂ) {c : ℝ} (hc : 0 < c) (ε : ℝ)
    {x : Fin n → ℝ} (hx : x ∈ simplexSet n) (hV : c ≤ symanzikV a p M (simplexPoint x))
    (ℓ : Fin L → Fin 4 → ℝ) :
    ‖euclNumeratorKernelLoopParam a p M P ε x ℓ‖ ≤
      euclNumeratorMajorantLoopParam a p P c x ℓ := by
  let Q := euclQuad (symanzikMatrix a (simplexPoint x)) ℓ
  let Z : ℂ := (Q : ℂ) + (symanzikV a p M (simplexPoint x) : ℂ) - (ε : ℂ) * I
  have hQ : 0 ≤ Q := by
    dsimp only [Q]
    rw [sd_euclQuad_eq_weighted_lineSquares]
    exact Finset.sum_nonneg fun i _ =>
      mul_nonneg ((simplexPoint_mem_stdSimplex hx).1 i)
        (Finset.sum_nonneg fun j _ => sq_nonneg _)
  have hZ : Q + c ≤ ‖Z‖ := by
    have hr : Z.re = Q + symanzikV a p M (simplexPoint x) := by simp [Z]
    calc
      Q + c ≤ Z.re := by rw [hr]; linarith
      _ ≤ ‖Z‖ := re_le_norm _
  simp only [euclNumeratorKernelLoopParam, euclNumeratorMajorantLoopParam,
    norm_mul, norm_inv, norm_pow]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hZ _)

/-- The positive Euclidean bound justifies the mixed spatial exchange of Feynman parameters
with the remaining loop coordinates. -/
theorem sd_integrable_energyNumeratorValue_of_euclMajorant {L n : ℕ}
    (a : Fin (n + 1) → Fin L → ℝ) (p : Fin (n + 1) → Fin 4 → ℝ)
    (M : Fin (n + 1) → ℝ) (P : MvPolynomial (Fin L × Fin 4) ℂ)
    {ε : ℝ} (hε : 0 < ε) (hdeg : P.totalDegree + L < 2 * (n + 1))
    (hspan : ∀ y : Fin L → ℝ, (∀ i, ∑ s, a i s * y s = 0) → y = 0)
    {c : ℝ} (hc : 0 < c)
    (hV : ∀ x ∈ simplexSet n, symanzikU a (simplexPoint x) ≠ 0 →
      c ≤ symanzikV a p M (simplexPoint x))
    (hDom : Integrable (fun z : (Fin n → ℝ) × (Fin L → Fin 4 → ℝ) =>
      euclNumeratorMajorantLoopParam a p P c z.1 z.2)
      ((volume.restrict (simplexSet n)).prod volume)) :
    Integrable (fun z : (Fin n → ℝ) × (Fin L → Fin 3 → ℝ) =>
      energyNumeratorValueLoopParam a p M P ε z.1 z.2)
      ((volume.restrict (simplexSet n)).prod volume) := by
  let μ := volume.restrict (simplexSet n)
  let E := Fin L → ℝ
  let S := Fin L → Fin 3 → ℝ
  let F (z : (Fin n → ℝ) × S × E) :=
    euclNumeratorKernelLoopParam a p M P ε z.1
      (loopMomenta z.2.2 (z.2.1 + spatialShift a p (simplexPoint z.1)))
  have hmp := sd_paramSpace_shift_mp a p μ
  have hMaj := hmp.integrable_comp_of_integrable hDom
  have hF : Integrable F (μ.prod (volume.prod volume)) := by
    refine hMaj.mono' ?_ ?_
    · exact ((sd_measurable_euclNumeratorKernel a p M P ε).comp hmp.measurable).aestronglyMeasurable
    · have hAE : ∀ᵐ z ∂(μ.prod (volume.prod volume : Measure (S × E))),
          z.1 ∈ simplexSet n ∧ (symanzikMatrix a (simplexPoint z.1)).PosDef :=
        Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually (ae_posDef_loopParam a hspan)
      filter_upwards [hAE] with z hz
      exact sd_norm_euclKernel_le a p M P hc ε hz.1 (hV _ hz.1 hz.2.det_pos.ne') _
  have hAssoc := measurePreserving_prodAssoc μ (volume : Measure S) (volume : Measure E)
  have hInt := (hAssoc.integrable_comp_of_integrable hF).integral_prod_left.const_mul (I ^ L)
  refine hInt.congr ?_
  have hAE : ∀ᵐ z ∂(μ.prod (volume : Measure S)), (symanzikMatrix a (simplexPoint z.1)).PosDef :=
    Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually
      ((ae_posDef_loopParam a hspan).mono fun _ hz => hz.2)
  filter_upwards [hAE] with z hz
  exact (sd_energyNumeratorValue_eq_wick_slice a p M P hε hdeg z.1 hz z.2).symm

end QED.ChainProof.SetDWard

end
