/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.ThreeLoopVal8PairCone

/-!
# Changing one pair of coordinates in a finite product

A product of Schwinger pairs admits a change to cone coordinates one pair
at a time. The other coordinates keep their original measures.
-/

@[expose] public section

open MeasureTheory Set

namespace QED.DimReg

/-- Lebesgue measure on the positive quadrant. -/
noncomputable def pairOrthantMeasure : Measure (ℝ × ℝ) :=
  volume.restrict (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))

/-- The parameter set after splitting a pair into sum and fraction. -/
noncomputable def pairConeMeasure : Measure (ℝ × ℝ) :=
  volume.restrict (Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) 1)

instance pairOrthantMeasure_sigmaFinite : SigmaFinite pairOrthantMeasure := by
  unfold pairOrthantMeasure
  infer_instance

instance pairConeMeasure_sigmaFinite : SigmaFinite pairConeMeasure := by
  unfold pairConeMeasure
  infer_instance

variable {N : ℕ}

/-- The cone substitution at one coordinate of a finite product of pairs. -/
noncomputable def pairConeAt (i : Fin N) (f : (Fin N → ℝ × ℝ) → ℂ) (z : Fin N → ℝ × ℝ) :
    ℂ :=
  pairCone (fun p => f (Function.update z i p)) (z i)

theorem measurable_pairConeAt {i : Fin N} {f : (Fin N → ℝ × ℝ) → ℂ} (hf : Measurable f) :
    Measurable (pairConeAt i f) := by
  unfold pairConeAt pairCone
  have hp (j : Fin N) :
      Measurable (fun z : Fin N → ℝ × ℝ => (Function.update z i
        ((z i).1 * (z i).2, (z i).1 * (1 - (z i).2))) j) := by
    by_cases h : j = i
    · subst j
      simp only [Function.update_self]
      fun_prop
    · simp only [Function.update_of_ne h]
      exact measurable_pi_apply j
  exact ((measurable_pi_apply i).fst).smul (hf.comp (measurable_pi_iff.mpr hp))

/-- The integral and integrability transfer when one pair is changed. -/
theorem integral_pi_pairConeAt (i : Fin (N + 1)) (μ : Fin (N + 1) → Measure (ℝ × ℝ))
    [∀ j, SigmaFinite (μ j)] (hμ : μ i = pairOrthantMeasure)
    {f : (Fin (N + 1) → ℝ × ℝ) → ℂ} (hm : Measurable f)
    (hf : Integrable f (Measure.pi μ)) :
    Integrable (pairConeAt i f) (Measure.pi (Function.update μ i pairConeMeasure)) ∧
    (∫ z, f z ∂Measure.pi μ) =
      ∫ z, pairConeAt i f z ∂Measure.pi (Function.update μ i pairConeMeasure) := by
  let R := Measure.pi fun j => μ (i.succAbove j)
  let e : (Fin (N + 1) → ℝ × ℝ) ≃ᵐ (Fin N → ℝ × ℝ) × (ℝ × ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ × ℝ) i).trans MeasurableEquiv.prodComm
  have he : MeasurePreserving e (Measure.pi μ) (R.prod pairOrthantMeasure) := by
    rw [← hμ]
    exact Measure.measurePreserving_swap.comp (measurePreserving_piFinSuccAbove μ i)
  let ν := Function.update μ i pairConeMeasure
  have hν (j : Fin (N + 1)) : SigmaFinite (ν j) := by
    by_cases h : j = i
    · subst j; simpa [ν] using pairConeMeasure_sigmaFinite
    · simpa [ν, Function.update_of_ne h] using (inferInstance : SigmaFinite (μ j))
  let inst : ∀ j, SigmaFinite (ν j) := hν
  have hν₁ : ν i = pairConeMeasure := Function.update_self _ _ _
  have hν₂ : (fun j => ν (i.succAbove j)) = fun j => μ (i.succAbove j) :=
    funext fun j => Function.update_of_ne (Fin.succAbove_ne _ _) _ _
  have he' : MeasurePreserving e (Measure.pi ν) (R.prod pairConeMeasure) := by
    rw [← hν₁, show R = Measure.pi (fun j => ν (i.succAbove j)) by rw [hν₂]]
    exact Measure.measurePreserving_swap.comp (measurePreserving_piFinSuccAbove ν i)
  let g : (Fin N → ℝ × ℝ) × (ℝ × ℝ) → ℂ := f ∘ e.symm
  have hfg := (he.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hf
  have eq (z : (Fin N → ℝ × ℝ) × (ℝ × ℝ)) :
      pairCone (fun p => g (z.1, p)) z.2 = pairConeAt i f (e.symm z) := by
    have H (p : ℝ × ℝ) : e.symm (z.1, p) = i.insertNth p z.1 := rfl
    unfold pairConeAt pairCone
    simp only [H, Fin.insertNth_apply_same, Fin.update_insertNth]
    rfl
  have hme : AEStronglyMeasurable
      (fun z : (Fin N → ℝ × ℝ) × (ℝ × ℝ) => pairCone (fun p => g (z.1, p)) z.2)
      (R.prod pairConeMeasure) := by
    simp_rw [eq]
    exact ((measurable_pairConeAt hm).comp e.symm.measurable).aestronglyMeasurable
  obtain ⟨hg, hge⟩ := integral_prod_pairCone (μ := R) (f := g) hfg hme
  simp_rw [eq] at hg hge
  exact ⟨(he'.symm.integrable_comp_emb e.symm.measurableEmbedding).mp hg,
    (he.symm.integral_comp' f).symm.trans (hge.trans (he'.symm.integral_comp' _))⟩

end QED.DimReg
