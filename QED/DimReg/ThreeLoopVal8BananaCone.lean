/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.Basic
public import QED.DimReg.ThreeLoopVal8PairConePi

/-!
# Consecutive pairs of four positive parameters

The first two and last two parameters are split independently into
their sums and fractions. The product integrals are then arranged
with the two fractions outside the two sums.
-/

@[expose] public section

open Complex MeasureTheory Set

namespace QED.DimReg

/-- Lebesgue measure on the positive half-line. -/
noncomputable def bananaRadius : Measure ℝ := volume.restrict (Ioi 0)

/-- Lebesgue measure on the open unit interval. -/
noncomputable def bananaAngle : Measure ℝ := volume.restrict (Ioo 0 1)

/-- The two independent positive sums. -/
noncomputable def bananaRadii : Measure (ℝ × ℝ) := bananaRadius.prod bananaRadius

/-- The two independent unit-interval fractions. -/
noncomputable def bananaAngles : Measure (ℝ × ℝ) := bananaAngle.prod bananaAngle

instance bananaRadius_sigmaFinite : SigmaFinite bananaRadius := by
  unfold bananaRadius
  infer_instance

instance bananaAngle_sigmaFinite : SigmaFinite bananaAngle := by
  unfold bananaAngle
  infer_instance

instance bananaRadii_sigmaFinite : SigmaFinite bananaRadii := by
  unfold bananaRadii
  infer_instance

instance bananaAngles_sigmaFinite : SigmaFinite bananaAngles := by
  unfold bananaAngles
  infer_instance

private noncomputable def bananaFourPairs : (Fin 4 → ℝ) ≃ᵐ (ℝ × ℝ) × (ℝ × ℝ) :=
  (MeasurableEquiv.piCongrLeft (fun _ : Fin 4 => ℝ)
    (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4)).symm.trans <|
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin 2 ⊕ Fin 2 => ℝ)).trans <|
      MeasurableEquiv.prodCongr (MeasurableEquiv.piFinTwo (fun _ => ℝ))
        (MeasurableEquiv.piFinTwo (fun _ => ℝ))

private theorem bananaFourPairs_symm (z : (ℝ × ℝ) × (ℝ × ℝ)) :
    bananaFourPairs.symm z = ![z.1.1,z.1.2,z.2.1,z.2.2] := by
  funext i
  fin_cases i <;> rfl

private theorem bananaFourPairs_mp :
    MeasurePreserving bananaFourPairs (volume.restrict (posOrthant 4))
      (pairOrthantMeasure.prod pairOrthantMeasure) := by
  have he : posOrthant 4 = Set.univ.pi (fun _ => Ioi (0 : ℝ)) := by
    ext x
    simp [mem_posOrthant]
  rw [he]
  change MeasurePreserving _ ((Measure.pi (fun _ : Fin 4 => volume)).restrict _) _
  rw [Measure.restrict_pi_pi]
  have hpair : pairOrthantMeasure = bananaRadius.prod bananaRadius :=
    (Measure.prod_restrict _ _).symm
  rw [hpair]
  unfold bananaFourPairs
  exact ((measurePreserving_piFinTwo (fun _ => bananaRadius)).prod
    (measurePreserving_piFinTwo (fun _ => bananaRadius))).comp <|
    (measurePreserving_sumPiEquivProdPi (fun _ : Fin 2 ⊕ Fin 2 => bananaRadius)).comp
      (measurePreserving_piCongrLeft (fun _ : Fin 4 => bananaRadius)
        (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4)).symm

/-- The Jacobian-weighted density in fractions followed by sums. -/
noncomputable def bananaConePull (f : (Fin 4 → ℝ) → ℂ)
    (z : (ℝ × ℝ) × (ℝ × ℝ)) : ℂ :=
  (z.2.1 * z.2.2 : ℝ) • f ![z.2.1 * z.1.1, z.2.1 * (1 - z.1.1),
    z.2.2 * z.1.2, z.2.2 * (1 - z.1.2)]

private noncomputable def bananaConeShuffle : ((ℝ × ℝ) × (ℝ × ℝ)) ≃ᵐ (ℝ × ℝ) × (ℝ × ℝ) :=
  MeasurableEquiv.prodAssoc.trans <|
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
      ((MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) MeasurableEquiv.prodComm).trans
        (MeasurableEquiv.prodAssoc.symm.trans MeasurableEquiv.prodComm))).trans <|
    MeasurableEquiv.prodAssoc.symm.trans MeasurableEquiv.prodComm

private theorem bananaConeShuffle_apply (z : (ℝ × ℝ) × (ℝ × ℝ)) :
    bananaConeShuffle z = ((z.1.2,z.2.2),(z.1.1,z.2.1)) := rfl

private theorem bananaConeShuffle_mp :
    MeasurePreserving bananaConeShuffle (pairConeMeasure.prod pairConeMeasure)
      (bananaAngles.prod bananaRadii) := by
  have h : pairConeMeasure = bananaRadius.prod bananaAngle :=
    (Measure.prod_restrict _ _).symm
  rw [h]
  unfold bananaConeShuffle bananaAngles bananaRadii
  have h₁ := measurePreserving_prodAssoc bananaRadius bananaAngle
    (bananaRadius.prod bananaAngle)
  have h₂ := (MeasurePreserving.id bananaAngle).prod
    (Measure.measurePreserving_swap (μ := bananaRadius) (ν := bananaAngle))
  have h₃ := (measurePreserving_prodAssoc bananaAngle bananaAngle bananaRadius).symm
  have h₄ := Measure.measurePreserving_swap (μ := bananaAngles) (ν := bananaRadius)
  have h₅ := (measurePreserving_prodAssoc bananaRadius bananaRadius bananaAngles).symm
  have h₆ := Measure.measurePreserving_swap (μ := bananaRadii) (ν := bananaAngles)
  exact h₆.comp (h₅.comp (((MeasurePreserving.id bananaRadius).prod
    (h₄.comp (h₃.comp h₂))).comp h₁))

/-- The paired positive-cone substitutions preserve absolute integrability and the value. -/
theorem integral_bananaConePull {f : (Fin 4 → ℝ) → ℂ} (hm : Measurable f)
    (hf : IntegrableOn f (posOrthant 4)) :
    Integrable (bananaConePull f) (bananaAngles.prod bananaRadii) ∧
    (∫ x in posOrthant 4, f x) = ∫ z, bananaConePull f z ∂(bananaAngles.prod bananaRadii) := by
  let f₀ := f ∘ bananaFourPairs.symm
  let f₁ (z : (ℝ × ℝ) × (ℝ × ℝ)) := pairCone (fun p => f₀ (z.1,p)) z.2
  have hm₀ : Measurable f₀ := hm.comp bananaFourPairs.symm.measurable
  have hf₀ : Integrable f₀ (pairOrthantMeasure.prod pairOrthantMeasure) :=
    (bananaFourPairs_mp.symm.integrable_comp_emb bananaFourPairs.symm.measurableEmbedding).mpr hf
  have hm₁ : Measurable f₁ := by
    unfold f₁ pairCone
    exact (measurable_fst.comp measurable_snd).smul (hm₀.comp (by fun_prop))
  obtain ⟨hi₁,he₁⟩ := integral_prod_pairCone hf₀ hm₁.aestronglyMeasurable
  let f₂ := f₁ ∘ (MeasurableEquiv.prodComm : ((ℝ × ℝ) × (ℝ × ℝ)) ≃ᵐ _)
  have hswap := Measure.measurePreserving_swap (μ := pairConeMeasure) (ν := pairOrthantMeasure)
  have hf₂ : Integrable f₂ (pairConeMeasure.prod pairOrthantMeasure) :=
    (hswap.integrable_comp_emb MeasurableEquiv.prodComm.measurableEmbedding).mpr hi₁
  have hm₂ : Measurable f₂ := hm₁.comp MeasurableEquiv.prodComm.measurable
  let f₃ (z : (ℝ × ℝ) × (ℝ × ℝ)) := pairCone (fun p => f₂ (z.1,p)) z.2
  have hm₃ : Measurable f₃ := by
    unfold f₃ pairCone
    exact (measurable_fst.comp measurable_snd).smul (hm₂.comp (by fun_prop))
  obtain ⟨hi₃,he₃⟩ := integral_prod_pairCone hf₂ hm₃.aestronglyMeasurable
  have he (z : (ℝ × ℝ) × (ℝ × ℝ)) :
      f₃ z = bananaConePull f (bananaConeShuffle (z.2,z.1)) := by
    unfold f₃ f₂ f₁ f₀ bananaConePull pairCone
    simp only [Function.comp_apply, bananaFourPairs_symm,
      bananaConeShuffle_apply, smul_smul]
    rfl
  change Integrable f₃ _ at hi₃
  change _ = ∫ z, f₃ z ∂(pairConeMeasure.prod pairConeMeasure) at he₃
  have heq : f₃ = bananaConePull f ∘ bananaConeShuffle ∘ Prod.swap := funext he
  rw [heq] at hi₃ he₃
  have hS := bananaConeShuffle_mp.comp
    (Measure.measurePreserving_swap (μ := pairConeMeasure) (ν := pairConeMeasure))
  have hemb : MeasurableEmbedding (bananaConeShuffle ∘ Prod.swap) :=
    bananaConeShuffle.measurableEmbedding.comp MeasurableEquiv.prodComm.measurableEmbedding
  have hi := (hS.integrable_comp_emb hemb).mp hi₃
  have hs := hS.integral_comp hemb (bananaConePull f)
  refine ⟨hi, (bananaFourPairs_mp.symm.integral_comp' f).symm.trans ?_⟩
  exact he₁.trans ((hswap.integral_comp' f₁).symm.trans (he₃.trans hs))

end QED.DimReg
