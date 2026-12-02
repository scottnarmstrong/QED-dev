/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI3DotRadial
import Mathlib.MeasureTheory.Group.Measure

/-!
# Product measures for the dotted I₃

Reorder the three pair fractions, the outside ratio and the scaled
bubble sum into the order of the source integral. Reflection of the
bubble fraction gives the factor one half.
-/

@[expose] public section

open Complex MeasureTheory Set Filter QED.DimReg

namespace QED.ThreeLoopD

/-- The measure on the three independent fractions. -/
noncomputable def i3AnglesMeasure : Measure (Fin 3 → ℝ) :=
  Measure.pi (fun _ : Fin 3 => i3RatioMeasure)

instance i3AnglesMeasure_sigmaFinite : SigmaFinite i3AnglesMeasure := by
  unfold i3AnglesMeasure
  infer_instance

private theorem i3AngleVolumeRestrict :
    i3AnglesMeasure = volume.restrict (Set.univ.pi (fun _ => Ioo (0 : ℝ) 1)) :=
  (Measure.restrict_pi_pi (fun _ : Fin 3 => volume) _).symm

private theorem i3Angles_mp :
    MeasurePreserving vacuumTwoMassEquiv i3AnglesMeasure
      (i3RatioMeasure.prod (i3RatioMeasure.prod i3RatioMeasure)) := by
  let I := Ioo (0 : ℝ) 1
  have hm : MeasurableSet I := measurableSet_Ioo
  have he : vacuumTwoMassEquiv ⁻¹' (I ×ˢ (I ×ˢ I)) = Set.univ.pi (fun _ => I) := by
    ext x
    simp only [Set.mem_preimage, vacuumTwoMassEquiv_apply, Set.mem_prod, Set.mem_univ_pi]
    constructor
    · rintro ⟨h2,h0,h1⟩ i
      fin_cases i
      exacts [h0,h1,h2]
    · exact fun h => ⟨h 2,h 0,h 1⟩
  have H := measurePreserving_vacuumTwoMassEquiv.restrict_preimage (hm.prod (hm.prod hm))
  rw [he, ← i3AngleVolumeRestrict] at H
  change MeasurePreserving vacuumTwoMassEquiv i3AnglesMeasure
    (((volume : Measure ℝ).prod (volume.prod volume)).restrict (I ×ˢ (I ×ˢ I))) at H
  rw [← Measure.prod_restrict, ← Measure.prod_restrict] at H
  exact H

private noncomputable def i3MoveRatio : ((ℝ × ℝ) × (ℝ × ℝ)) ≃ᵐ ℝ × ℝ × ℝ × ℝ :=
  MeasurableEquiv.prodComm.trans <| MeasurableEquiv.prodAssoc.trans <|
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
      (MeasurableEquiv.prodComm.trans MeasurableEquiv.prodAssoc))

private theorem i3MoveRatio_mp :
    MeasurePreserving i3MoveRatio
      ((i3RatioMeasure.prod i3RatioMeasure).prod (i3RatioMeasure.prod i3RadiusMeasure))
      (i3RatioMeasure.prod (i3RatioMeasure.prod (i3RatioMeasure.prod i3RadiusMeasure))) := by
  have h₁ := Measure.measurePreserving_swap (μ := i3RatioMeasure.prod i3RatioMeasure)
    (ν := i3RatioMeasure.prod i3RadiusMeasure)
  have h₂ := measurePreserving_prodAssoc i3RatioMeasure i3RadiusMeasure
    (i3RatioMeasure.prod i3RatioMeasure)
  have h₃ := (measurePreserving_prodAssoc i3RatioMeasure i3RatioMeasure i3RadiusMeasure).comp
    (Measure.measurePreserving_swap (μ := i3RadiusMeasure)
      (ν := i3RatioMeasure.prod i3RatioMeasure))
  exact ((MeasurePreserving.id i3RatioMeasure).prod h₃).comp (h₂.comp h₁)

private noncomputable def i3FOuterEquiv : ((Fin 3 → ℝ) × (ℝ × ℝ)) ≃ᵐ
    ℝ × ℝ × ℝ × ℝ × ℝ :=
  (MeasurableEquiv.prodCongr vacuumTwoMassEquiv (MeasurableEquiv.refl _)).trans <|
    MeasurableEquiv.prodAssoc.trans <|
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) i3MoveRatio)

private theorem i3FOuterEquiv_apply (q : (Fin 3 → ℝ) × (ℝ × ℝ)) :
    i3FOuterEquiv q = (q.1 2,q.2.1,q.1 0,q.1 1,q.2.2) := rfl

private theorem i3FOuterEquiv_mp :
    MeasurePreserving i3FOuterEquiv
      (i3AnglesMeasure.prod (i3RatioMeasure.prod i3RadiusMeasure))
      (volume.restrict i3FDom) := by
  rw [volume_restrict_prod5]
  have h₁ := i3Angles_mp.prod (MeasurePreserving.id (i3RatioMeasure.prod i3RadiusMeasure))
  have h₂ := measurePreserving_prodAssoc i3RatioMeasure (i3RatioMeasure.prod i3RatioMeasure)
    (i3RatioMeasure.prod i3RadiusMeasure)
  have h₃ := (MeasurePreserving.id i3RatioMeasure).prod i3MoveRatio_mp
  exact h₃.comp (h₂.comp h₁)

private noncomputable def i3WeightedF (ε : ℂ) (z : ℝ × ℝ × ℝ × ℝ × ℝ) : ℂ :=
  (z.1 : ℂ) * i3FIntegrand ε z

private noncomputable def i3ReflectedWeightF (ε : ℂ) (z : ℝ × ℝ × ℝ × ℝ × ℝ) : ℂ :=
  ((1 - z.1 : ℝ) : ℂ) * i3FIntegrand ε z

private theorem i3WeightedF_integrable (ε : ℂ) (hε : ‖ε‖ < 1 / 20) :
    Integrable (i3WeightedF ε) (volume.restrict i3FDom) := by
  have hm : Measurable (i3WeightedF ε) := by
    unfold i3WeightedF
    exact (measurable_ofReal.comp measurable_fst).mul (measurable_i3FIntegrand ε)
  refine integrable_i3FMaj.mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ := volume) (s := i3FDom) (by measurability)] with z hz
  have hz0 : 0 < z.1 := hz.1.1
  have hz1 : z.1 ≤ 1 := hz.1.2.le
  rw [i3WeightedF, norm_mul, norm_real, Real.norm_of_nonneg hz0.le]
  exact (mul_le_of_le_one_left (norm_nonneg _) hz1).trans (norm_i3FIntegrand_le hε hz)

private noncomputable def i3FReflect : (ℝ × ℝ × ℝ × ℝ × ℝ) ≃ᵐ ℝ × ℝ × ℝ × ℝ × ℝ :=
  MeasurableEquiv.prodCongr (MeasurableEquiv.subLeft (1 : ℝ)) (MeasurableEquiv.refl _)

private theorem i3FReflect_mp : MeasurePreserving i3FReflect
    (volume.restrict i3FDom) (volume.restrict i3FDom) := by
  have he : (MeasurableEquiv.subLeft (1 : ℝ)) ⁻¹' Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) 1 := by
    ext x
    change (0 < 1 - x ∧ 1 - x < 1) ↔ (0 < x ∧ x < 1)
    constructor <;> intro H <;> constructor <;> linarith [H.1,H.2]
  have H := (volume.measurePreserving_sub_left (1 : ℝ)).restrict_preimage
    (measurableSet_Ioo (a := (0 : ℝ)) (b := 1))
  change MeasurePreserving (MeasurableEquiv.subLeft (1 : ℝ))
    (volume.restrict ((MeasurableEquiv.subLeft (1 : ℝ)) ⁻¹' Ioo (0 : ℝ) 1))
    (volume.restrict (Ioo (0 : ℝ) 1)) at H
  rw [he] at H
  change MeasurePreserving i3FReflect
    (((volume : Measure ℝ).prod volume).restrict i3FDom)
    (((volume : Measure ℝ).prod volume).restrict i3FDom)
  unfold i3FDom
  rw [← Measure.prod_restrict]
  exact H.prod (MeasurePreserving.id _)

private theorem i3FReflect_weight (ε : ℂ) :
    i3WeightedF ε ∘ i3FReflect = i3ReflectedWeightF ε := by
  funext z
  have H : (1 - z.1) * (1 - (1 - z.1)) = z.1 * (1 - z.1) := by ring
  change ((1 - z.1 : ℝ) : ℂ) * i3FIntegrand ε (1 - z.1, z.2) =
    ((1 - z.1 : ℝ) : ℂ) * i3FIntegrand ε z
  unfold i3FIntegrand i3FPoly
  dsimp only
  rw [H]

private theorem integral_i3WeightedF (ε : ℂ) (hε : ‖ε‖ < 1 / 20) :
    (∫ z, i3WeightedF ε z ∂volume.restrict i3FDom) = i3FInt ε / 2 := by
  have hf := i3WeightedF_integrable ε hε
  have hi := (i3FReflect_mp.integrable_comp_emb i3FReflect.measurableEmbedding).mpr hf
  have he := i3FReflect_mp.integral_comp' (i3WeightedF ε)
  change (∫ z, (i3WeightedF ε ∘ i3FReflect) z ∂volume.restrict i3FDom) = _ at he
  rw [i3FReflect_weight] at hi he
  have hh : (fun z => i3WeightedF ε z + i3ReflectedWeightF ε z) = i3FIntegrand ε := by
    funext z
    unfold i3WeightedF i3ReflectedWeightF
    push_cast
    ring
  have hs := integral_add hf hi
  rw [hh, he] at hs
  rw [i3FInt_eq]
  linear_combination -hs / 2

/-- The weighted integral in pair-fraction order is half the source integral. -/
theorem integral_i3F_fraction_order (ε : ℂ) (hε : ‖ε‖ < 1 / 20) :
    (∫ a : Fin 3 → ℝ, (∫ s in Ioo (0 : ℝ) 1, ∫ t in Ioi (0 : ℝ),
      (a 2 : ℂ) * i3FIntegrand ε (a 2,s,a 0,a 1,t)) ∂i3AnglesMeasure) = i3FInt ε / 2 := by
  have hf := i3WeightedF_integrable ε hε
  have he := i3FOuterEquiv_mp.integral_comp' (i3WeightedF ε)
  have hi := (i3FOuterEquiv_mp.integrable_comp_emb i3FOuterEquiv.measurableEmbedding).mpr hf
  rw [← integral_i3WeightedF ε hε, ← he]
  change _ = ∫ z, (i3WeightedF ε ∘ i3FOuterEquiv) z
    ∂(i3AnglesMeasure.prod (i3RatioMeasure.prod i3RadiusMeasure))
  rw [integral_prod _ hi]
  refine integral_congr_ae ?_
  filter_upwards [hi.prod_right_ae] with a ha
  rw [integral_prod _ ha]
  rfl

end QED.ThreeLoopD
