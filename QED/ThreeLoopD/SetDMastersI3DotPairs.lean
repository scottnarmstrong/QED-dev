/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI3IdentifyI3
public import QED.DimReg.ThreeLoopVal8PairConePi

/-!
# Pair coordinates for the dotted I₃

Split each outside photon–electron pair and the massive bubble pair
into its positive sum and a fraction in the unit interval. The fraction
is taken on the electron line of each outside pair and on the dotted
line of the bubble.
-/

@[expose] public section

open Complex MeasureTheory Set QED.DimReg QED.DimReg.ThreeLoop

namespace QED.ThreeLoopD

private def i3PairIndex : (Fin 3 ⊕ Fin 3) ≃ Fin 6 where
  toFun := Sum.elim ![2, 3, 5] ![0, 1, 4]
  invFun := ![.inr 0, .inr 1, .inl 0, .inl 1, .inr 2, .inl 2]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private noncomputable def i3Pairs : (Fin 6 → ℝ) ≃ᵐ (Fin 3 → ℝ × ℝ) :=
  (MeasurableEquiv.piCongrLeft (fun _ : Fin 6 => ℝ) i3PairIndex).symm.trans <|
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin 3 ⊕ Fin 3 => ℝ)).trans <|
      (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin 3)).symm

/-- Assemble the three pairs in the active coordinate order. -/
def i3Unpair (z : Fin 3 → ℝ × ℝ) : Fin 6 → ℝ :=
  ![(z 0).2, (z 1).2, (z 0).1, (z 1).1, (z 2).2, (z 2).1]

private theorem i3Pairs_symm_eq (z : Fin 3 → ℝ × ℝ) : i3Pairs.symm z = i3Unpair z := by
  funext i
  fin_cases i <;> rfl

private noncomputable def i3RadialMeasure : Measure ℝ := volume.restrict (Ioi 0)
private noncomputable def i3FractionMeasure : Measure ℝ := volume.restrict (Ioo 0 1)

private theorem i3VolumeRestrict_eq :
    volume.restrict (posOrthant 6) = Measure.pi (fun _ : Fin 6 => i3RadialMeasure) := by
  change (Measure.pi (fun _ : Fin 6 => volume)).restrict (posOrthant 6) = _
  rw [show posOrthant 6 = Set.univ.pi (fun _ => Ioi (0 : ℝ)) by
    ext x; simp [mem_posOrthant]]
  exact Measure.restrict_pi_pi _ _

private theorem i3PairOrthant_eq :
    pairOrthantMeasure = i3RadialMeasure.prod i3RadialMeasure :=
  (Measure.prod_restrict _ _).symm

private theorem i3Pairs_mp :
    MeasurePreserving i3Pairs (volume.restrict (posOrthant 6))
      (Measure.pi (fun _ : Fin 3 => pairOrthantMeasure)) := by
  let μ : Measure ℝ := i3RadialMeasure
  let inst : SigmaFinite μ := by unfold μ i3RadialMeasure; infer_instance
  rw [i3VolumeRestrict_eq]
  simp_rw [i3PairOrthant_eq]
  exact ((measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin 3) (fun _ => μ)
    (fun _ => μ)).symm.comp
    (measurePreserving_sumPiEquivProdPi (fun _ : Fin 3 ⊕ Fin 3 => μ))).comp
    (measurePreserving_piCongrLeft (fun _ : Fin 6 => μ) i3PairIndex).symm

/-- The pullback after all three cone substitutions, with their Jacobian. -/
noncomputable def i3PairPull (f : (Fin 6 → ℝ) → ℂ) (z : Fin 3 → ℝ × ℝ) : ℂ :=
  ((z 0).1 : ℂ) * ((z 1).1 : ℂ) * ((z 2).1 : ℂ) *
    f (i3Unpair fun j => ((z j).1 * (z j).2, (z j).1 * (1 - (z j).2)))

private theorem i3PairPull_eq (f : (Fin 6 → ℝ) → ℂ) :
    pairConeAt (2 : Fin 3) (pairConeAt 1 (pairConeAt 0 (f ∘ i3Pairs.symm))) = i3PairPull f := by
  funext z
  unfold i3PairPull pairConeAt pairCone
  simp only [Function.comp_apply, i3Pairs_symm_eq, Complex.real_smul, Function.update_of_ne
    (show (0 : Fin 3) ≠ 2 by decide), Function.update_of_ne (show (1 : Fin 3) ≠ 2 by decide),
    Function.update_of_ne (show (0 : Fin 3) ≠ 1 by decide)]
  have he : Function.update
      (Function.update (Function.update z 2 ((z 2).1 * (z 2).2, (z 2).1 * (1 - (z 2).2)))
        1 ((z 1).1 * (z 1).2, (z 1).1 * (1 - (z 1).2)))
      0 ((z 0).1 * (z 0).2, (z 0).1 * (1 - (z 0).2)) =
        fun j => ((z j).1 * (z j).2, (z j).1 * (1 - (z j).2)) := by
    funext j
    fin_cases j <;> simp
  rw [he]
  ring

/-- Cone coordinates in all three pairs of a six-parameter orthant integral. -/
theorem integral_i3PairPull {f : (Fin 6 → ℝ) → ℂ} (hm : Measurable f)
    (hf : IntegrableOn f (posOrthant 6)) :
    Integrable (i3PairPull f) (Measure.pi (fun _ : Fin 3 => pairConeMeasure)) ∧
    (∫ x in posOrthant 6, f x) =
      ∫ z, i3PairPull f z ∂Measure.pi (fun _ : Fin 3 => pairConeMeasure) := by
  let μ₀ : Fin 3 → Measure (ℝ × ℝ) := fun _ => pairOrthantMeasure
  let μ₁ := Function.update μ₀ 0 pairConeMeasure
  let μ₂ := Function.update μ₁ 1 pairConeMeasure
  let μ₃ := Function.update μ₂ 2 pairConeMeasure
  let f₀ := f ∘ i3Pairs.symm
  have hI₀ : Integrable f₀ (Measure.pi μ₀) :=
    (i3Pairs_mp.symm.integrable_comp_emb i3Pairs.symm.measurableEmbedding).mpr hf
  have hm₀ : Measurable f₀ := hm.comp i3Pairs.symm.measurable
  have hσ₁ (j : Fin 3) : SigmaFinite (μ₁ j) := by
    fin_cases j <;> first | exact pairConeMeasure_sigmaFinite | exact pairOrthantMeasure_sigmaFinite
  have hσ₂ (j : Fin 3) : SigmaFinite (μ₂ j) := by
    fin_cases j <;> first | exact pairConeMeasure_sigmaFinite | exact pairOrthantMeasure_sigmaFinite
  let inst₁ : ∀ j, SigmaFinite (μ₁ j) := hσ₁
  let inst₂ : ∀ j, SigmaFinite (μ₂ j) := hσ₂
  obtain ⟨hI₁, he₁⟩ := integral_pi_pairConeAt 0 μ₀ rfl hm₀ hI₀
  obtain ⟨hI₂, he₂⟩ := integral_pi_pairConeAt 1 μ₁ rfl (measurable_pairConeAt hm₀) hI₁
  obtain ⟨hI₃, he₃⟩ :=
    integral_pi_pairConeAt 2 μ₂ rfl (measurable_pairConeAt (measurable_pairConeAt hm₀)) hI₂
  have hu : μ₃ = (fun _ : Fin 3 => pairConeMeasure) := by
    funext j
    fin_cases j <;> rfl
  change Integrable _ (Measure.pi μ₃) at hI₃
  change _ = ∫ z, pairConeAt 2 (pairConeAt 1 (pairConeAt 0 f₀)) z ∂Measure.pi μ₃ at he₃
  rw [i3PairPull_eq, hu] at hI₃ he₃
  exact ⟨hI₃, (i3Pairs_mp.symm.integral_comp' f).symm.trans (he₁.trans (he₂.trans he₃))⟩

end QED.ThreeLoopD
