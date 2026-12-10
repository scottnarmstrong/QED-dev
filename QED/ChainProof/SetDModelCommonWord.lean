/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDModelSoftMomentIntegrable
public import QED.ChainProof.SetDModelLiftedOrthant
public import QED.ChainProof.SetDModelSoftWordPolynomial
public import QED.ChainProof.SetDModelOrthantDescendList

/-!
# Absolute integrability at the common canonical parent

The two soft orientations are reindexed to the same eight-coordinate
parent. The weight is invariant under the outer closed-line swap.
-/

public section

open Complex MeasureTheory MvPolynomial Set Filter
open QED.ChainProof.SetDWard QED.ChainProof.SetDNest
open QED.Integration.LoopParam QED.Integration.LoopWick
open QED.DimReg (posOrthant mem_posOrthant measurableSet_posOrthant)

namespace QED.ChainProof.SetDModel

/-- The soft-to-family reindexing on eight real parameters. -/
@[expose] def sdModelParamPerm (o : Bool) : (Fin 8 → ℝ) ≃ᵐ (Fin 8 → ℝ) :=
  MeasurableEquiv.piCongrLeft (fun _ => ℝ) (sdModelSoftToFamily o)

private theorem paramPerm_apply (o : Bool) (z : Fin 8 → ℝ) (i : Fin 8) :
    sdModelParamPerm o z i = z ((sdModelSoftToFamily o).symm i) := by
  conv_lhs => rw [← (sdModelSoftToFamily o).apply_symm_apply i]
  exact MeasurableEquiv.piCongrLeft_apply_apply _ _ _

/-- Reindexing the eight parameters preserves the positive orthant. -/
theorem sdModel_paramPerm_preimage (o : Bool) :
    sdModelParamPerm o ⁻¹' posOrthant 8 = posOrthant 8 := by
  ext z
  simp only [mem_preimage, mem_posOrthant, paramPerm_apply]
  exact ((sdModelSoftToFamily o).symm.surjective.forall (p := fun i => 0 < z i)).symm

/-- The scalar parametric measure is invariant under the line permutation. -/
theorem sdModel_paramPerm_measurePreserving (o : Bool) :
    MeasurePreserving (sdModelParamPerm o) volume volume :=
  volume_measurePreserving_piCongrLeft _ _

/-- The factorial-normalized weight reindexes with its exponents. -/
theorem sdModel_weight_paramPerm (o : Bool) (a : Fin 8 → ℕ) (z : Fin 8 → ℝ) :
    sdModelWeight a (sdModelParamPerm o z) = sdModelWeight (a ∘ sdModelSoftToFamily o) z := by
  unfold sdModelWeight
  exact Fintype.prod_equiv (sdModelSoftToFamily o).symm _ _ fun i => by
    simp only [paramPerm_apply, Function.comp_apply, Equiv.apply_symm_apply]

private theorem commonParent_perm (o : Bool) :
    sdModelSoftParent ∘ sdModelSoftToFamily o = sdModelSoftParent := by
  funext i
  cases o <;> fin_cases i <;> decide +kernel

/-- The lifted soft moment equals the canonical weighted moment at the common parent. -/
theorem sdModel_familyWeightedMoment_eq_lifted (w : SdSoftWord)
    (hm : w.m = 1) (hM : w.M = 1) (hρ : w.ρ ≠ 0) {z : Fin 8 → ℝ} (hz : z ∈ posOrthant 8)
    (K : ℂ) :
    sdModelFamilyWeightedMoment sdModelSoftParent
      (sdModelClearedWord w.o w.g w.j w.bump w.ρ w.rs K) (sdModelParamPerm w.o z) =
      K * sdModelLiftedMoment w z := by
  let P := sdModelClearedWord w.o w.g w.j w.bump w.ρ w.rs K
  unfold sdModelFamilyWeightedMoment
  rw [sdModel_weight_paramPerm, commonParent_perm]
  have hface : Fin.snoc (sdModelParamPerm w.o z) 0 = sdModelFamilyFaceParam w.o z := by
    unfold sdModelFamilyFaceParam
    congr 1
    funext i
    exact paramPerm_apply w.o z i
  rw [hface]
  rw [sdModel_familyGaussianMoment_eq_softCentered w.o hz P,
    ← sdModel_integral_softCenteredGaussian_even w.o hz P]
  simp only [P, sdModel_eval_clearedWord_centered w hm hM hρ z,
    sdModelLiftedMoment, sdModelLiftedEvenNumerator, sdModelSoftCenteredDen, hm, hM,
    ← mul_add, mul_div_assoc, mul_assoc, integral_const_mul]
  ring

/-- The physical word at the common canonical parent is absolutely integrable. -/
theorem sdModel_commonWord_integrable (w : SdSoftWord)
    (hm : w.m = 1) (hM : w.M = 1) (hρ : w.ρ ≠ 0)
    (hslot : (sdSlots w.g w.j).2 = true)
    (hFlip : ((∑ i : Fin 4, if w.flip i then 1 else 0) : ℕ) % 2 = 0)
    (K : ℂ) :
    IntegrableOn (sdModelFamilyWeightedMoment sdModelSoftParent
      (sdModelClearedWord w.o w.g w.j w.bump w.ρ w.rs K)) (posOrthant 8) := by
  let P := sdModelClearedWord w.o w.g w.j w.bump w.ρ w.rs K
  let F := sdModelFamilyWeightedMoment sdModelSoftParent P
  have h := (sdModel_paramPerm_measurePreserving w.o).integrableOn_comp_preimage
    (f := F) (s := posOrthant 8) (sdModelParamPerm w.o).measurableEmbedding
  rw [sdModel_paramPerm_preimage] at h
  apply h.mp
  refine ((sdModel_integrableOn_liftedMoment w hm hM hslot hFlip).const_mul K).congr ?_
  filter_upwards [ae_restrict_mem (measurableSet_posOrthant 8)] with z hz
  exact (sdModel_familyWeightedMoment_eq_lifted w hm hM hρ hz K).symm

end QED.ChainProof.SetDModel
