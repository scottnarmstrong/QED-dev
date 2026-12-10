/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI1PairRadial
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Adjacent pairs in the electron period

The four positive electron coordinates are grouped into the pairs
(y₀,y₁) and (y₃,y₄). A permutation of the existing L¹ chart and two
affine changes give the density in these coordinates.
-/

public section

open MeasureTheory Set Matrix

namespace QED.ThreeLoopE

/-- Domain in the order total scale, pair fraction, first internal fraction,
and second internal fraction. -/
@[expose] def i1AdjacentPairBox : Set (Fin 4 → ℝ) :=
  {z | 0 < z 0 ∧ z 1 ∈ Ioo (0 : ℝ) 1 ∧ z 2 ∈ Ioo (0 : ℝ) 1 ∧ z 3 ∈ Ioo (0 : ℝ) 1}

/-- Measurability of the adjacent-pair chart. -/
theorem measurableSet_i1AdjacentPairBox : MeasurableSet i1AdjacentPairBox :=
  (measurableSet_lt measurable_const (measurable_pi_apply 0)).inter
    (((measurable_pi_apply 1) measurableSet_Ioo).inter
      (((measurable_pi_apply 2) measurableSet_Ioo).inter
        ((measurable_pi_apply 3) measurableSet_Ioo)))

/-- The four electron coordinates in the adjacent-pair box. -/
@[expose] noncomputable def i1AdjacentPairMap (z : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![z 0*z 1*z 2, z 0*z 1*(1-z 2),
    z 0*(1-z 1)*(1-z 3), z 0*(1-z 1)*z 3]

/-- The positive Jacobian at an adjacent-pair coordinate. -/
@[expose] noncomputable def i1AdjacentPairJacobian (z : Fin 4 → ℝ) : ℝ :=
  z 0^3*z 1*(1-z 1)

private def i1AdjacentPermutation : Fin 4 ≃ Fin 4 := Equiv.swap 1 2

private def i1AdjacentSwap : (Fin 4 → ℝ) ≃ᵐ (Fin 4 → ℝ) :=
  MeasurableEquiv.piCongrLeft (fun _ => ℝ) i1AdjacentPermutation

private theorem i1AdjacentSwap_apply (x : Fin 4 → ℝ) (i : Fin 4) :
    i1AdjacentSwap x i = x (i1AdjacentPermutation.symm i) := by
  simpa only [i1AdjacentSwap, Equiv.apply_symm_apply] using!
    (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => ℝ) i1AdjacentPermutation x
      (i1AdjacentPermutation.symm i))

private theorem i1AdjacentSwap_preimage :
    i1AdjacentSwap ⁻¹' i1PositiveOrthant 4 = i1PositiveOrthant 4 := by
  ext x
  constructor
  · intro hx i
    simpa only [i1AdjacentSwap_apply, Equiv.symm_apply_apply] using hx (i1AdjacentPermutation i)
  · intro hx i
    rw [i1AdjacentSwap_apply]
    exact hx (i1AdjacentPermutation.symm i)

private noncomputable def i1AdjacentImbalance (z : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![z 0,z 1,2*z 2-1,1-2*z 3]

private theorem i1AdjacentImbalance_inj : Function.Injective i1AdjacentImbalance := by
  intro x y he
  funext i
  have H := congrFun he i
  fin_cases i <;> simp [i1AdjacentImbalance] at H ⊢ <;> linarith

private theorem i1AdjacentImbalance_image :
    i1AdjacentImbalance '' i1AdjacentPairBox = i1PairRadialBox := by
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨hs,hA,hp,hq⟩ := hz
    refine ⟨hs,hA,⟨?_,?_⟩,⟨?_,?_⟩⟩
    · change -1 < 2*z 2-1
      linarith [hp.1]
    · change 2*z 2-1 < 1
      linarith [hp.2]
    · change -1 < 1-2*z 3
      linarith [hq.2]
    · change 1-2*z 3 < 1
      linarith [hq.1]
  · intro hx
    obtain ⟨hs,hA,hu,hv⟩ := hx
    let z : Fin 4 → ℝ := ![x 0,x 1,(x 2+1)/2,(1-x 3)/2]
    have hz : z ∈ i1AdjacentPairBox := by
      refine ⟨hs,hA,⟨?_,?_⟩,⟨?_,?_⟩⟩
      · change 0 < (x 2+1)/2
        linarith [hu.1]
      · change (x 2+1)/2 < 1
        linarith [hu.2]
      · change 0 < (1-x 3)/2
        linarith [hv.2]
      · change (1-x 3)/2 < 1
        linarith [hv.1]
    refine ⟨z,hz,?_⟩
    funext j
    fin_cases j <;> simp [z,i1AdjacentImbalance] <;> ring

private noncomputable def i1AdjacentImbalanceDeriv : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) :=
  ContinuousLinearMap.pi fun i : Fin 4 => (![1,1,2,-2] : Fin 4 → ℝ) i •
    ContinuousLinearMap.proj (R := ℝ) i

private theorem hasFDerivAt_i1AdjacentImbalance (z : Fin 4 → ℝ) :
    HasFDerivAt i1AdjacentImbalance i1AdjacentImbalanceDeriv z := by
  let P (i : Fin 4) := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) i)
  have h (i : Fin 4) := (P i).hasFDerivAt (x := z)
  unfold i1AdjacentImbalanceDeriv
  apply hasFDerivAt_pi.mpr
  intro i
  fin_cases i
  · change HasFDerivAt (fun x : Fin 4 → ℝ => x 0) ((1 : ℝ) • P 0) z
    rw [one_smul]
    exact h 0
  · change HasFDerivAt (fun x : Fin 4 → ℝ => x 1) ((1 : ℝ) • P 1) z
    rw [one_smul]
    exact h 1
  · exact ((h 2).const_mul 2).sub_const 1
  · change HasFDerivAt (fun x : Fin 4 → ℝ => 1-2*x 3) ((-2 : ℝ) • P 3) z
    have he : (-2 : ℝ) • P 3 = -((2 : ℝ) • P 3) := neg_smul (2 : ℝ) (P 3)
    rw [he]
    exact ((h 3).const_mul 2).const_sub 1

private theorem det_i1AdjacentImbalanceDeriv : i1AdjacentImbalanceDeriv.det = -4 := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix']
  have H : LinearMap.toMatrix'
      (i1AdjacentImbalanceDeriv : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) =
      diagonal (![1,1,2,-2] : Fin 4 → ℝ) := by
    ext i j
    rw [LinearMap.toMatrix'_apply]
    fin_cases i <;> fin_cases j <;>
      norm_num [i1AdjacentImbalanceDeriv, ContinuousLinearMap.proj_apply, Matrix.diagonal]
  rw [H, Matrix.det_diagonal, Fin.prod_univ_four]
  norm_num

private theorem i1AdjacentPairMap_eq (z : Fin 4 → ℝ) :
    i1AdjacentSwap (i1PairRadialMap (i1AdjacentImbalance z)) = i1AdjacentPairMap z := by
  funext i
  rw [i1AdjacentSwap_apply]
  fin_cases i <;>
    norm_num [i1AdjacentPermutation, Equiv.swap_apply_def, i1PairRadialMap,
      i1AdjacentImbalance, i1AdjacentPairMap] <;> ring

/-- Exact change of variables to adjacent-pair parameters. -/
theorem i1AdjacentPair_change (f : (Fin 4 → ℝ) → ℝ)
    (hf : IntegrableOn f (i1PositiveOrthant 4)) :
    IntegrableOn (fun z => i1AdjacentPairJacobian z * f (i1AdjacentPairMap z)) i1AdjacentPairBox ∧
      (∫ x in i1PositiveOrthant 4, f x) =
        ∫ z in i1AdjacentPairBox, i1AdjacentPairJacobian z * f (i1AdjacentPairMap z) := by
  have hm : MeasurePreserving i1AdjacentSwap :=
    volume_measurePreserving_piCongrLeft (fun _ => ℝ) i1AdjacentPermutation
  have hi := (hm.integrableOn_comp_preimage i1AdjacentSwap.measurableEmbedding).mpr hf
  have he := hm.setIntegral_preimage_emb i1AdjacentSwap.measurableEmbedding f (i1PositiveOrthant 4)
  rw [i1AdjacentSwap_preimage] at hi he
  let F (z : Fin 4 → ℝ) := i1PairRadialJacobian z * f (i1AdjacentSwap (i1PairRadialMap z))
  obtain ⟨hF,hval⟩ := i1PairRadial_change (f ∘ i1AdjacentSwap) hi
  change IntegrableOn F i1PairRadialBox at hF
  change (∫ x in i1PositiveOrthant 4, (f ∘ i1AdjacentSwap) x) = ∫ z in i1PairRadialBox, F z at hval
  have hD (z : Fin 4 → ℝ) (_ : z ∈ i1AdjacentPairBox) :
      HasFDerivWithinAt i1AdjacentImbalance i1AdjacentImbalanceDeriv i1AdjacentPairBox z :=
    (hasFDerivAt_i1AdjacentImbalance z).hasFDerivWithinAt
  have H : (fun z => |i1AdjacentImbalanceDeriv.det| • F (i1AdjacentImbalance z)) =
      (fun z => i1AdjacentPairJacobian z * f (i1AdjacentPairMap z)) := by
    funext z
    rw [det_i1AdjacentImbalanceDeriv, smul_eq_mul]
    unfold F
    rw [i1AdjacentPairMap_eq]
    norm_num [i1PairRadialJacobian,i1AdjacentPairJacobian,i1AdjacentImbalance]
    ring
  rw [← i1AdjacentImbalance_image,
    integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
      measurableSet_i1AdjacentPairBox hD i1AdjacentImbalance_inj.injOn F,H] at hF
  refine ⟨hF,he.symm.trans (hval.trans ?_)⟩
  rw [← i1AdjacentImbalance_image,
    integral_image_eq_integral_abs_det_fderiv_smul volume
      measurableSet_i1AdjacentPairBox hD i1AdjacentImbalance_inj.injOn F,H]

/-- The physical four-dimensional electron period in adjacent-pair coordinates. -/
theorem i1PInt_zero_eq_adjacentPairPeriod :
    i1PInt 0 =
      -((∫ z in i1AdjacentPairBox, i1AdjacentPairJacobian z *
        i1LastPhotonGrouped (i1UnitElectronSection (i1AdjacentPairMap z)) : ℝ) : ℂ) := by
  rw [i1PInt_zero_eq_unitElectronPeriod,
    (i1AdjacentPair_change _ integrableOn_i1UnitElectronPeriod).2]

end QED.ThreeLoopE
