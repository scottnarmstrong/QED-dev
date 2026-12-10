/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDModelPhysicalAssembly
public import QED.ChainProof.SetDModelMergedReal

/-!
# The massless-photon set (d) model value

The physical spin sum and the merged Schwinger density have the same
canonical parent after three closed-line insertions. Their relation at
dimension four retains the Wick phase and the trace normalization.
-/

public section

open Complex MeasureTheory MvPolynomial
open QED.DimReg (posOrthant measurableSet_posOrthant)
open QED.ChainProof.SetDPauli QED.ChainProof.SetDWordTrace
open QED.TwoLoop.Bridge QED.TwoLoop.PauliZero

namespace QED.ChainProof.SetDModel

private theorem dr_weight_pos (i : Fin 8) : 0 < sdModelDRWeight i := by
  fin_cases i <;> decide +kernel

/-- At unit mass the physical massless-photon Pauli value equals the
dimension-four merged orthant integral with its trace normalization. -/
theorem ainf_one_eq_merged :
    (-3072 : ℂ) * (Ainf (m := 1) 1 : ℂ) =
      ∫ x in QED.DimReg.posOrthant 8, sdMergedIntegrand 4 0 x := by
  let c := sdWordTraceCoeff / 48
  let P := sdModelDRParentPolynomial
  let steps : List (Fin 8) := [5, 6, 7]
  let Q := P * (steps.map fun i => sdModelFamilyDenPolynomial i.castSucc).prod
  have hc : c ≠ 0 := by
    exact div_ne_zero (div_ne_zero (neg_ne_zero.mpr I_ne_zero)
      (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (mul_ne_zero (by norm_num) Real.pi_ne_zero))))
      (by norm_num)
  have hs : ∀ i ∈ steps, i.castSucc = (5 : Fin 9) ∨ i.castSucc = 6 ∨ i.castSucc = 7 := by
    intro i hi
    fin_cases i <;> simp_all [steps]
  have hw : (fun i => sdModelDRWeight i + steps.count i) = sdModelSoftParent := by
    funext i
    fin_cases i <;> decide +kernel
  have hP : sdModelProjectPolynomial sdModelClearedTensor = C c * Q := by
    rw [sdModel_pauliPolynomial_eq]
    simp only [Q, steps, P, c, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one, mul_assoc]
    rfl
  obtain ⟨hi, he⟩ := sdModel_physicalPauli_eq_common
  rw [hP] at hi he
  have hQ : IntegrableOn (sdModelFamilyWeightedMoment sdModelSoftParent Q) (posOrthant 8) := by
    refine (hi.const_mul c⁻¹).congr (.of_forall fun x => ?_)
    change c⁻¹ * sdModelFamilyWeightedMoment sdModelSoftParent (C c * Q) x = _
    rw [sdModel_familyWeightedMoment_C_mul, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  have hQ' : IntegrableOn
      (sdModelFamilyWeightedMoment (fun i => sdModelDRWeight i + steps.count i) Q)
      (posOrthant 8) := hw.symm ▸ hQ
  obtain ⟨_, hdown⟩ := sdModel_orthant_closed_raise_list steps hs _ dr_weight_pos P hQ'
  change (∫ x in posOrthant 8, sdModelFamilyWeightedMoment sdModelDRWeight P x) =
    ∫ x in posOrthant 8,
      sdModelFamilyWeightedMoment (fun i => sdModelDRWeight i + steps.count i) Q x at hdown
  rw [hw] at hdown
  let T := ∫ x in posOrthant 8, sdMergedIntegrand 4 0 x
  have hT : T = ((Real.pi : ℂ) ^ 6)⁻¹ *
      ∫ x in posOrthant 8, sdModelFamilyWeightedMoment sdModelDRWeight P x := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (measurableSet_posOrthant 8)] with x hx
    exact sdModel_mergedIntegrand_eq_familyMoment hx
  have hp : (Real.pi : ℂ) ^ 6 ≠ 0 := pow_ne_zero _
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hpT : (Real.pi : ℂ) ^ 6 * T =
      ∫ x in posOrthant 8, sdModelFamilyWeightedMoment sdModelDRWeight P x := by
    rw [hT, ← mul_assoc, mul_inv_cancel₀ hp, one_mul]
  have hnorm : ((64 * Real.pi ^ 6 : ℝ) : ℂ) * I ^ 3 * c * (Real.pi : ℂ) ^ 6 =
      -1 / 3072 := by
    simpa only [c, sdWordTraceCoeff, ofReal_pow] using sdModel_wick_normalization
  have hscaled : ((64 * Real.pi ^ 6 : ℝ) : ℂ) *
      covariantPauliValue 1 1 (sdPhysicalSoftTensor 1 1 1 0) = (-1 / 3072 : ℂ) * T := by
    rw [he, sdModel_integral_familyWeightedMoment_C_mul, ← hdown, ← hpT,
      ← mul_assoc, ← mul_assoc, ← mul_assoc, hnorm]
  have hreal : Ainf (m := 1) 1 = (-1 / 3072 : ℝ) * T.re := by
    have hre := congrArg Complex.re hscaled
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hre
    simpa [Ainf, Complex.mul_re] using hre
  have him : T.im = 0 := sdModel_mergedIntegral_im_zero
  change (-3072 : ℂ) * (Ainf (m := 1) 1 : ℂ) = T
  apply Complex.ext
  · simp [Complex.mul_re, hreal]
    ring
  · simp [Complex.mul_im, him]

end QED.ChainProof.SetDModel
