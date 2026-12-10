/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDModelFamilyMergedMoment
public import QED.ChainProof.SetDModelOrthantDescendList

/-!
# Finite linear combinations of canonical weighted moments

Fixed-parameter absolute integrability permits taking a finite
polynomial sum inside the Gaussian. Absolute integrability of its
weighted terms then permits summing their orthant integrals.
-/

public section

open MeasureTheory MvPolynomial Filter
open QED.DimReg (posOrthant measurableSet_posOrthant)

namespace QED.ChainProof.SetDModel

/-- At each positive parameter the Gaussian moment is linear on finite polynomial sums. -/
theorem sdModel_familyGaussianMoment_sum {ι : Type*} {z : Fin 9 → ℝ}
    (hz : z ∈ sdModelFamilyGaussianDomain) (s : Finset ι)
    (P : ι → MvPolynomial (Fin 3 × Fin 4) ℂ) :
    sdModelFamilyGaussianMoment (∑ i ∈ s, P i) z =
      ∑ i ∈ s, sdModelFamilyGaussianMoment (P i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sdModelFamilyGaussianMoment]
  | insert i s hi ih => simp only [Finset.sum_insert hi, sdModel_familyGaussianMoment_add hz, ih]

/-- At each positive face parameter the weighted moment is linear on sums. -/
theorem sdModel_familyWeightedMoment_sum {ι : Type*} {x : Fin 8 → ℝ} (hx : x ∈ posOrthant 8)
    (a : Fin 8 → ℕ) (s : Finset ι) (P : ι → MvPolynomial (Fin 3 × Fin 4) ℂ) :
    sdModelFamilyWeightedMoment a (∑ i ∈ s, P i) x =
      ∑ i ∈ s, sdModelFamilyWeightedMoment a (P i) x := by
  simp only [sdModelFamilyWeightedMoment,
    sdModel_familyGaussianMoment_sum (sdModel_snoc_mem_familyGaussianDomain hx), Finset.mul_sum]

/-- Scalar polynomial multiplication scales the weighted Gaussian moment. -/
theorem sdModel_familyWeightedMoment_C_mul (a : Fin 8 → ℕ) (c : ℂ)
    (P : MvPolynomial (Fin 3 × Fin 4) ℂ) (x : Fin 8 → ℝ) :
    sdModelFamilyWeightedMoment a (C c * P) x = c * sdModelFamilyWeightedMoment a P x := by
  simp only [sdModelFamilyWeightedMoment, sdModel_familyGaussianMoment_C_mul, mul_left_comm]

/-- Finite polynomial sums preserve weighted integrability and commute with
the orthant integral. -/
theorem sdModel_integral_familyWeightedMoment_sum {ι : Type*} (a : Fin 8 → ℕ)
    (s : Finset ι) (P : ι → MvPolynomial (Fin 3 × Fin 4) ℂ)
    (h : ∀ i ∈ s, IntegrableOn (sdModelFamilyWeightedMoment a (P i)) (posOrthant 8)) :
    IntegrableOn (sdModelFamilyWeightedMoment a (∑ i ∈ s, P i)) (posOrthant 8) ∧
      (∫ x in posOrthant 8, sdModelFamilyWeightedMoment a (∑ i ∈ s, P i) x) =
        ∑ i ∈ s, ∫ x in posOrthant 8, sdModelFamilyWeightedMoment a (P i) x := by
  have he : sdModelFamilyWeightedMoment a (∑ i ∈ s, P i) =ᵐ[volume.restrict (posOrthant 8)]
      (fun x => ∑ i ∈ s, sdModelFamilyWeightedMoment a (P i) x) := by
    filter_upwards [ae_restrict_mem (measurableSet_posOrthant 8)] with x hx
    exact sdModel_familyWeightedMoment_sum hx a s P
  exact ⟨(integrable_finsetSum s h).congr he.symm,
    (integral_congr_ae he).trans (integral_finsetSum s h)⟩

/-- A scalar coefficient commutes with the weighted orthant integral. -/
theorem sdModel_integral_familyWeightedMoment_C_mul (a : Fin 8 → ℕ) (c : ℂ)
    (P : MvPolynomial (Fin 3 × Fin 4) ℂ) :
    (∫ x in posOrthant 8, sdModelFamilyWeightedMoment a (C c * P) x) =
      c * ∫ x in posOrthant 8, sdModelFamilyWeightedMoment a P x := by
  simp only [sdModel_familyWeightedMoment_C_mul, integral_const_mul]

end QED.ChainProof.SetDModel
