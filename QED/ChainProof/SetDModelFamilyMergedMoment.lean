/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDModelFamilySchwingerDiff
public import QED.ChainProof.SetDModelPauliPolynomial
public import QED.ChainProof.SetDModelLift

/-!
# The merged dimension-four density as a family moment

The ordered Schwinger derivatives become polynomial insertions on the ninth
face. The normalized measure and integer parent weight are kept explicit.
-/

public section

open Complex Matrix MeasureTheory MvPolynomial
open QED.Algebra.IBPCert
open QED.DimReg (posOrthant)
open QED.Integration.LoopParam
open QED.ThreeLoopD.SetDLift (sdMergedNumerator sdParent)

namespace QED.ChainProof.SetDModel

/-- The DR parent's positive exponents on the eight physical lines. -/
@[expose] def sdModelDRWeight (i : Fin 8) : ℕ := (sdParent i.castSucc).toNat

/-- Linear combination of two fixed-contour moments. -/
theorem sdModel_familyGaussianMoment_add {z : Fin 9 → ℝ}
    (hz : z ∈ sdModelFamilyGaussianDomain) (P Q : MvPolynomial (Fin 3 × Fin 4) ℂ) :
    sdModelFamilyGaussianMoment (P + Q) z =
      sdModelFamilyGaussianMoment P z + sdModelFamilyGaussianMoment Q z := by
  obtain ⟨h, hA⟩ := sdModel_familyGaussianDomain_pos hz
  simp only [sdModelFamilyGaussianMoment, map_add, add_mul]
  exact integral_add (sdModel_integrable_familyGaussian z h.ne' hA P)
    (sdModel_integrable_familyGaussian z h.ne' hA Q)

/-- A scalar coefficient is independent of the Gaussian integration. -/
theorem sdModel_familyGaussianMoment_C_mul (z : Fin 9 → ℝ)
    (c : ℂ) (P : MvPolynomial (Fin 3 × Fin 4) ℂ) :
    sdModelFamilyGaussianMoment (C c * P) z = c * sdModelFamilyGaussianMoment P z := by
  simp only [sdModelFamilyGaussianMoment, map_mul, eval_C, mul_assoc, integral_const_mul]

private theorem familyGaussianMoment_listSum {ι : Type*} {z : Fin 9 → ℝ}
    (hz : z ∈ sdModelFamilyGaussianDomain) (l : List ι)
    (P : ι → MvPolynomial (Fin 3 × Fin 4) ℂ) :
    sdModelFamilyGaussianMoment (l.map P).sum z =
      (l.map fun t => sdModelFamilyGaussianMoment (P t) z).sum := by
  induction l with
  | nil => simp [sdModelFamilyGaussianMoment]
  | cons t l ih => simp only [List.map_cons, List.sum_cons,
      sdModel_familyGaussianMoment_add hz, ih]

private theorem parent_weight_eq (x : Fin 8 → ℝ) :
    (∏ i : Fin 8, (x i : ℂ) ^ ((sdParent i.castSucc : ℂ) - 1) /
      Gamma ((sdParent i.castSucc : ℂ))) = sdModelWeight sdModelDRWeight x := by
  unfold sdModelWeight
  apply Finset.prod_congr rfl
  intro i _
  have h (i : Fin 8) : sdParent i.castSucc = 1 ∨ sdParent i.castSucc = 2 := by
    fin_cases i <;> decide +kernel
  rcases h i with h₁ | h₂
  · norm_num [sdModelDRWeight, h₁, Gamma_one]
  · have hg : Gamma (2 : ℂ) = 1 := by
      simpa only [Nat.cast_one, Nat.factorial_one, one_add_one_eq_two] using
        Gamma_nat_eq_factorial 1
    norm_num [sdModelDRWeight, h₂, hg, cpow_one]

/-- At each positive face parameter, the merged density is the normalized
Gaussian with the completed DR numerator and the DR parent weight. -/
theorem sdModel_mergedIntegrand_eq_familyMoment {x : Fin 8 → ℝ}
    (hx : x ∈ posOrthant 8) :
    sdMergedIntegrand 4 0 x =
      ((Real.pi : ℂ) ^ 6)⁻¹ *
        (sdModelWeight sdModelDRWeight x *
          sdModelFamilyGaussianMoment sdModelDRParentPolynomial (Fin.snoc x 0)) := by
  have hz := sdModel_snoc_mem_familyGaussianDomain hx
  simp only [sdMergedIntegrand, mul_zero, add_zero, parent_weight_eq,
    sdModel_schwingerDiff_eq_familyGaussianMoment _ hz]
  rw [sdModelDRParentPolynomial, familyGaussianMoment_listSum hz]
  simp only [sdModel_familyGaussianMoment_C_mul]
  simp_rw [mul_left_comm (Poly.eval (4 : ℂ) _) (((Real.pi : ℂ) ^ 6)⁻¹)]
  rw [List.sum_map_mul_left]
  ring

end QED.ChainProof.SetDModel
