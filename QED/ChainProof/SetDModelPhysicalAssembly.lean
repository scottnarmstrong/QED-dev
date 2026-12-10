/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDModelIntegralSum
public import QED.ChainProof.SetDModelPhysicalIntegral
public import QED.ChainProof.SetDModelPauliPolynomial

/-!
# Assembling the physical spin terms and Pauli projector

All contributing spatial tensor entries are represented by integrable
moments at the common canonical parent. The finite projector acts on
the polynomial before taking the weighted integral.
-/

public section

open Complex Matrix MeasureTheory MvPolynomial
open QED.ChainProof.SetDWard QED.ChainProof.SetDPauli QED.ChainProof.SetDNest
open QED.DimReg (posOrthant)
open QED.TwoLoop.Bridge QED.TwoLoop.PauliZero
open QED.Integration.LoopParam

namespace QED.ChainProof.SetDModel

private noncomputable def J (P : MvPolynomial (Fin 3 × Fin 4) ℂ) : ℂ :=
  ∫ x in posOrthant 8, sdModelFamilyWeightedMoment sdModelSoftParent P x

private theorem sum_comp {ι : Type*} (s : Finset ι)
    (P : ι → MvPolynomial (Fin 3 × Fin 4) ℂ) (V : ι → ℂ)
    (h : ∀ i ∈ s, IntegrableOn (sdModelFamilyWeightedMoment sdModelSoftParent (P i))
      (posOrthant 8) ∧ V i = I ^ 3 * J (P i)) :
    IntegrableOn (sdModelFamilyWeightedMoment sdModelSoftParent (∑ i ∈ s, P i))
      (posOrthant 8) ∧
      (∑ i ∈ s, V i) = I ^ 3 * J (∑ i ∈ s, P i) := by
  obtain ⟨hi, he⟩ := sdModel_integral_familyWeightedMoment_sum sdModelSoftParent s P
    (fun i hi => (h i hi).1)
  refine ⟨hi, ?_⟩
  change _ = I ^ 3 * ∫ x in posOrthant 8,
    sdModelFamilyWeightedMoment sdModelSoftParent (∑ i ∈ s, P i) x
  rw [he, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i hi => (h i hi).2

private theorem mul_comp (P : MvPolynomial (Fin 3 × Fin 4) ℂ) (v c : ℂ)
    (h : IntegrableOn (sdModelFamilyWeightedMoment sdModelSoftParent P) (posOrthant 8) ∧
      v = I ^ 3 * J P) :
    IntegrableOn (sdModelFamilyWeightedMoment sdModelSoftParent (C c * P)) (posOrthant 8) ∧
      c * v = I ^ 3 * J (C c * P) := by
  refine ⟨?_, ?_⟩
  · refine (h.1.const_mul c).congr (.of_forall fun x => ?_)
    exact (sdModel_familyWeightedMoment_C_mul sdModelSoftParent c P x).symm
  · unfold J at h ⊢
    rw [h.2, sdModel_integral_familyWeightedMoment_C_mul]
    ring

private theorem swap_outer_sums {R : Type*} [AddCommMonoid R]
    (V : Fin 4 → Fin 4 → Fin 4 → Bool → Fin 3 → R) :
    (∑ a, ∑ b, ∑ c, ∑ o, ∑ g, V a b c o g) =
      ∑ o, ∑ g, ∑ a, ∑ b, ∑ c, V a b c o g := by
  have move (f : Fin 4 → Bool → Fin 3 → R) :
      (∑ a, ∑ o, ∑ g, f a o g) = ∑ o, ∑ g, ∑ a, f a o g := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun o _ => Finset.sum_comm
  simp_rw [move]

private theorem physical_tensor_entry (μ ρ α β : Fin 4) (hρ : ρ ≠ 0) :
    IntegrableOn (sdModelFamilyWeightedMoment sdModelSoftParent
      (sdModelClearedTensor μ ρ α β)) (posOrthant 8) ∧
      sdPhysicalSoftTensor 1 1 1 0 μ ρ α β = I ^ 3 * J (sdModelClearedTensor μ ρ α β) := by
  simp only [sdPhysicalSoftTensor, sdModelClearedTensor, Matrix.of_apply]
  apply mul_comp
  rw [swap_outer_sums]
  refine sum_comp _ _ _ fun o _ => sum_comp _ _ _ fun g _ =>
    sum_comp _ _ _ fun u₁ _ => sum_comp _ _ _ fun u₀ _ => sum_comp _ _ _ fun u₂ _ => ?_
  refine sum_comp _ _ _ fun j hj => sum_comp _ _ _ fun bump _ =>
    sum_comp _ _ _ fun a _ => sum_comp _ _ _ fun b _ => ?_
  exact sdModel_physicalSpinWord_eq_common o g j (Finset.mem_filter.mp hj).2
    bump ρ hρ ![u₀, u₁, u₂] μ α β a b

/-- The spatial Pauli projection commutes with the common-parent integral
and the Wick phase. -/
theorem sdModel_physicalPauli_eq_common :
    IntegrableOn (sdModelFamilyWeightedMoment sdModelSoftParent
      (sdModelProjectPolynomial sdModelClearedTensor)) (posOrthant 8) ∧
    covariantPauliValue 1 1 (sdPhysicalSoftTensor 1 1 1 0) =
      I ^ 3 * ∫ x in posOrthant 8, sdModelFamilyWeightedMoment sdModelSoftParent
        (sdModelProjectPolynomial sdModelClearedTensor) x := by
  simp only [sdModel_unit_project, sdModelProjectPolynomial, Matrix.trace, Matrix.diag,
    Matrix.mul_apply]
  apply mul_comp
  refine sum_comp _ _ _ fun u _ => sum_comp _ _ _ fun ρ _ =>
    sum_comp _ _ _ fun α _ => sum_comp _ _ _ fun β _ => ?_
  rw [mul_comm (sdModelClearedTensor u.succ ρ.succ α β),
    mul_comm (sdPhysicalSoftTensor 1 1 1 0 u.succ ρ.succ α β)]
  exact mul_comp _ _ _ (physical_tensor_entry u.succ ρ.succ α β (Fin.succ_ne_zero ρ))

end QED.ChainProof.SetDModel
