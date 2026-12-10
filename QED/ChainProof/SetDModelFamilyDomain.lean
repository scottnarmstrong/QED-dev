/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDModelFamilyDenominator
public import QED.DimReg.OrthantFTC
public import QED.Integration.LoopParamAlgebra

/-!
# An open Gaussian domain containing the ninth face

The sixth and ninth parameters have the same kinetic row. Their sum
therefore controls that row even at negative values of the ninth parameter.
-/

public section

open Set Matrix
open QED.DimReg (posOrthant mem_posOrthant)
open QED.Integration.LoopParam

namespace QED.ChainProof.SetDModel

/-- All kinetic row weights after combining the two copies of the closed-loop row. -/
@[expose] def sdModelFamilyGaussianDomain : Set (Fin 9 → ℝ) :=
  {z | ∀ i : Fin 8, 0 < z i.castSucc + if i = 5 then z 8 else 0}

/-- The domain is open in all nine real parameter coordinates. -/
theorem sdModel_isOpen_familyGaussianDomain : IsOpen sdModelFamilyGaussianDomain := by
  have he : sdModelFamilyGaussianDomain =
      ⋂ i : Fin 8, {z : Fin 9 → ℝ | 0 < z i.castSucc + if i = 5 then z 8 else 0} := by
    ext z
    simp [sdModelFamilyGaussianDomain]
  rw [he]
  refine isOpen_iInter_of_finite fun i => isOpen_lt continuous_const ?_
  split_ifs <;> fun_prop

/-- Positive face coordinates lie in the open Gaussian domain. -/
theorem sdModel_snoc_mem_familyGaussianDomain {x : Fin 8 → ℝ} (hx : x ∈ posOrthant 8) :
    Fin.snoc x 0 ∈ sdModelFamilyGaussianDomain := by
  intro i
  have hh : Fin.snoc (α := fun _ => ℝ) x 0 (8 : Fin 9) = 0 := by
    change Fin.snoc (α := fun _ => ℝ) x 0 (Fin.last 8) = 0
    exact Fin.snoc_last (α := fun _ => ℝ) 0 x
  change 0 < Fin.snoc (α := fun _ => ℝ) x 0 i.castSucc +
    if i = 5 then Fin.snoc (α := fun _ => ℝ) x 0 8 else 0
  simpa only [Fin.snoc_castSucc, hh, ite_self, add_zero] using mem_posOrthant.mp hx i

private theorem collapsed_span (y : Fin 3 → ℝ)
    (hy : ∀ i : Fin 8, ∑ s, sdModelFamilyAlpha i.castSucc s * y s = 0) : y = 0 := by
  have h0 := hy 0
  have h1 := hy 1
  have h2 := hy 5
  norm_num [Fin.sum_univ_three, sdModelFamilyAlpha, sdModelFamilyRows, Matrix.vecHead,
    Matrix.vecTail] at h0 h1 h2
  funext s
  fin_cases s
  · exact h0
  · exact h1
  · exact h2

/-- The parameter sum is positive and the family matrix is positive definite
throughout this neighborhood of the ninth face. -/
theorem sdModel_familyGaussianDomain_pos {z : Fin 9 → ℝ}
    (hz : z ∈ sdModelFamilyGaussianDomain) :
    (0 < ∑ i, z i) ∧ (symanzikMatrix sdModelFamilyAlpha z).PosDef := by
  let z' : Fin 8 → ℝ := fun i => z i.castSucc + if i = 5 then z 8 else 0
  let α' : Fin 8 → Fin 3 → ℝ := fun i => sdModelFamilyAlpha i.castSucc
  have hz' : ∀ i, 0 < z' i := hz
  have hsum : (∑ i, z' i) = ∑ i, z i := by
    conv_rhs => rw [Fin.sum_univ_castSucc]
    simp [z', Finset.sum_add_distrib, show Fin.last 8 = (8 : Fin 9) by rfl]
  have hA : symanzikMatrix α' z' = symanzikMatrix sdModelFamilyAlpha z := by
    ext s t
    change (∑ i : Fin 8, z' i * α' i s * α' i t) =
      ∑ i : Fin 9, z i * sdModelFamilyAlpha i s * sdModelFamilyAlpha i t
    conv_rhs => rw [Fin.sum_univ_castSucc]
    simp [z', α', add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
    rfl
  exact ⟨hsum ▸ Finset.sum_pos (fun i _ => hz' i) Finset.univ_nonempty,
    hA ▸ posDef_symanzikMatrix α' hz' collapsed_span⟩

end QED.ChainProof.SetDModel
