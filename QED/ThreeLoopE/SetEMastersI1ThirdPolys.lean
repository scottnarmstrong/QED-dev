/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI1SecondPhoton
public import QED.ThreeLoopE.SetEMastersI1ThirdAffine
public import QED.ThreeLoopE.SetEMastersI1PartialFractions
import Mathlib.Tactic.ComputeDegree

/-!
# Rational polynomials in the last photon

Convert the rational weights to polynomials over products of monic squares.
The normalized numerator degrees give vanishing sums of simple residues.
-/

public section

open Polynomial Real
open scoped BigOperators

namespace QED.ThreeLoopE

/-- The two last-photon roots in the determinant-ratio term. -/
@[expose] noncomputable def i1LastEdgeRoot (y : Fin 8 → ℝ) (i : Fin 2) : ℝ :=
  i1LastRoot y (Fin.castLE (by decide : 2 ≤ 6) i)

/-- The three roots attached to each of the four other logarithms. -/
@[expose] noncomputable def i1LastWeightRoot (y : Fin 8 → ℝ) (j : Fin 4) (i : Fin 3) : ℝ :=
  i1LastRoot y ((![(1 : Fin 6), ![2,2,3,4] j, ![3,4,5,5] j] : Fin 3 → Fin 6) i)

/-- The polynomial associated to an affine factor of the last photon. -/
@[expose] noncomputable def i1LastPoly (y : Fin 8 → ℝ) (i : Fin 14) : ℝ[X] :=
  C (i1LastAffine y i).2 * X + C (i1LastAffine y i).1

/-- The numerator of the determinant-ratio term over monic squares. -/
@[expose] noncomputable def i1LastEdgePoly (y : Fin 8 → ℝ) : ℝ[X] :=
  C ((2 * (i1LastAffine y 9).2^2 * (i1LastAffine y 8).2^2)⁻¹) *
    (i1LastPoly y 1 * i1LastPoly y 8 + i1LastPoly y 0 * i1LastPoly y 9)

/-- The two centered-intercept factors for each logarithmic term. -/
@[expose] def i1LastFactorIndex (j : Fin 4) : Fin 14 × Fin 14 :=
  ![((10 : Fin 14), (11 : Fin 14)), (10,12), (11,13), (12,13)] j

/-- The coefficient of the logarithm from the second-photon double pole. -/
@[expose] def i1LastExtra (j : Fin 4) : ℝ :=
  ![0,0,0,1] j

/-- The index of the last-photon slope of the first factor in an affine ratio. -/
@[expose] def i1LastRawIndex (j : Fin 4) : Fin 14 :=
  ![1,3,5,7] j

/-- The numerator of an affine-logarithm weight over monic squares. -/
@[expose] noncomputable def i1LastWeightPoly (y : Fin 8 → ℝ) (j : Fin 4) : ℝ[X] :=
  let (k,l) := i1LastFactorIndex j
  let d := i1LastPoly y k * i1LastPoly y l
  let a := i1LastPoly y (i1LastRawIndex j)
  C ((2 * (i1LastAffine y 9).2^2 * (i1LastAffine y k).2^2 * (i1LastAffine y l).2^2)⁻¹) *
    (C (-2) * i1LastPoly y 1 * a * d +
      (i1LastPoly y 10 * i1LastPoly y 11) * a^2 +
      C (2*i1LastExtra j) * (i1LastPoly y 9)^2 * d)

/-- The determinant-ratio numerator has degree at most two. -/
theorem i1LastEdgePoly_degree (y : Fin 8 → ℝ) :
    (i1LastEdgePoly y).natDegree + 2 ≤ 2 * Fintype.card (Fin 2) := by
  rw [Fintype.card_fin, ← Nat.le_sub_iff_add_le (by decide : 2 ≤ 2 * _)]
  unfold i1LastEdgePoly i1LastPoly
  compute_degree

/-- The other logarithmic numerators have degree at most four. -/
theorem i1LastWeightPoly_degree (y : Fin 8 → ℝ) (j : Fin 4) :
    (i1LastWeightPoly y j).natDegree + 2 ≤ 2 * Fintype.card (Fin 3) := by
  rw [Fintype.card_fin, ← Nat.le_sub_iff_add_le (by decide : 2 ≤ 2 * _)]
  let k := (i1LastFactorIndex j).1
  let l := (i1LastFactorIndex j).2
  let d := i1LastPoly y k * i1LastPoly y l
  let a := i1LastPoly y (i1LastRawIndex j)
  change (C _ * (C (-2) * i1LastPoly y 1 * a * d +
    (i1LastPoly y 10 * i1LastPoly y 11) * a^2 +
    C (2*i1LastExtra j) * (i1LastPoly y 9)^2 * d)).natDegree ≤ 4
  apply (natDegree_C_mul_le _ _).trans
  have h (i : Fin 14) : (i1LastPoly y i).natDegree ≤ 1 := by
    unfold i1LastPoly
    compute_degree
  have hd : d.natDegree ≤ 2 := natDegree_mul_le_of_le (h k) (h l)
  have h₁ : (C (-2) * i1LastPoly y 1 * a * d).natDegree ≤ 4 :=
    natDegree_mul_le_of_le (natDegree_mul_le_of_le
      ((natDegree_C_mul_le _ _).trans (h 1)) (h _)) hd
  have h₂ : ((i1LastPoly y 10 * i1LastPoly y 11) * a^2).natDegree ≤ 4 :=
    natDegree_mul_le_of_le (natDegree_mul_le_of_le (h 10) (h 11))
      (natDegree_pow_le_of_le 2 (h _))
  have h₃ : (C (2*i1LastExtra j) * (i1LastPoly y 9)^2 * d).natDegree ≤ 4 :=
    natDegree_mul_le_of_le ((natDegree_C_mul_le _ _).trans (natDegree_pow_le_of_le 2 (h 9))) hd
  exact (natDegree_add_le _ _).trans (max_le
    ((natDegree_add_le _ _).trans (max_le h₁ h₂)) h₃)

/-- Injectivity of the underlying table roots applies to the determinant ratio. -/
theorem i1LastEdgeRoot_injective {y : Fin 8 → ℝ}
    (h : Function.Injective (i1LastRoot y)) : Function.Injective (i1LastEdgeRoot y) :=
  h.comp (Fin.castLE_injective _)

/-- Injectivity of the underlying table roots applies to every affine logarithm. -/
theorem i1LastWeightRoot_injective {y : Fin 8 → ℝ} (j : Fin 4)
    (h : Function.Injective (i1LastRoot y)) : Function.Injective (i1LastWeightRoot y j) := by
  intro i k he
  have he' := h he
  fin_cases j <;> fin_cases i <;> fin_cases k <;> first | rfl | contradiction

private theorem i1LastRoot_neg {y : Fin 8 → ℝ} (h0 : 0 < y 0) (h1 : 0 < y 1)
    (h2 : 0 < y 2) (h3 : 0 < y 3) (h4 : 0 < y 4) (i : Fin 6) (hi : i ≠ 0) :
    i1LastRoot y i < 0 := by
  unfold i1LastRoot
  apply div_neg_of_neg_of_pos
  · apply neg_neg_of_pos (i1LastAffine_intercept_pos h0 h1 h2 h3 h4 _ ?_)
    fin_cases i <;> first | contradiction | decide
  · apply i1LastAffine_slope_pos h0 h1 h2 h3 h4
    fin_cases i <;> decide

/-- The second determinant-ratio root is strictly negative. -/
theorem i1LastEdgeRoot_one_neg {y : Fin 8 → ℝ} (h0 : 0 < y 0) (h1 : 0 < y 1)
    (h2 : 0 < y 2) (h3 : 0 < y 3) (h4 : 0 < y 4) : i1LastEdgeRoot y 1 < 0 :=
  i1LastRoot_neg h0 h1 h2 h3 h4 1 (by decide)

/-- Every root of the other logarithmic weights is strictly negative. -/
theorem i1LastWeightRoot_neg {y : Fin 8 → ℝ} (h0 : 0 < y 0) (h1 : 0 < y 1)
    (h2 : 0 < y 2) (h3 : 0 < y 3) (h4 : 0 < y 4) (j : Fin 4) (i : Fin 3) :
    i1LastWeightRoot y j i < 0 := by
  unfold i1LastWeightRoot
  apply i1LastRoot_neg h0 h1 h2 h3 h4
  fin_cases i <;> fin_cases j <;> decide

end QED.ThreeLoopE
