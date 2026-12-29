/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SetThree.JointAtOne.ColumnsTest
public import QED.FourLoop.GroupV.SetThree.PathEquations

/-!
# The equation of the joint of set 3 at `t = 1`

The stored lists `partsBelow` and `partsAbove` are the first Taylor coefficients at `t = 1` of the
finite parts of the two rows. From the test of all functions of the path (`columnTest`) follows the
equation that `JointAtOneData` needs, for all polynomials with these Taylor coefficients
(`exists_equation`).
-/

@[expose] public section

namespace QED.FourLoop.GroupV.SetThree.JointAtOne

open Finset Polynomial
open QED.FourLoop.Passage QED.FourLoop.Passage.Leg QED.FourLoop.GroupV.Rows

noncomputable section

/-- The common denominator of the Taylor coefficients of the parts of the row below one. -/
def partsDenominatorBelow : ℚ := (denominatorBelow : ℚ) * ((16 : ℕ) : ℚ) ^ (5 + 0 + 1)

/-- The common denominator of the Taylor coefficients of the parts of the row above one. -/
def partsDenominatorAbove : ℚ := (denominatorAbove : ℚ) * ((16 : ℕ) : ℚ) ^ (5 + 0 + 1)

/-- The conditions on the denominators and on the bounds of the test. -/
theorem numbers_ok :
    (factorBelow * matrixDenominatorBelow * partsDenominatorBelow : ℚ) = commonDenominator ∧
    (factorAbove * matrixDenominatorAbove * partsDenominatorAbove : ℚ) = commonDenominator ∧
    (solutionFactor * solutionDenominator : ℚ) = commonDenominator ∧
    0 < matrixDenominatorBelow ∧ 0 < matrixDenominatorAbove ∧ 0 < commonDenominator ∧
    2 * coefficientBound ≤ base ∧ partsDenominatorBelow ≠ 0 ∧ partsDenominatorAbove ≠ 0 := by
  decide +kernel

/-- The entries of a column of the path system. -/
private theorem entries_pathSystem (i : ℕ) (hi : i < 358) :
    incr (pathSystem.all.getD i default).ent 0 = true ∧
      ∀ p ∈ (pathSystem.all.getD i default).ent, p.1 < 358 := by
  have h1 := List.all_eq_true.1 entriesTest_pathSystem (pathSystem.all.getD i default) (by
    rw [List.getD_eq_getElem _ _ (show i < pathSystem.all.length from length_pathSystem ▸ hi)]
    exact List.getElem_mem _)
  obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).to_iff.1 h1
  exact ⟨h1, fun p hp => Nat.blt_eq.to_iff.1 (List.all_eq_true.1 h2 p hp)⟩

/-- **The equation of the joint at `t = 1`**, for all polynomials `P` and `P'` with the stored
Taylor coefficients. The hypotheses `h₁`, …, `h₄` say that the matrices and their columns have the
same entries. -/
theorem exists_equation {P P' : ℕ → ℚ[X]}
    (hP : ∀ j < 354, HasTaylor (5 + 1) (C partsDenominatorBelow * P j) (partsBelow.get j))
    (hP' : ∀ j < 142, HasTaylor (5 + 1) (C partsDenominatorAbove * P' j) (partsAbove.get j))
    (h₁ : entriesTest RowBelow.functionMatrix.columns.tree.get 358 RowBelow.functionMatrix 0 = true)
    (h₂ : entriesTest RowBelow.functionMatrix.tree.get 354 RowBelow.functionMatrix.columns 0 = true)
    (h₃ : entriesTest RowAbove.functionMatrix.columns.tree.get 358 RowAbove.functionMatrix 0 = true)
    (h₄ : entriesTest RowAbove.functionMatrix.tree.get 142 RowAbove.functionMatrix.columns 0 = true)
    (i : Fin 358) :
    ∃ w : ℚ[X], ∑ j : Fin 354, P j * storedMatrix 354 358 RowBelow.functionMatrix j i -
        ∑ j : Fin 142, P' j * storedMatrix 142 358 RowAbove.functionMatrix j i =
      (X - 1) * (derivative (numbers.solution solutionDenominator i *
          (pathLead i).map (Int.castRingHom ℚ)) +
        ∑ l : Fin 358, numbers.solution solutionDenominator l *
          (pathCoefficient l i).map (Int.castRingHom ℚ)) -
        ((5 : ℕ) : ℚ[X]) * (numbers.solution solutionDenominator i *
          (pathLead i).map (Int.castRingHom ℚ)) +
        (∑ k ∈ range (5 + 1), C (remainder i k) * (X - 1) ^ k + (X - 1) ^ (5 + 1) * w) := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, -, -⟩ := numbers_ok
  have hA : ∑ j : Fin 354, P j * storedMatrix 354 358 RowBelow.functionMatrix j i =
      ((RowBelow.functionMatrix.columns.getD i []).map fun e =>
        P e.1 * entryPolynomial e.2).sum := by
    rw [← sum_rows_eq_sum_column RowBelow.functionMatrix.tree_eq
      RowBelow.functionMatrix.columns.tree_eq h₁ h₂ P i.2]
    exact Fin.sum_univ_eq_sum_range
      (fun j => P j * matrixEntry (RowBelow.functionMatrix.getD j []) i) 354
  have hB : ∑ j : Fin 142, P' j * storedMatrix 142 358 RowAbove.functionMatrix j i =
      ((RowAbove.functionMatrix.columns.getD i []).map fun e =>
        P' e.1 * entryPolynomial e.2).sum := by
    rw [← sum_rows_eq_sum_column RowAbove.functionMatrix.tree_eq
      RowAbove.functionMatrix.columns.tree_eq h₃ h₄ P' i.2]
    exact Fin.sum_univ_eq_sum_range
      (fun j => P' j * matrixEntry (RowAbove.functionMatrix.getD j []) i) 142
  obtain ⟨h5, h6⟩ := entries_pathSystem i i.2
  rw [hA, hB]
  exact JointNumbers.columnTest_sound (D := numbers) (n := 358) (i := i.1) (NA := 354) (NB := 142)
    (S := pathSystem.all) n4 n5 n6 denominatorsDivide_weights n7
    (fun i => Nat.le_of_ble_eq_true (ITree.all_sound i absSum_solution)) hP hP'
    (fun e he => ((increasing_of_test (entriesTest_sound h₂ i).1).2 e he).2)
    (fun e he => ((increasing_of_test (entriesTest_sound h₄ i).1).2 e he).2) n1 n2 n3 h5 h6
    (columnTest i i.2)

end

end QED.FourLoop.GroupV.SetThree.JointAtOne
