/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.@@NS@@.JointAtOne.ColumnsTest
public import QED.FourLoop.GroupV.@@NS@@.PathEquations

/-!
# The equation of the joint of @@NAME@@ at `t = 1`

The stored lists `partsBelow` and `partsAbove` are the first Taylor coefficients at `t = 1` of the
finite parts of the two rows. From the test of all functions of the path (`columnTest`) follows the
equation that `JointAtOneData` needs, for all polynomials with these Taylor coefficients
(`exists_equation`).
-/

@[expose] public section

namespace QED.FourLoop.GroupV.@@NS@@.JointAtOne

open Finset Polynomial
open QED.FourLoop.Passage QED.FourLoop.Passage.Leg QED.FourLoop.GroupV.Rows

noncomputable section

/-- The common denominator of the Taylor coefficients of the parts of the row below one. -/
def partsDenominatorBelow : ℚ := (denominatorBelow : ℚ) * ((@@Q_below@@ : ℕ) : ℚ) ^ (@@K@@ + 0 + 1)

/-- The common denominator of the Taylor coefficients of the parts of the row above one. -/
def partsDenominatorAbove : ℚ := (denominatorAbove : ℚ) * ((@@Q_above@@ : ℕ) : ℚ) ^ (@@K@@ + 0 + 1)

/-- The conditions on the denominators and on the bounds of the test. -/
theorem numbers_ok :
    (factorBelow * matrixDenominatorBelow * partsDenominatorBelow : ℚ) = commonDenominator ∧
    (factorAbove * matrixDenominatorAbove * partsDenominatorAbove : ℚ) = commonDenominator ∧
    (solutionFactor * solutionDenominator : ℚ) = commonDenominator ∧
    0 < matrixDenominatorBelow ∧ 0 < matrixDenominatorAbove ∧ 0 < commonDenominator ∧
    2 * coefficientBound ≤ base ∧ partsDenominatorBelow ≠ 0 ∧ partsDenominatorAbove ≠ 0 := by
  decide +kernel

/-- The entries of a column of the path system. -/
private theorem entries_pathSystem (i : ℕ) (hi : i < @@NF@@) :
    incr (pathSystem.all.getD i default).ent 0 = true ∧
      ∀ p ∈ (pathSystem.all.getD i default).ent, p.1 < @@NF@@ := by
  have h1 := List.all_eq_true.1 entriesTest_pathSystem (pathSystem.all.getD i default) (by
    rw [List.getD_eq_getElem _ _ (show i < pathSystem.all.length from length_pathSystem ▸ hi)]
    exact List.getElem_mem _)
  obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).to_iff.1 h1
  exact ⟨h1, fun p hp => Nat.blt_eq.to_iff.1 (List.all_eq_true.1 h2 p hp)⟩

/-- **The equation of the joint at `t = 1`**, for all polynomials `P` and `P'` with the stored
Taylor coefficients. The hypotheses `h₁`, …, `h₄` say that the matrices and their columns have the
same entries. -/
theorem exists_equation {P P' : ℕ → ℚ[X]}
    (hP : ∀ j < @@N_below@@, HasTaylor (@@K@@ + 1) (C partsDenominatorBelow * P j) (partsBelow.get j))
    (hP' : ∀ j < @@N_above@@, HasTaylor (@@K@@ + 1) (C partsDenominatorAbove * P' j) (partsAbove.get j))
    (h₁ : entriesTest RowBelow.functionMatrix.columns.tree.get @@NF@@ RowBelow.functionMatrix 0 = true)
    (h₂ : entriesTest RowBelow.functionMatrix.tree.get @@N_below@@ RowBelow.functionMatrix.columns 0 = true)
    (h₃ : entriesTest RowAbove.functionMatrix.columns.tree.get @@NF@@ RowAbove.functionMatrix 0 = true)
    (h₄ : entriesTest RowAbove.functionMatrix.tree.get @@N_above@@ RowAbove.functionMatrix.columns 0 = true)
    (i : Fin @@NF@@) :
    ∃ w : ℚ[X], ∑ j : Fin @@N_below@@, P j * storedMatrix @@N_below@@ @@NF@@ RowBelow.functionMatrix j i -
        ∑ j : Fin @@N_above@@, P' j * storedMatrix @@N_above@@ @@NF@@ RowAbove.functionMatrix j i =
      (X - 1) * (derivative (numbers.solution solutionDenominator i *
          (pathLead i).map (Int.castRingHom ℚ)) +
        ∑ l : Fin @@NF@@, numbers.solution solutionDenominator l *
          (pathCoefficient l i).map (Int.castRingHom ℚ)) -
        ((@@K@@ : ℕ) : ℚ[X]) * (numbers.solution solutionDenominator i *
          (pathLead i).map (Int.castRingHom ℚ)) +
        (∑ k ∈ range (@@K@@ + 1), C (remainder i k) * (X - 1) ^ k + (X - 1) ^ (@@K@@ + 1) * w) := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, -, -⟩ := numbers_ok
  have hA : ∑ j : Fin @@N_below@@, P j * storedMatrix @@N_below@@ @@NF@@ RowBelow.functionMatrix j i =
      ((RowBelow.functionMatrix.columns.getD i []).map fun e =>
        P e.1 * entryPolynomial e.2).sum := by
    rw [← sum_rows_eq_sum_column RowBelow.functionMatrix.tree_eq
      RowBelow.functionMatrix.columns.tree_eq h₁ h₂ P i.2]
    exact Fin.sum_univ_eq_sum_range
      (fun j => P j * matrixEntry (RowBelow.functionMatrix.getD j []) i) @@N_below@@
  have hB : ∑ j : Fin @@N_above@@, P' j * storedMatrix @@N_above@@ @@NF@@ RowAbove.functionMatrix j i =
      ((RowAbove.functionMatrix.columns.getD i []).map fun e =>
        P' e.1 * entryPolynomial e.2).sum := by
    rw [← sum_rows_eq_sum_column RowAbove.functionMatrix.tree_eq
      RowAbove.functionMatrix.columns.tree_eq h₃ h₄ P' i.2]
    exact Fin.sum_univ_eq_sum_range
      (fun j => P' j * matrixEntry (RowAbove.functionMatrix.getD j []) i) @@N_above@@
  obtain ⟨h5, h6⟩ := entries_pathSystem i i.2
  rw [hA, hB]
  exact JointNumbers.columnTest_sound (D := numbers) (n := @@NF@@) (i := i.1) (NA := @@N_below@@) (NB := @@N_above@@)
    (S := pathSystem.all) n4 n5 n6 denominatorsDivide_weights n7
    (fun i => Nat.le_of_ble_eq_true (ITree.all_sound i absSum_solution)) hP hP'
    (fun e he => ((increasing_of_test (entriesTest_sound h₂ i).1).2 e he).2)
    (fun e he => ((increasing_of_test (entriesTest_sound h₄ i).1).2 e he).2) n1 n2 n3 h5 h6
    (columnTest i i.2)

end

end QED.FourLoop.GroupV.@@NS@@.JointAtOne
