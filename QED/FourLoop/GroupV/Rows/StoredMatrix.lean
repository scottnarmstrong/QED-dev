/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Passage.RowDeriv
import Mathlib.Data.List.GetD

/-!
# A matrix of polynomials from stored lists

The functions of a row are combinations of the functions of the path, with polynomials in `t` over
the rational numbers as coefficients. The matrix of these polynomials is stored by its rows.

* `storedMatrix`: the matrix with the stored rows;
* `aeval_storedMatrix`, `aeval_derivative_storedMatrix`: the value of an entry and of its
  derivative;
* `coeff_zero_storedMatrix`, `storedMatrix_eq_C`: the constant term of an entry, and matrices of
  numbers.
-/

open Finset Polynomial
open QED.FourLoop.Passage QED.FourLoop.Passage.Leg

@[expose] public section

namespace QED.FourLoop.GroupV.Rows

noncomputable section

/-- The stored rows of a matrix. The entry `(i, d, p)` of a row is the polynomial `p / d` in the
column `i`. -/
abbrev MatrixRows := List (List (ℕ × ℕ × List ℤ))

/-- **The matrix with the stored rows `l`.** -/
def storedMatrix (N n : ℕ) (l : MatrixRows) : Matrix (Fin N) (Fin n) ℚ[X] := Matrix.of fun j i =>
  ((l.getD j []).map fun e => if e.1 = (i : ℕ) then
    C ((e.2.1 : ℚ)⁻¹) * (polL e.2.2).map (Int.castRingHom ℚ) else 0).sum

variable {N n : ℕ} {l : MatrixRows}

/-- The members of a list from a fast rule for them. -/
theorem getD_of_map_range {α : Type} {g : ℕ → α} {l : List α} {N : ℕ}
    (h : (List.range N).map g = l) (d : α) {j : ℕ} (hj : j < N) : l.getD j d = g j := by
  subst h
  simp [List.getD, hj]

/-- The value does not depend on the ring of the coefficients. -/
private theorem aeval_map_int (p : ℤ[X]) (x : ℝ) :
    aeval x (p.map (Int.castRingHom ℚ)) = aeval x p := by
  rw [aeval_def, aeval_def, eval₂_map,
    RingHom.ext_int ((algebraMap ℚ ℝ).comp (Int.castRingHom ℚ)) (algebraMap ℤ ℝ)]

/-- **The value of an entry.** -/
theorem aeval_storedMatrix (j : Fin N) (i : Fin n) (x : ℝ) : aeval x (storedMatrix N n l j i) =
    ((l.getD j []).map fun e => if e.1 = (i : ℕ) then evp e.2.2 x / e.2.1 else 0).sum := by
  rw [storedMatrix, Matrix.of_apply, map_list_sum, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun e _ => ?_)
  rw [Function.comp_apply]
  split_ifs
  · rw [map_mul, aeval_C, aeval_map_int, aeval_polL, div_eq_mul_inv, mul_comm]
    simp
  · exact map_zero _

/-- The value of the derivative of a stored polynomial. -/
private theorem aeval_derivative_polL (p : List ℤ) (x : ℝ) :
    aeval x (derivative (polL p)) = evp (derL p) x := by
  have h1 := (polL p).hasDerivAt_aeval x
  simp only [aeval_polL] at h1
  exact h1.unique (hasDerivAt_evp p x)

/-- **The value of the derivative of an entry.** -/
theorem aeval_derivative_storedMatrix (j : Fin N) (i : Fin n) (x : ℝ) :
    aeval x (derivative (storedMatrix N n l j i)) =
      ((l.getD j []).map fun e => if e.1 = (i : ℕ) then evp (derL e.2.2) x / e.2.1 else 0).sum := by
  rw [storedMatrix, Matrix.of_apply, map_list_sum, map_list_sum, List.map_map, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun e _ => ?_)
  rw [Function.comp_apply, Function.comp_apply]
  split_ifs
  · rw [derivative_C_mul, map_mul, aeval_C, derivative_map, aeval_map_int, aeval_derivative_polL,
      div_eq_mul_inv, mul_comm]
    simp
  · simp

/-- All entries have at most one coefficient. -/
def isConstant (l : MatrixRows) : Bool := l.all fun r => r.all fun e => Nat.ble e.2.2.length 1

/-- The constant term of the entry in the row `j` and the column `i`. -/
def constEntry (l : MatrixRows) (j i : ℕ) : ℚ :=
  ((l.getD j []).map fun e => if e.1 = i then (e.2.2.getD 0 0 : ℚ) / e.2.1 else 0).sum

/-- **The constant terms of a stored matrix.** -/
theorem coeff_zero_storedMatrix (j : Fin N) (i : Fin n) :
    (storedMatrix N n l j i).coeff 0 = constEntry l j i := by
  rw [storedMatrix, Matrix.of_apply, constEntry, coeff_zero_eq_eval_zero, ← coe_evalRingHom,
    map_list_sum, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun e _ => ?_)
  simp only [Function.comp_apply, coe_evalRingHom]
  split_ifs
  · rw [eval_mul, eval_C, ← coeff_zero_eq_eval_zero, coeff_map]
    cases e.2.2 with
    | nil => simp
    | cons a t => simp [div_eq_mul_inv, mul_comm]
  · simp

/-- **A matrix of numbers.** -/
theorem storedMatrix_eq_C (h : isConstant l = true) (j : Fin N) (i : Fin n) :
    storedMatrix N n l j i = C (constEntry l j i) := by
  rw [storedMatrix, Matrix.of_apply, constEntry, map_list_sum, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun e he => ?_)
  have h1 : e.2.2.length ≤ 1 := by
    have hj : l.getD j [] ∈ l := by
      rcases lt_or_ge (j : ℕ) l.length with h2 | h2
      · rw [List.getD_eq_getElem _ _ h2]
        exact List.getElem_mem _
      · rw [List.getD_eq_default _ _ h2] at he
        simp at he
    exact Nat.le_of_ble_eq_true (List.all_eq_true.1 (List.all_eq_true.1 h _ hj) e he)
  rw [Function.comp_apply]
  split_ifs
  · match e.2.2, h1 with
    | [], _ => simp
    | [c], _ => simp [div_eq_mul_inv, mul_comm]
  · simp

end

end QED.FourLoop.GroupV.Rows
