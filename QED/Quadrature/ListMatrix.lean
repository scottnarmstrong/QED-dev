/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Matrix.Diagonal
import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Products of integer matrices given by lists of rows

`killRow M s a b k` is a finite test for the row `k` of `(2 M + s) ^ b * M ^ a = 0`, where `M` is
an `n × n` matrix given by the list of its rows. Each row of the product is computed from a unit
vector.
-/

@[expose] public section

open Matrix

namespace QED.Quadrature.ListMatrix

/-- The matrix with the given rows. -/
def mat (n : ℕ) (M : List (List ℤ)) : Matrix (Fin n) (Fin n) ℤ :=
  .of fun i j => (M.getD i []).getD j 0

/-- The vector with the given entries. -/
def vec (n : ℕ) (v : List ℤ) : Fin n → ℤ := fun j => v.getD j 0

/-- `c r + a`. -/
def addS (c : ℤ) : List ℤ → List ℤ → List ℤ
  | [], a => a
  | x :: r, [] => c * x :: addS c r []
  | x :: r, y :: a => (c * x + y) :: addS c r a

/-- The product of a row with a matrix. -/
def rowMul : List ℤ → List (List ℤ) → List ℤ
  | x :: v, r :: M => if x = 0 then rowMul v M else addS x r (rowMul v M)
  | _, _ => []

theorem addS_getD (c : ℤ) : ∀ (r a : List ℤ) (j : ℕ),
    (addS c r a).getD j 0 = c * r.getD j 0 + a.getD j 0
  | [], a, j => by simp [addS]
  | x :: r, [], 0 => by simp [addS]
  | x :: r, [], j + 1 => by simpa [addS] using addS_getD c r [] j
  | x :: r, y :: a, 0 => by simp [addS]
  | x :: r, y :: a, j + 1 => by simpa [addS] using addS_getD c r a j

theorem rowMul_getD (j : ℕ) : ∀ (n : ℕ) (v : List ℤ) (M : List (List ℤ)), M.length ≤ n →
    (rowMul v M).getD j 0 = ∑ i : Fin n, v.getD i 0 * (M.getD i []).getD j 0
  | n, [], M, _ => by simp [rowMul]
  | n, x :: v, [], _ => by simp [rowMul]
  | 0, x :: v, r :: M, h => by simp at h
  | n + 1, x :: v, r :: M, h => by
    have h1 := rowMul_getD j n v M (by simpa using h)
    rw [Fin.sum_univ_succ, rowMul]
    split_ifs with hx
    · rw [h1]; simp [hx]
    · rw [addS_getD, h1]; simp

variable {n : ℕ} {M : List (List ℤ)}

theorem vec_rowMul (hM : M.length ≤ n) (v : List ℤ) :
    vec n (rowMul v M) = vec n v ᵥ* mat n M := by
  funext j
  exact rowMul_getD j n v M hM

/-- The product of a row with `2 M + s`. -/
def rowMulS (M : List (List ℤ)) (s : ℤ) (v : List ℤ) : List ℤ := addS 2 (rowMul v M) (addS s v [])

theorem vec_rowMulS (hM : M.length ≤ n) (s : ℤ) (v : List ℤ) :
    vec n (rowMulS M s v) = vec n v ᵥ* (2 * mat n M + (s : Matrix (Fin n) (Fin n) ℤ)) := by
  have h1 : vec n (rowMulS M s v) = (2 : ℤ) • vec n (rowMul v M) + s • vec n v := by
    funext j
    simp only [vec, rowMulS, addS_getD, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    simp
  have h2 : 2 * mat n M + (s : Matrix (Fin n) (Fin n) ℤ) =
      (2 : ℤ) • mat n M + s • (1 : Matrix (Fin n) (Fin n) ℤ) := by
    rw [two_mul, two_smul]
    congr 1
    ext i j
    simp [Matrix.one_apply, Matrix.intCast_apply]
  rw [h1, vec_rowMul hM, h2, vecMul_add, vecMul_smul, vecMul_smul, vecMul_one]

theorem vec_iterate {f : List ℤ → List ℤ} {A : Matrix (Fin n) (Fin n) ℤ}
    (h : ∀ v, vec n (f v) = vec n v ᵥ* A) (v : List ℤ) : ∀ a : ℕ,
    vec n (f^[a] v) = vec n v ᵥ* A ^ a
  | 0 => by simp
  | a + 1 => by rw [Function.iterate_succ_apply', h, vec_iterate h v a, vecMul_vecMul, ← pow_succ]

/-- The unit vector. -/
def unit (k : ℕ) : List ℤ := List.replicate k 0 ++ [1]

theorem vec_unit (k : Fin n) : vec n (unit k) = Pi.single k 1 := by
  funext j
  rw [vec, unit, Pi.single_apply]
  rcases lt_trichotomy (j : ℕ) k with h | h | h
  · rw [ite_eq_right fun h' => by rw [h'] at h; exact lt_irrefl _ h]
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left, h]
  · rw [ite_eq_left (Fin.ext h), h]; simp [List.getD_eq_getElem?_getD]
  · rw [ite_eq_right fun h' => by rw [h'] at h; exact lt_irrefl _ h]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]; rfl

/-- The row `k` of the test that `(2 M + s) ^ b * M ^ a` is zero. -/
def killRow (M : List (List ℤ)) (s : ℤ) (a b k : ℕ) : Bool :=
  ((fun v => rowMul v M)^[a] ((rowMulS M s)^[b] (unit k))).all fun x => decide (x = 0)

theorem eq_zero_of_killRow (hM : M.length ≤ n) {s : ℤ} {a b : ℕ}
    (h : ∀ k < n, killRow M s a b k = true) :
    (2 * mat n M + (s : Matrix (Fin n) (Fin n) ℤ)) ^ b * mat n M ^ a = 0 := by
  ext k j
  have h1 := h k k.2
  rw [killRow, List.all_eq_true] at h1
  have h2 : vec n ((fun v => rowMul v M)^[a] ((rowMulS M s)^[b] (unit k))) = 0 := by
    funext i
    rw [vec, List.getD_eq_getElem?_getD]
    rcases h3 : ((fun v => rowMul v M)^[a] ((rowMulS M s)^[b] (unit k)))[(i : ℕ)]? with _ | x
    · rfl
    · exact of_decide_eq_true (h1 x (List.mem_of_getElem? h3))
  rw [vec_iterate (vec_rowMul hM), vec_iterate (vec_rowMulS hM s), vec_unit, vecMul_vecMul,
    single_one_vecMul] at h2
  exact congrFun h2 j

end QED.Quadrature.ListMatrix
end
