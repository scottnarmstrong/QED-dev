/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import QED.Algebra.SparseUnit.Basic

/-!
# The inverse of a sparse system modulo 31

* `exists_inverse`: if zero is the only solution of a system with `n` equations for `n` columns,
  then its matrix has an inverse.
-/

public section

noncomputable section

open Finset

namespace QED.Algebra.SparseUnit

/-- The value of a row is linear. -/
theorem rowSum_eq_sum {n : ℕ} {y : ℕ → ZMod 31} (hy : ∀ c, n ≤ c → y c = 0)
    (l : List (ℕ × ℕ)) : rowSum y l = ∑ k ∈ range n, rowSum (Pi.single k 1) l * y k := by
  induction l with
  | nil => simp [rowSum]
  | cons e l ih =>
    simp only [rowSum, List.map_cons, List.sum_cons] at ih ⊢
    simp only [ih, add_mul, sum_add_distrib]
    congr 1
    by_cases h : e.1 < n
    · rw [sum_eq_single_of_mem e.1 (mem_range.2 h) fun k _ hk => ?_, Pi.single_eq_same, mul_one]
      rw [Pi.single_eq_of_ne hk.symm, mul_zero, zero_mul]
    · rw [hy _ (not_lt.1 h), mul_zero, sum_eq_zero fun k hk => ?_]
      rw [Pi.single_eq_of_ne (by have := mem_range.1 hk; omega), mul_zero, zero_mul]

/-- A matrix over a field whose kernel is zero has an inverse. -/
theorem mul_inv_of_ker {K : Type*} [Field K] {n : ℕ} (M : Matrix (Fin n) (Fin n) K)
    (h : ∀ v, M.mulVec v = 0 → v = 0) : ∃ N, M * N = 1 := by
  have h1 : Function.Injective M.mulVec := (injective_iff_map_eq_zero M.mulVecLin).2 h
  exact ⟨M⁻¹, Matrix.mul_nonsing_inv M
    ((Matrix.isUnit_iff_isUnit_det M).1 (Matrix.mulVec_injective_iff_isUnit.1 h1))⟩

/-- **The inverse.** If zero is the only solution, then there are numbers `N k l` such that the
equation `i` has at the column `l` of `N` the value `1` for `i = l` and `0` otherwise. -/
theorem exists_inverse {n : ℕ} {r : ℕ → List (ℕ × ℕ)}
    (h : ∀ y : ℕ → ZMod 31, (∀ i < n, rowSum y (r i) = 0) → ∀ c < n, y c = 0) :
    ∃ N : ℕ → ℕ → ZMod 31, ∀ i < n, ∀ l < n,
      rowSum (fun k => N k l) (r i) = if i = l then 1 else 0 := by
  have : Fact (Nat.Prime 31) := ⟨by decide⟩
  let M : Matrix (Fin n) (Fin n) (ZMod 31) := .of fun i k => rowSum (Pi.single (k : ℕ) 1) (r i)
  have hM (y : ℕ → ZMod 31) (hy : ∀ c, n ≤ c → y c = 0) (i : Fin n) :
      M.mulVec (fun k => y k) i = rowSum y (r i) := by
    rw [rowSum_eq_sum hy, sum_range]
    rfl
  obtain ⟨N', h2⟩ := mul_inv_of_ker M fun v hv => funext fun c => by
    let y (c : ℕ) : ZMod 31 := if h : c < n then v ⟨c, h⟩ else 0
    have hy : (fun k : Fin n => y k) = v := funext fun k => dite_eq_left k.2
    have h2 := h y (fun i hi => by
      rw [← hM y (fun c hc => dite_eq_right (not_lt.2 hc)) ⟨i, hi⟩, hy]
      exact congrFun hv ⟨i, hi⟩) c c.2
    exact (congrFun hy c).symm.trans h2
  let N (k l : ℕ) : ZMod 31 := if h : k < n ∧ l < n then N' ⟨k, h.1⟩ ⟨l, h.2⟩ else 0
  refine ⟨N, fun i hi l hl' => ?_⟩
  rw [← hM (fun k => N k l) (fun c hc => dite_eq_right fun h => not_lt.2 hc h.1) ⟨i, hi⟩]
  have h3 := congrFun (congrFun h2 ⟨i, hi⟩) ⟨l, hl'⟩
  rw [Matrix.one_apply, Matrix.mul_apply] at h3
  have h4 : (if (⟨i, hi⟩ : Fin n) = ⟨l, hl'⟩ then (1 : ZMod 31) else 0) = if i = l then 1 else 0 :=
    if_congr (Fin.mk.injEq i hi l hl' ▸ Iff.rfl) rfl rfl
  rw [← h4, ← h3]
  change ∑ k : Fin n, M ⟨i, hi⟩ k * N k l = _
  refine sum_congr rfl fun k _ => ?_
  rw [show N k l = N' ⟨k, k.2⟩ ⟨l, hl'⟩ from dite_eq_left ⟨k.2, hl'⟩]

end QED.Algebra.SparseUnit

end

end
