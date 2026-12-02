/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.DiracTrace
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.InsertIdx
import Mathlib.Tactic.LinearCombination

/-! # Evaluation of slash words from their Gram matrix -/

public section

namespace QED.Algebra.DiracTrace

/-- Evaluate the four-dimensional trace by pairing the first letter with later letters.
The empty word contributes the trace of the identity. -/
@[expose] def trWord {n : ℕ} {R : Type*} [CommRing R] (G : Fin n → Fin n → R) :
    List (Fin n) → R
  | [] => 4
  | i :: w =>
    -(List.ofFn fun k : Fin w.length =>
      (-1 : R) ^ (k : ℕ) * G i (w.get k) * trWord G (w.eraseIdx k)).sum
termination_by w => w.length
decreasing_by
  have h := List.length_eraseIdx_of_lt k.isLt (l := w)
  simp only [List.length_cons]
  omega

/-- A slash trace depends only on the Gram entries of its letters. -/
theorem trace_slashProd_map_eq_trWord {n : ℕ} (a : Fin n → Fin 4 → ℂ)
    (w : List (Fin n)) :
    Matrix.trace (slashProd (w.map a)) = trWord (fun i j => dotV (a i) (a j)) w := by
  induction w using trWord.induct with
  | case1 => simp [slashProd, trWord]
  | case2 i w ih =>
    rw [trWord, List.sum_ofFn, List.map_cons, trace_slashProd_cons]
    congr 1
    refine Finset.sum_bij (fun k _ => k.cast (List.length_map a)) ?_ ?_ ?_ ?_
    · simp
    · intro k _ j _ h
      exact Fin.ext (congrArg (fun x : Fin w.length => x.val) h)
    · intro k _
      exact ⟨k.cast (List.length_map a).symm, Finset.mem_univ _, Fin.ext rfl⟩
    · intro k _
      have hk := ih (k.cast (List.length_map a))
      simp only [Fin.val_cast] at hk ⊢
      rw [List.eraseIdx_map, hk]
      congr 2
      simp [List.get_eq_getElem]

/-- The coordinate basis of the complex Minkowski vector space. -/
@[expose] def traceBasis (μ : Fin 4) (i : Fin 4) : ℂ := if i = μ then 1 else 0

private theorem metric_row (μ ν : Fin 4) :
    (Minkowski.metric μ ν : ℂ) =
      if μ = ν then (Minkowski.metric μ μ : ℂ) else 0 := by
  rcases eq_or_ne μ ν with rfl | h <;> simp [Minkowski.metric, *]

private theorem metric_diag_cube (μ : Fin 4) :
    (Minkowski.metric μ μ : ℂ) * (Minkowski.metric μ μ : ℂ) *
      (Minkowski.metric μ μ : ℂ) = (Minkowski.metric μ μ : ℂ) := by
  by_cases h : μ = 0 <;> simp [Minkowski.metric, h]

/-- Pairing a coordinate basis vector with a vector selects its lowered component. -/
theorem dotV_traceBasis_left (μ : Fin 4) (a : Fin 4 → ℂ) :
    dotV (traceBasis μ) a = (Minkowski.metric μ μ : ℂ) * a μ := by
  simp only [dotV, traceBasis, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]
  calc
    _ = ∑ ν, if μ = ν then (Minkowski.metric μ μ : ℂ) * a ν else 0 := by
      exact Finset.sum_congr rfl fun ν _ => by rw [metric_row μ ν, ite_mul, zero_mul]
    _ = _ := by simp

/-- Contract two occurrences of a coordinate index with the inverse Minkowski metric. -/
theorem dotV_basis_contract (a b : Fin 4 → ℂ) :
    ∑ μ, ∑ ν, (Minkowski.metric μ ν : ℂ) * dotV (traceBasis μ) a *
      dotV (traceBasis ν) b = dotV a b := by
  conv_rhs => unfold dotV
  apply Finset.sum_congr rfl
  intro μ _
  apply Finset.sum_congr rfl
  intro ν _
  rw [dotV_traceBasis_left, dotV_traceBasis_left]
  rcases eq_or_ne μ ν with rfl | h
  · linear_combination a μ * b μ * metric_diag_cube μ
  · simp [Minkowski.metric, h]

/-- A metric contraction within a single Gram entry counts the four coordinates. -/
theorem dotV_basis_contract_self :
    ∑ μ, ∑ ν, (Minkowski.metric μ ν : ℂ) * dotV (traceBasis μ) (traceBasis ν) = 4 := by
  calc
    _ = ∑ μ : Fin 4, (1 : ℂ) := by
      apply Finset.sum_congr rfl
      intro μ _
      calc
        _ = ∑ ν, if μ = ν then (1 : ℂ) else 0 := by
          apply Finset.sum_congr rfl
          intro ν _
          rw [dotV_traceBasis_left]
          rcases eq_or_ne μ ν with rfl | h
          · simp only [traceBasis, ite_eq_left_of_eq_true, mul_one]
            by_cases h : μ = 0 <;> simp [Minkowski.metric, h]
          · simp [Minkowski.metric, h]
        _ = _ := by simp
    _ = _ := by simp

/-- A kernel computation of the empty word and the first nontrivial Gram pairing. -/
private theorem trWord_kernel_pair :
    trWord (fun _ _ : Fin 1 => (3 : ℤ)) [0, 0] = -12 := by decide +kernel

end QED.Algebra.DiracTrace

end
