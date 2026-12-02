/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.DiracTracePairing
import Mathlib.Tactic.Ring

/-!
# Elimination of contracted indices from a Gram monomial

A contracted coordinate occurs either in two factors or at both ends of a
single factor. The corresponding products contract to one Gram factor or
to the dimension. The untouched factors are carried through the basis sum.
-/

public section

namespace QED.Algebra.DiracTrace

/-- Sign of a coordinate of the mostly-plus metric. -/
@[expose] def traceIndexSign (μ : Fin 4) : ℂ := if μ = 0 then -1 else 1

/-- Evaluate a Gram factor between two indexed vectors. -/
@[expose] noncomputable def traceGram (v : ℕ → Fin 4 → ℂ) (i j : ℕ) : ℂ :=
  dotV (v i) (v j)

private theorem traceDot_diagonal (a b : Fin 4 → ℂ) :
    dotV a b = ∑ μ, traceIndexSign μ * a μ * b μ := by
  unfold dotV
  apply Finset.sum_congr rfl
  intro μ _
  have h (ν : Fin 4) :
      (Minkowski.metric μ ν : ℂ) = if μ = ν then traceIndexSign μ else 0 := by
    rcases eq_or_ne μ ν with rfl | h
    · by_cases h : μ = 0 <;> simp [Minkowski.metric, traceIndexSign, h]
    · simp [Minkowski.metric, h]
  simp only [h, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private theorem traceDot_comm (a b : Fin 4 → ℂ) : dotV a b = dotV b a := by
  simp only [traceDot_diagonal]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem indexSign_square (μ : Fin 4) : traceIndexSign μ * traceIndexSign μ = 1 := by
  by_cases h : μ = 0 <;> simp [traceIndexSign, h]

/-- The metric row whose slash is the gamma matrix of that coordinate. -/
@[expose] noncomputable def traceIndexVector (μ ν : Fin 4) : ℂ :=
  (Minkowski.metric μ ν : ℂ)

private theorem traceIndexVector_row (μ ν : Fin 4) :
    traceIndexVector μ ν = if μ = ν then traceIndexSign μ else 0 := by
  rcases eq_or_ne μ ν with rfl | h
  · by_cases h : μ = 0 <;> simp [traceIndexVector, Minkowski.metric, traceIndexSign, h]
  · simp [traceIndexVector, Minkowski.metric, h]

private theorem index_vector_dot (μ : Fin 4) (a : Fin 4 → ℂ) :
    dotV (traceIndexVector μ) a = a μ := by
  rw [traceDot_diagonal]
  calc
    _ = ∑ ν, if μ = ν then a ν else 0 := by
      apply Finset.sum_congr rfl
      intro ν _
      rcases eq_or_ne μ ν with rfl | h
      · simp [traceIndexVector_row, indexSign_square]
      · simp [traceIndexVector_row, h]
    _ = _ := by simp

private theorem contract_distinct_factors (a b : Fin 4 → ℂ) :
    ∑ μ, traceIndexSign μ * (dotV (traceIndexVector μ) a * dotV (traceIndexVector μ) b) =
      dotV a b := by
  rw [traceDot_diagonal a b]
  simp only [index_vector_dot, mul_assoc]

private theorem contract_self_factor :
    ∑ μ, traceIndexSign μ * dotV (traceIndexVector μ) (traceIndexVector μ) = 4 := by
  simp [index_vector_dot, traceIndexVector_row, indexSign_square]

/-- Pull out the edges incident to one index, recording the opposite ends.
A self-edge is recorded once with the same index as its opposite end. -/
@[expose] def splitTraceEdges (i : ℕ) : List (ℕ × ℕ) → List ℕ × List (ℕ × ℕ)
  | [] => ([], [])
  | (a, b) :: es =>
    let (near, far) := splitTraceEdges i es
    if a = i then (b :: near, far)
    else if b = i then (a :: near, far)
    else (near, (a, b) :: far)

/-- Eliminate an index with two occurrences and record the resulting coefficient.
Layouts with a different number of occurrences are outside the contraction rule. -/
@[expose] def eliminateTraceIndex (i : ℕ) (edges : List (ℕ × ℕ)) :
    Option (ℤ × List (ℕ × ℕ)) :=
  let (near, far) := splitTraceEdges i edges
  match near with
  | [j] => if j = i then some (4, far) else none
  | [j, k] => if j ≠ i ∧ k ≠ i then some (1, (j, k) :: far) else none
  | _ => none

private theorem splitTraceEdges_product (i : ℕ) (es : List (ℕ × ℕ)) (v : ℕ → Fin 4 → ℂ) :
    evalTraceEdges (traceGram v) es =
      (((splitTraceEdges i es).1.map fun j => traceGram v i j).prod) *
        evalTraceEdges (traceGram v) (splitTraceEdges i es).2 := by
  induction es with
  | nil => simp [evalTraceEdges, splitTraceEdges]
  | cons e es ih =>
    obtain ⟨a,b⟩ := e
    simp only [evalTraceEdges, List.map_cons, List.prod_cons] at ih ⊢
    rw [ih]
    by_cases ha : a = i
    · simp [splitTraceEdges, ha, mul_assoc]
    · by_cases hb : b = i
      · simp [splitTraceEdges, ha, hb, traceGram, traceDot_comm (v a) (v i), mul_assoc]
      · simp [splitTraceEdges, ha, hb, mul_left_comm]

private theorem farTraceEdges_independent (i : ℕ) (es : List (ℕ × ℕ))
    (v : ℕ → Fin 4 → ℂ) (a : Fin 4 → ℂ) :
    evalTraceEdges (traceGram (Function.update v i a)) (splitTraceEdges i es).2 =
      evalTraceEdges (traceGram v) (splitTraceEdges i es).2 := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨j,k⟩ := e
    by_cases hj : j = i
    · simpa only [splitTraceEdges, hj, ite_true] using ih
    · by_cases hk : k = i
      · simpa only [splitTraceEdges, hj, hk, ite_true, ite_false] using ih
      · simp only [splitTraceEdges, hj, hk, ite_false, evalTraceEdges, List.map_cons,
          List.prod_cons, traceGram] at ih ⊢
        rw [ih, Function.update_of_ne hj, Function.update_of_ne hk]

/-- Eliminating an index preserves its metric-weighted basis sum. -/
theorem eliminateTraceIndex_sound (i : ℕ) (edges : List (ℕ × ℕ))
    (v : ℕ → Fin 4 → ℂ) {c : ℤ} {out : List (ℕ × ℕ)}
    (h : eliminateTraceIndex i edges = some (c, out)) :
    ∑ μ, traceIndexSign μ *
      evalTraceEdges (traceGram (Function.update v i (traceIndexVector μ))) edges =
        (c : ℂ) * evalTraceEdges (traceGram v) out := by
  have split (μ : Fin 4) :=
    splitTraceEdges_product i edges (Function.update v i (traceIndexVector μ))
  simp only [eliminateTraceIndex] at h
  rcases hs : splitTraceEdges i edges with ⟨near, far⟩
  simp only [hs] at h split
  simp_rw [split]
  have hfar (μ : Fin 4) :
      evalTraceEdges (traceGram (Function.update v i (traceIndexVector μ))) far =
        evalTraceEdges (traceGram v) far := by
    simpa only [hs] using farTraceEdges_independent i edges v (traceIndexVector μ)
  simp_rw [hfar, ← mul_assoc, ← Finset.sum_mul]
  rcases near with _ | ⟨j, _ | ⟨k, _ | ⟨x, xs⟩⟩⟩
  · simp at h
  · by_cases hj : j = i
    · subst j
      simp only [ite_true, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, traceGram,
        Function.update_self, contract_self_factor, Int.cast_ofNat]
    · simp [hj] at h
  · change (if j ≠ i ∧ k ≠ i then some (1, (j, k) :: far) else none) = some (c, out)
      at h
    by_cases hjk : j ≠ i ∧ k ≠ i
    · rw [ite_eq_left hjk, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, traceGram,
        Function.update_self, Function.update_of_ne hjk.1, Function.update_of_ne hjk.2,
        contract_distinct_factors, evalTraceEdges, Int.cast_one, one_mul]
    · simp [hjk] at h
  · simp at h

end QED.Algebra.DiracTrace

end
