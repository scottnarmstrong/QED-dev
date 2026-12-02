/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.DiracTracePairing
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Data.List.InsertIdx
import Mathlib.Tactic.Ring

/-! # Trace expansion for words with unit-mass numerator factors -/

public section

namespace QED.Algebra.DiracTrace

/-- A slash word used in the expansion of a product of propagator numerators. -/
inductive TraceFactor (ι : Type*)
  | slash (i : ι)
  | unitAddSlash (c : ℤ) (i : ι)

/-- Interpretation as a Dirac matrix. -/
@[expose] noncomputable def traceFactorMatrix {ι : Type*} (v : ι → Fin 4 → ℂ) :
    TraceFactor ι → Matrix (Fin 4) (Fin 4) ℂ
  | .slash i => slashV (v i)
  | .unitAddSlash c i => 1 + (c : ℂ) • slashV (v i)

/-- Expand the choices of scalar and slash terms in the numerator factors. -/
@[expose] def expandTraceFactors {ι : Type*} : List (TraceFactor ι) → List (ℤ × List ι)
  | [] => [(1, [])]
  | .slash i :: w => (expandTraceFactors w).map fun t => (t.1, i :: t.2)
  | .unitAddSlash c i :: w => expandTraceFactors w ++
    (expandTraceFactors w).map fun t => (c * t.1, i :: t.2)

/-- The matrix product is the linear combination of slash words obtained
by choosing the identity or slash in each unit numerator. -/
theorem traceFactorMatrix_prod_eq_expansion {ι : Type*} (v : ι → Fin 4 → ℂ)
    (w : List (TraceFactor ι)) :
    (w.map (traceFactorMatrix v)).prod =
      ((expandTraceFactors w).map fun t => (t.1 : ℂ) • slashProd (t.2.map v)).sum := by
  induction w with
  | nil => simp [expandTraceFactors, slashProd]
  | cons a w ih =>
    cases a with
    | slash i =>
      simp only [List.map_cons, List.prod_cons, traceFactorMatrix, ih, expandTraceFactors,
        List.map_map]
      rw [← List.sum_map_mul_left]
      congr 1
      apply List.map_congr_left
      intro t _
      simp [slashProd]
    | unitAddSlash c i =>
      simp only [List.map_cons, List.prod_cons, traceFactorMatrix, ih, expandTraceFactors,
        add_mul, one_mul, List.map_append, List.sum_append, List.map_map, Matrix.smul_mul]
      congr 1
      rw [← List.sum_map_mul_left, List.smul_sum, List.map_map]
      congr 1
      apply List.map_congr_left
      intro t _
      simp [slashProd, smul_smul]

/-- Direct trace soundness for pairing lists with arbitrary atom indices. -/
theorem trace_slashProd_eq_tracePairings {ι : Type*} (v : ι → Fin 4 → ℂ) (w : List ι) :
    Matrix.trace (slashProd (w.map v)) =
      ((tracePairings w).map (evalTracePairing (fun i j => dotV (v i) (v j)))).sum := by
  induction w using tracePairings.induct with
  | case1 => simp [slashProd, tracePairings, evalTracePairing, evalTraceEdges]
  | case2 i w ih =>
    rw [List.map_cons, trace_slashProd_cons, tracePairings, List.map_flatten, List.sum_flatten,
      List.map_map, List.map_ofFn, List.sum_ofFn, ← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun k _ => k.cast (List.length_map v)) ?_ ?_ ?_ ?_
    · simp
    · intro k _ j _ h
      exact Fin.ext (congrArg (fun x : Fin w.length => x.val) h)
    · intro k _
      exact ⟨k.cast (List.length_map v).symm, Finset.mem_univ _, Fin.ext rfl⟩
    · intro k _
      have hk := ih (k.cast (List.length_map v))
      simp only [Fin.val_cast] at hk ⊢
      rw [List.eraseIdx_map, hk]
      simp only [Function.comp_apply, Fin.val_cast]
      -- Pull out the coefficient and the new Gram factor.
      have key (l : List (TracePairing ι)) :
          ((l.map (fun t => (-((-1 : ℤ) ^ k.val) * t.1, (i, w.get
            (k.cast (List.length_map v))) :: t.2))).map
            (evalTracePairing (fun a b => dotV (v a) (v b)))).sum =
          -((-1 : ℂ) ^ k.val * dotV (v i) (v (w.get (k.cast (List.length_map v))))) *
            (l.map (evalTracePairing (fun a b => dotV (v a) (v b)))).sum := by
        induction l with
        | nil => simp
        | cons a l ih =>
          simp only [List.map_cons, List.sum_cons, ih, evalTracePairing, evalTraceEdges,
            List.prod_cons, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
          ring
      rw [key (tracePairings (w.eraseIdx k)), List.get_eq_getElem]
      simp [List.get_eq_getElem, mul_assoc]

/-- Flatten the pairing expansions of the slash words, carrying their
integer coefficients into the pairing weights. -/
@[expose] def traceFactorPairings {ι : Type*} (w : List (TraceFactor ι)) : List (TracePairing ι) :=
  (expandTraceFactors w).flatMap fun t =>
    (tracePairings t.2).map fun e => (t.1 * e.1, e.2)

/-- The pairing expansion of a product of numerator factors is its trace. -/
theorem traceFactorProduct_eq_pairings {ι : Type*} (v : ι → Fin 4 → ℂ)
    (w : List (TraceFactor ι)) :
    Matrix.trace ((w.map (traceFactorMatrix v)).prod) =
      ((traceFactorPairings w).map (evalTracePairing (fun i j => dotV (v i) (v j)))).sum := by
  rw [traceFactorMatrix_prod_eq_expansion, traceFactorPairings]
  induction expandTraceFactors w with
  | nil => simp
  | cons t l ih =>
    simp only [List.map_cons, List.sum_cons, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
      trace_slashProd_eq_tracePairings, List.flatMap_cons, List.map_append, List.sum_append]
    rw [ih]
    congr 1
    rw [← List.sum_map_mul_left]
    rw [List.map_map]
    congr 1
    apply List.map_congr_left
    intro e _
    simp [evalTracePairing, mul_assoc]

end QED.Algebra.DiracTrace

end
