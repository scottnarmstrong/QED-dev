/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.DiracTraceContract
import Mathlib.Tactic.Ring

/-! # Iterated metric contractions of a product of Gram entries -/

public section

namespace QED.Algebra.DiracTrace

/-- Eliminate a list of indices, ordered from innermost to outermost sum. -/
@[expose] def eliminateTraceIndices :
    List ℕ → List (ℕ × ℕ) → Option (TracePairing ℕ)
  | [], es => some (1, es)
  | i :: is, es => do
    let (a, es') ← eliminateTraceIndex i es
    let (b, es'') ← eliminateTraceIndices is es'
    some (a * b, es'')

/-- The nested metric contractions with the given indices ordered outside in. -/
@[expose] noncomputable def evalTraceContractions (v : ℕ → Fin 4 → ℂ) :
    List ℕ → List (ℕ × ℕ) → ℂ
  | [], es => evalTraceEdges (traceGram v) es
  | i :: is, es =>
    ∑ μ, traceIndexSign μ * evalTraceContractions (Function.update v i (traceIndexVector μ)) is es

private theorem evalTraceContractions_append (v : ℕ → Fin 4 → ℂ) (i : ℕ)
    (is : List ℕ) (es : List (ℕ × ℕ)) (c : ℤ) (out : List (ℕ × ℕ))
    (h : eliminateTraceIndex i es = some (c, out)) :
    evalTraceContractions v (is ++ [i]) es = (c : ℂ) * evalTraceContractions v is out := by
  induction is generalizing v with
  | nil =>
    simp only [List.nil_append, evalTraceContractions]
    exact eliminateTraceIndex_sound i es v h
  | cons j is ih =>
    simp only [List.cons_append, evalTraceContractions, ih]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

/-- Iterating the local contractions agrees with evaluating the nested sums. -/
theorem eliminateTraceIndices_sound (is : List ℕ) (es : List (ℕ × ℕ))
    (v : ℕ → Fin 4 → ℂ) {t : TracePairing ℕ}
    (h : eliminateTraceIndices is es = some t) :
    evalTraceContractions v is.reverse es = evalTracePairing (traceGram v) t := by
  induction is generalizing es t with
  | nil =>
    simp only [eliminateTraceIndices, Option.some.injEq] at h
    subst t
    simp [evalTraceContractions, evalTracePairing]
  | cons i is ih =>
    cases he : eliminateTraceIndex i es with
    | none => simp [eliminateTraceIndices, he] at h
    | some a =>
      obtain ⟨c, out⟩ := a
      cases hd : eliminateTraceIndices is out with
      | none => simp [eliminateTraceIndices, he, hd] at h
      | some b =>
        obtain ⟨d, out'⟩ := b
        unfold eliminateTraceIndices at h
        rw [he] at h
        change (do let (b, es) ← eliminateTraceIndices is out; some (c * b, es)) = some t at h
        rw [hd] at h
        change some (c * d, out') = some t at h
        simp only [Option.some.injEq] at h
        subst t
        rw [List.reverse_cons, evalTraceContractions_append v i is.reverse es c out he,
          ih out hd]
        simp [evalTracePairing, mul_assoc]

end QED.Algebra.DiracTrace

end
