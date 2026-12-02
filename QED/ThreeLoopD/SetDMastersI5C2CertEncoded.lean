/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI5C2CertChunks
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Pairing

/-!
# Collection of encoded tensor tables

At the joins of the arithmetic certificate the word data are
already encoded. Collecting these tables needs only natural keys
and rational weights. Partitioning the keys bounds the comparisons.
-/

public section

open scoped BigOperators

namespace QED.ThreeLoopD

/-- Select the terms routed to a particular residue class of a code. -/
@[expose] def i5C2SelectBucket {α : Type} (n : ℕ) (key : α → ℕ) (i : ℕ)
    (L : List (ℚ × α)) : List (ℚ × α) :=
  L.filter (fun p => decide (key p.2 % n = i))

private theorem eval_selectBucket_cons {α : Type} (F : α → ℂ) (n : ℕ)
    (key : α → ℕ) (i : ℕ) (p : ℚ × α) (L : List (ℚ × α)) :
    i5C2EvalSum F (i5C2SelectBucket n key i (p :: L)) =
      (if key p.2 % n = i then (p.1 : ℂ) * F p.2 else 0) +
        i5C2EvalSum F (i5C2SelectBucket n key i L) := by
  by_cases h : key p.2 % n = i <;> simp [i5C2SelectBucket, i5C2EvalSum, h]

private theorem evalSum_eq_sum_buckets {α : Type} (F : α → ℂ) (n : ℕ) (hn : 0 < n)
    (key : α → ℕ) (L : List (ℚ × α)) :
    (∑ i ∈ Finset.range n, i5C2EvalSum F (i5C2SelectBucket n key i L)) =
      i5C2EvalSum F L := by
  induction L with
  | nil => simp [i5C2SelectBucket, i5C2EvalSum]
  | cons p L ih =>
    simp only [eval_selectBucket_cons, Finset.sum_add_distrib, ih]
    have hm : key p.2 % n ∈ Finset.range n := Finset.mem_range.mpr (Nat.mod_lt _ hn)
    rw [Finset.sum_ite_eq, ite_eq_left hm]
    rfl

/-- Encoded words with rational weights. -/
abbrev I5C2EncodedTensor := ℚ × ℕ × ℕ × ℕ

theorem i5C2DecodeTensorTable_append (L M : List I5C2EncodedTensor) :
    i5C2DecodeTensorTable (L ++ M) = i5C2DecodeTensorTable L ++ i5C2DecodeTensorTable M :=
  List.map_append

namespace I5C2EncodedTensor

/-- Code used to route encoded scalar, radial, and outer word indices. -/
@[expose] def key (p : ℕ × ℕ × ℕ) : ℕ :=
  Nat.pair p.1 (Nat.pair p.2.1 p.2.2)

/-- Normalize the rational difference between two encoded tables. -/
@[expose] def difference (L M : List I5C2EncodedTensor) : List I5C2EncodedTensor :=
  i5C2NormalizeBalanced 10 13 key (L ++ i5C2NegTerms M)

private noncomputable def value (ρ : ℂ) (s : ℝ) (p : ℕ × ℕ × ℕ) : ℂ :=
  ((i5C2DecodeScalars p.1).map (i5C2ScalePeriods ρ)).prod *
    scaleIterated (i5C2DecodeScale p.2.1) s * I5C2Pole.iterated s (i5C2DecodePoles p.2.2) 1

private theorem eval_decode (ρ : ℂ) (s : ℝ) (L : List I5C2EncodedTensor) :
    I5C2TensorTerm.eval ρ s (i5C2DecodeTensorTable L) = i5C2EvalSum (value ρ s) L := by
  simp only [I5C2TensorTerm.eval, i5C2DecodeTensorTable, i5C2EvalSum, List.map_map,
    Function.comp_def, I5C2TensorTerm.termValue, I5C2TensorTerm.coefficient, value, mul_assoc]

private theorem eq_evalSum_of_difference (ρ : ℂ) (s : ℝ) (L M : List I5C2EncodedTensor)
    (h : difference L M = []) :
    i5C2EvalSum (value ρ s) L = i5C2EvalSum (value ρ s) M := by
  have he := i5C2_evalSum_normalizeBalanced (value ρ s) 10 13 key (L ++ i5C2NegTerms M)
  change i5C2EvalSum (value ρ s) (difference L M) = _ at he
  rw [h, i5C2_evalSum_append, i5C2_evalSum_negTerms, ← sub_eq_add_neg] at he
  exact sub_eq_zero.mp he.symm

theorem eval_decode_eq (L M : List I5C2EncodedTensor) (h : difference L M = [])
    (ρ : ℂ) (s : ℝ) :
    I5C2TensorTerm.eval ρ s (i5C2DecodeTensorTable L) =
      I5C2TensorTerm.eval ρ s (i5C2DecodeTensorTable M) := by
  rw [eval_decode, eval_decode, eq_evalSum_of_difference ρ s L M h]

theorem eval_decode_eq_by_buckets (n : ℕ) (hn : 0 < n) (L M : List I5C2EncodedTensor)
    (h : ∀ i ∈ Finset.range n,
      difference (i5C2SelectBucket n key i L) (i5C2SelectBucket n key i M) = [])
    (ρ : ℂ) (s : ℝ) :
    I5C2TensorTerm.eval ρ s (i5C2DecodeTensorTable L) =
      I5C2TensorTerm.eval ρ s (i5C2DecodeTensorTable M) := by
  rw [eval_decode, eval_decode, ← evalSum_eq_sum_buckets _ n hn key L,
    ← evalSum_eq_sum_buckets _ n hn key M]
  exact Finset.sum_congr rfl fun i hi => eq_evalSum_of_difference ρ s _ _ (h i hi)

end I5C2EncodedTensor

end QED.ThreeLoopD
