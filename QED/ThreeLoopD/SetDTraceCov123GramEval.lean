/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.DiracTraceBounds
public import QED.ThreeLoopD.SetDTraceCov123Gram1
public import QED.ThreeLoopD.SetDTraceCov123Gram2
public import QED.ThreeLoopD.SetDTraceCov123Gram3
public import QED.ThreeLoopD.SetDTraceCovBasisSum
public import QED.ThreeLoopD.SetDTraceCovWordSum
import Mathlib.Algebra.BigOperators.Fin

/-! # Evaluation of the three checked Gram tables in ordering 123 -/

public section

namespace QED.ThreeLoopD.SetDTrace

open QED.Algebra.DiracTrace QED.Algebra.IBPCert

private theorem rawOpen_bound_false :
    ∀ t ∈ traceFactorPairings (sdTraceOpenFactors false),
      ∀ e ∈ t.2, e.1 < 11 ∧ e.2 < 11 := by decide +kernel

private theorem rawOpen_bound_true :
    ∀ t ∈ traceFactorPairings (sdTraceOpenFactors true),
      ∀ e ∈ t.2, e.1 < 11 ∧ e.2 < 11 := by decide +kernel

private theorem closed_bound1 :
    ∀ t ∈ traceFactorPairings (sdTraceClosedFactors 0 1),
      ∀ e ∈ t.2, e.1 < 11 ∧ e.2 < 11 := by decide +kernel

private theorem closed_bound2 :
    ∀ t ∈ traceFactorPairings (sdTraceClosedFactors 0 2),
      ∀ e ∈ t.2, e.1 < 11 ∧ e.2 < 11 := by decide +kernel

private theorem closed_bound3 :
    ∀ t ∈ traceFactorPairings (sdTraceClosedFactors 0 3),
      ∀ e ∈ t.2, e.1 < 11 ∧ e.2 < 11 := by decide +kernel

private theorem open_codes :
    ∀ a ∈ sdTraceOpen123Data, ∀ x ∈ a.1, x.toNat < 121 := by decide +kernel

private theorem closed1_codes :
    ∀ a ∈ sdTraceClosed123Data1, ∀ x ∈ a.1, x.toNat < 121 := by decide +kernel

private theorem closed2_codes :
    ∀ a ∈ sdTraceClosed123Data2, ∀ x ∈ a.1, x.toNat < 121 := by decide +kernel

private theorem closed3_codes :
    ∀ a ∈ sdTraceClosed123Data3, ∀ x ∈ a.1, x.toNat < 121 := by decide +kernel

private theorem encoded_output_bound (a b : List ℤ × Poly)
    (ha : ∀ x ∈ a.1, x.toNat < 121) (hb : ∀ x ∈ b.1, x.toNat < 121)
    (c : ℤ) (es : List (ℕ × ℕ))
    (h : eliminateTraceIndices [10, 9, 8, 7, 6] (sdTraceDecodeEdges (a.1 ++ b.1)) =
      some (c, es)) :
    ∀ e ∈ es, e.1 < 11 ∧ e.2 < 11 := by
  apply eliminateTraceIndices_indexBound _ _ _ _ h
  intro e he
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
  have hx' := (List.mem_append.mp hx).elim (ha x) (hb x)
  exact ⟨by omega, Nat.mod_lt _ (by decide)⟩

private theorem open_split32 :
    (List.ofFn fun b : Fin 6 => (sdTraceOpen123Data.drop (b.val * 32)).take 32).flatten =
      sdTraceOpen123Data := by decide +kernel

private theorem open_split12 :
    (List.ofFn fun b : Fin 14 => (sdTraceOpen123Data.drop (b.val * 12)).take 12).flatten =
      sdTraceOpen123Data := by decide +kernel

private theorem gram_fold1 :
    (List.ofFn fun b : Fin 6 => sdTraceGram123Data1.getD b.val []) =
      sdTraceGram123Data1 := by decide +kernel

private theorem gram_fold2 :
    (List.ofFn fun b : Fin 6 => sdTraceGram123Data2.getD b.val []) =
      sdTraceGram123Data2 := by decide +kernel

private theorem gram_fold3 :
    (List.ofFn fun b : Fin 14 => sdTraceGram123Data3.getD b.val []) =
      sdTraceGram123Data3 := by decide +kernel

/-- Use a word interpretation and checked Gram blocks to evaluate a covariant insertion. -/
theorem sdTraceInsertion_eval_gram (σ : Fin 6) (j : Fin 4) (k₁ k₂ L : Fin 4 → ℂ) (n width : ℕ)
    (g : List LinComb) (closed : LinComb)
    (hframe : sdTraceInsertion σ j k₁ k₂ L sdCovRestWeight =
      (1 / 48 : ℂ) * sdTraceBasisSum (sdTraceWordProduct σ j)
        (sdTraceMomentumValues k₁ k₂ L) [6, 7, 8, 9, 10])
    (hclosed : sdTraceClosedPairings σ j = closed)
    (hraw : ∀ t ∈ traceFactorPairings (sdTraceClosedFactors σ j),
      ∀ e ∈ t.2, e.1 < 11 ∧ e.2 < 11)
    (hcode : ∀ a ∈ closed, ∀ x ∈ a.1, x.toNat < 121)
    (hs : (List.ofFn fun b : Fin n =>
      (sdTraceOpen123Data.drop (b.val * width)).take width).flatten =
      sdTraceOpen123Data)
    (hg : (List.ofFn fun b : Fin n => g.getD b.val []) = g)
    (hstep : ∀ b : Fin n, sdTraceContractedBlock
      ((sdTraceOpen123Data.drop (b.val * width)).take width) closed = some (g.getD b.val [])) :
    sdTraceInsertion σ j k₁ k₂ L sdCovRestWeight =
      (1 / 48 : ℂ) *
        LinComb.eval (sdTraceEvalEdgeLabel (sdTraceMomentumValues k₁ k₂ L)) 0
          (LinComb.sumTree 14 g) := by
  let v := sdTraceMomentumValues k₁ k₂ L
  rw [hframe]
  congr 1
  have he (w : ℕ → Fin 4 → ℂ) :
      sdTraceWordProduct σ j w = LinComb.eval (sdTraceEvalEdgeLabel w) 0 sdTraceOpen123Data *
        LinComb.eval (sdTraceEvalEdgeLabel w) 0 closed := by
    rw [← hclosed, ← sdTraceOpenPairings_eq_data123, sdTraceOpenPairings_eval w
      rawOpen_bound_false rawOpen_bound_true, sdTraceClosedPairings_eval w σ j hraw,
      sdTraceWordProduct, mul_comm]
  rw [show sdTraceWordProduct σ j = _ from funext he, sdTraceBasisSum_pairings,
    LinComb.eval_sumTree, ← hg, List.map_ofFn, List.sum_ofFn]
  let f := fun a => (closed.map (sdTraceEvalProduct v a)).sum
  change (sdTraceOpen123Data.map f).sum = _
  rw [← hs, List.map_flatten, List.sum_flatten, List.map_map, List.map_ofFn, List.sum_ofFn]
  apply Finset.sum_congr rfl
  intro b _
  symm
  apply sdTraceContractedBlock_eval _ _ _ _ (hstep b)
  intro a ha r hr c es ht
  have ha' : a ∈ sdTraceOpen123Data :=
    List.mem_of_mem_drop (List.mem_of_mem_take ha)
  exact encoded_output_bound a r (open_codes a ha') (hcode r hr) c es ht

/-- Slot 1 of ordering 123 is evaluated by its checked Gram table. -/
theorem sdTraceInsertion_eval_gram123_1 (k₁ k₂ L : Fin 4 → ℂ) :
    sdTraceInsertion 0 1 k₁ k₂ L sdCovRestWeight =
      (1 / 48 : ℂ) * LinComb.eval (sdTraceEvalEdgeLabel (sdTraceMomentumValues k₁ k₂ L)) 0
        (LinComb.sumTree 14 sdTraceGram123Data1) :=
  sdTraceInsertion_eval_gram 0 1 k₁ k₂ L 6 32 _ _ (sdTraceInsertion_eq_basisSum123 1 k₁ k₂ L)
    sdTraceClosedPairings_eq_data123_1
    closed_bound1 closed1_codes open_split32 gram_fold1 sdTraceContractedBlock_eq_gram123_1

/-- Slot 2 of ordering 123 is evaluated by its checked Gram table. -/
theorem sdTraceInsertion_eval_gram123_2 (k₁ k₂ L : Fin 4 → ℂ) :
    sdTraceInsertion 0 2 k₁ k₂ L sdCovRestWeight =
      (1 / 48 : ℂ) * LinComb.eval (sdTraceEvalEdgeLabel (sdTraceMomentumValues k₁ k₂ L)) 0
        (LinComb.sumTree 14 sdTraceGram123Data2) :=
  sdTraceInsertion_eval_gram 0 2 k₁ k₂ L 6 32 _ _ (sdTraceInsertion_eq_basisSum123 2 k₁ k₂ L)
    sdTraceClosedPairings_eq_data123_2
    closed_bound2 closed2_codes open_split32 gram_fold2 sdTraceContractedBlock_eq_gram123_2

/-- Slot 3 of ordering 123 is evaluated by its checked Gram table. -/
theorem sdTraceInsertion_eval_gram123_3 (k₁ k₂ L : Fin 4 → ℂ) :
    sdTraceInsertion 0 3 k₁ k₂ L sdCovRestWeight =
      (1 / 48 : ℂ) * LinComb.eval (sdTraceEvalEdgeLabel (sdTraceMomentumValues k₁ k₂ L)) 0
        (LinComb.sumTree 14 sdTraceGram123Data3) :=
  sdTraceInsertion_eval_gram 0 3 k₁ k₂ L 14 12 _ _ (sdTraceInsertion_eq_basisSum123 3 k₁ k₂ L)
    sdTraceClosedPairings_eq_data123_3
    closed_bound3 closed3_codes open_split12 gram_fold3 sdTraceContractedBlock_eq_gram123_3

end QED.ThreeLoopD.SetDTrace

end
