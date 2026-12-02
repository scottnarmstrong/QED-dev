/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDTraceCov123Identity
public import QED.ThreeLoopD.SetDTraceCovReverse
public import QED.ThreeLoopD.SetDTraceCov132Labels3
public import QED.ThreeLoopD.SetDTraceCov213Labels2
public import QED.ThreeLoopD.SetDTraceCov213Labels3
import Mathlib.Tactic.Ring

/-! # Evaluation of the three remaining representatives under trace reversal -/

public section

namespace QED.ThreeLoopD.SetDTrace

open QED.Algebra.DiracTrace QED.Algebra.IBPCert

private theorem representative_open_split32 :
    (List.ofFn fun b : Fin 6 => (sdTraceOpen123Data.drop (b.val * 32)).take 32).flatten =
      sdTraceOpen123Data := by decide +kernel

private theorem representative_open_split12 :
    (List.ofFn fun b : Fin 14 => (sdTraceOpen123Data.drop (b.val * 12)).take 12).flatten =
      sdTraceOpen123Data := by decide +kernel

private theorem representative_gamma (v : Fin 4) :
    slashV (traceIndexVector v) = Dirac.gamma v :=
  (gamma_eq_slashV v).symm

private theorem representative_slash_add (v w : Fin 4 → ℂ) :
    slashV (v + w) = slashV v + slashV w := by
  simp [slashV, Pi.add_apply, mul_add, add_smul, Finset.sum_add_distrib]

private theorem representative132_3_word (k₁ k₂ L : Fin 4 → ℂ)
    (a : Fin 3 → Fin 4) (u ρ : Fin 4) :
    sdTraceFactorTrace (sdTraceVectors k₁ k₂ L a u ρ) (sdTraceClosedFactors 1 3) =
      sdTraceClosed 1 3 k₁ k₂ L a u ρ := by
  simp [sdTraceFactorTrace, sdTraceClosedFactors, sdTraceClosed, sdTraceRouteSignInt,
    sdTraceRouteSign, sdTraceLoopOrder, sdTracePhotonOrder, sdTraceVectors, traceFactorMatrix,
    sdCanonicalLoop, sdUnitNumerator, representative_gamma, representative_slash_add,
    sdTraceSlash_neg, Matrix.mul_assoc, sub_eq_add_neg, add_comm, add_left_comm]

private theorem representative132_3_raw :
    ∀ t ∈ traceFactorPairings (sdTraceClosedFactors 1 3),
      ∀ e ∈ t.2, e.1 < 11 ∧ e.2 < 11 := by decide +kernel

private theorem representative132_3_codes :
    ∀ a ∈ sdTraceClosed132Data3, ∀ x ∈ a.1, x.toNat < 121 := by decide +kernel

private theorem representative132_3_gram :
    (List.ofFn fun b : Fin 14 => sdTraceGram132Data3.getD b.val []) =
      sdTraceGram132Data3 := by decide +kernel

private theorem representative132_3_support :
    ∀ t ∈ sdTraceGram132Collapsed3, t.1.length ≤ 4 ∧
      ∀ e ∈ sdTraceDecodeEdges t.1, e.1 < 6 ∧ e.2 < 6 := by decide +kernel

private theorem representative132_3_split :
    (List.ofFn fun b : Fin 11 => (sdTraceGram132Collapsed3.drop (b.val * 12)).take 12).flatten =
      sdTraceGram132Collapsed3 := by decide +kernel

private theorem representative132_3_labels :
    (List.ofFn fun b : Fin 11 => sdTraceLabel132Data3.getD b.val []) =
      sdTraceLabel132Data3 := by decide +kernel

/-- Slot 3 of ordering 132 evaluates by its checked label table. -/
theorem sdTraceRepresentative132_3_eval (k₁ k₂ L : Fin 4 → ℂ)
    (hD : ∀ i, sdTraceDen k₁ k₂ L i ≠ 0) :
    sdTraceInsertion 1 3 k₁ k₂ L sdCovRestWeight *
      sdTraceEvalLabel (sdTraceDen k₁ k₂ L) (sdTraceInsertionLabel 1 3) =
      (1 / 768 : ℂ) * LinComb.eval (sdTraceEvalLabel (sdTraceDen k₁ k₂ L)) 0
        (LinComb.sumTree 14 sdTraceLabel132Data3) := by
  have H := sdTraceInsertion_eval_gram 1 3 k₁ k₂ L 14 12 _ _
    (sdTraceInsertion_eq_basisSum 1 3 k₁ k₂ L (representative132_3_word k₁ k₂ L))
    sdTraceClosedPairings_eq_data132_3 representative132_3_raw representative132_3_codes
    representative_open_split12 representative132_3_gram sdTraceContractedBlock_eq_gram132_3
  have E := sdTraceLabelSlot_eval 1 3 11 _ _ k₁ k₂ L hD
    representative132_3_support representative132_3_split representative132_3_labels
    sdTraceLabelBlockFast_eq_label132_3
  rw [sdTraceGram132Collapsed_eq_3] at H
  rw [H, E]
  ring

private theorem representative213_2_word (k₁ k₂ L : Fin 4 → ℂ)
    (a : Fin 3 → Fin 4) (u ρ : Fin 4) :
    sdTraceFactorTrace (sdTraceVectors k₁ k₂ L a u ρ) (sdTraceClosedFactors 2 2) =
      sdTraceClosed 2 2 k₁ k₂ L a u ρ := by
  simp [sdTraceFactorTrace, sdTraceClosedFactors, sdTraceClosed, sdTraceRouteSignInt,
    sdTraceRouteSign, sdTraceLoopOrder, sdTracePhotonOrder, sdTraceVectors, traceFactorMatrix,
    sdCanonicalLoop, sdUnitNumerator, representative_gamma, representative_slash_add,
    sdTraceSlash_neg, Matrix.mul_assoc, sub_eq_add_neg, add_comm, add_left_comm]

private theorem representative213_2_raw :
    ∀ t ∈ traceFactorPairings (sdTraceClosedFactors 2 2),
      ∀ e ∈ t.2, e.1 < 11 ∧ e.2 < 11 := by decide +kernel

private theorem representative213_2_codes :
    ∀ a ∈ sdTraceClosed213Data2, ∀ x ∈ a.1, x.toNat < 121 := by decide +kernel

private theorem representative213_2_gram :
    (List.ofFn fun b : Fin 6 => sdTraceGram213Data2.getD b.val []) =
      sdTraceGram213Data2 := by decide +kernel

private theorem representative213_2_support :
    ∀ t ∈ sdTraceGram213Collapsed2, t.1.length ≤ 4 ∧
      ∀ e ∈ sdTraceDecodeEdges t.1, e.1 < 6 ∧ e.2 < 6 := by decide +kernel

private theorem representative213_2_split :
    (List.ofFn fun b : Fin 16 => (sdTraceGram213Collapsed2.drop (b.val * 12)).take 12).flatten =
      sdTraceGram213Collapsed2 := by decide +kernel

private theorem representative213_2_labels :
    (List.ofFn fun b : Fin 16 => sdTraceLabel213Data2.getD b.val []) =
      sdTraceLabel213Data2 := by decide +kernel

/-- Slot 2 of ordering 213 evaluates by its checked label table. -/
theorem sdTraceRepresentative213_2_eval (k₁ k₂ L : Fin 4 → ℂ)
    (hD : ∀ i, sdTraceDen k₁ k₂ L i ≠ 0) :
    sdTraceInsertion 2 2 k₁ k₂ L sdCovRestWeight *
      sdTraceEvalLabel (sdTraceDen k₁ k₂ L) (sdTraceInsertionLabel 2 2) =
      (1 / 768 : ℂ) * LinComb.eval (sdTraceEvalLabel (sdTraceDen k₁ k₂ L)) 0
        (LinComb.sumTree 14 sdTraceLabel213Data2) := by
  have H := sdTraceInsertion_eval_gram 2 2 k₁ k₂ L 6 32 _ _
    (sdTraceInsertion_eq_basisSum 2 2 k₁ k₂ L (representative213_2_word k₁ k₂ L))
    sdTraceClosedPairings_eq_data213_2 representative213_2_raw representative213_2_codes
    representative_open_split32 representative213_2_gram sdTraceContractedBlock_eq_gram213_2
  have E := sdTraceLabelSlot_eval 2 2 16 _ _ k₁ k₂ L hD
    representative213_2_support representative213_2_split representative213_2_labels
    sdTraceLabelBlockFast_eq_label213_2
  rw [sdTraceGram213Collapsed_eq_2] at H
  rw [H, E]
  ring

private theorem representative213_3_word (k₁ k₂ L : Fin 4 → ℂ)
    (a : Fin 3 → Fin 4) (u ρ : Fin 4) :
    sdTraceFactorTrace (sdTraceVectors k₁ k₂ L a u ρ) (sdTraceClosedFactors 2 3) =
      sdTraceClosed 2 3 k₁ k₂ L a u ρ := by
  simp [sdTraceFactorTrace, sdTraceClosedFactors, sdTraceClosed, sdTraceRouteSignInt,
    sdTraceRouteSign, sdTraceLoopOrder, sdTracePhotonOrder, sdTraceVectors, traceFactorMatrix,
    sdCanonicalLoop, sdUnitNumerator, representative_gamma, representative_slash_add,
    sdTraceSlash_neg, Matrix.mul_assoc, sub_eq_add_neg, add_comm, add_left_comm]

private theorem representative213_3_raw :
    ∀ t ∈ traceFactorPairings (sdTraceClosedFactors 2 3),
      ∀ e ∈ t.2, e.1 < 11 ∧ e.2 < 11 := by decide +kernel

private theorem representative213_3_codes :
    ∀ a ∈ sdTraceClosed213Data3, ∀ x ∈ a.1, x.toNat < 121 := by decide +kernel

private theorem representative213_3_gram :
    (List.ofFn fun b : Fin 14 => sdTraceGram213Data3.getD b.val []) =
      sdTraceGram213Data3 := by decide +kernel

private theorem representative213_3_support :
    ∀ t ∈ sdTraceGram213Collapsed3, t.1.length ≤ 4 ∧
      ∀ e ∈ sdTraceDecodeEdges t.1, e.1 < 6 ∧ e.2 < 6 := by decide +kernel

private theorem representative213_3_split :
    (List.ofFn fun b : Fin 11 => (sdTraceGram213Collapsed3.drop (b.val * 12)).take 12).flatten =
      sdTraceGram213Collapsed3 := by decide +kernel

private theorem representative213_3_labels :
    (List.ofFn fun b : Fin 11 => sdTraceLabel213Data3.getD b.val []) =
      sdTraceLabel213Data3 := by decide +kernel

/-- Slot 3 of ordering 213 evaluates by its checked label table. -/
theorem sdTraceRepresentative213_3_eval (k₁ k₂ L : Fin 4 → ℂ)
    (hD : ∀ i, sdTraceDen k₁ k₂ L i ≠ 0) :
    sdTraceInsertion 2 3 k₁ k₂ L sdCovRestWeight *
      sdTraceEvalLabel (sdTraceDen k₁ k₂ L) (sdTraceInsertionLabel 2 3) =
      (1 / 768 : ℂ) * LinComb.eval (sdTraceEvalLabel (sdTraceDen k₁ k₂ L)) 0
        (LinComb.sumTree 14 sdTraceLabel213Data3) := by
  have H := sdTraceInsertion_eval_gram 2 3 k₁ k₂ L 14 12 _ _
    (sdTraceInsertion_eq_basisSum 2 3 k₁ k₂ L (representative213_3_word k₁ k₂ L))
    sdTraceClosedPairings_eq_data213_3 representative213_3_raw representative213_3_codes
    representative_open_split12 representative213_3_gram sdTraceContractedBlock_eq_gram213_3
  have E := sdTraceLabelSlot_eval 2 3 11 _ _ k₁ k₂ L hD
    representative213_3_support representative213_3_split representative213_3_labels
    sdTraceLabelBlockFast_eq_label213_3
  rw [sdTraceGram213Collapsed_eq_3] at H
  rw [H, E]
  ring

end QED.ThreeLoopD.SetDTrace

end
