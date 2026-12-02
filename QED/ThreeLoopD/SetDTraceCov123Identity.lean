/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDTraceCov123Den
public import QED.ThreeLoopD.SetDTraceCov123GramEval
public import QED.ThreeLoopD.SetDTraceCov123Labels1
public import QED.ThreeLoopD.SetDTraceCov123Labels2
public import QED.ThreeLoopD.SetDTraceCov123Labels3
public import QED.ThreeLoopD.SetDTraceCovLabelPhysical
public import QED.ThreeLoopD.SetDTraceData123
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Tactic.LinearCombination

/-! # The complete coefficient identity for covariant ordering 123 -/

public section

namespace QED.ThreeLoopD.SetDTrace

open QED.Algebra.IBPCert

/-- All dimension-four PD1 data for ordering 123, in family label order. -/
@[expose] def sdTracePD1Coeffs123 : LinComb :=
  LinComb.sumTree 14 ((List.range 10).map pd1Four123)

private theorem label_sum123_check :
    LinComb.sumTree 14 [LinComb.sumTree 14 sdTraceLabel123Data1,
      LinComb.sumTree 14 sdTraceLabel123Data2, LinComb.sumTree 14 sdTraceLabel123Data3] =
        LinComb.smul [16] sdTracePD1Coeffs123 := by
  decide +kernel

/-- Evaluate a packed label table by its checked Gram blocks. -/
theorem sdTraceLabelSlot_eval (σ : Fin 6) (j : Fin 4) (n : ℕ) (g : LinComb) (labels : List LinComb)
    (k₁ k₂ L : Fin 4 → ℂ) (hD : ∀ i, sdTraceDen k₁ k₂ L i ≠ 0)
    (hBound : ∀ t ∈ g, t.1.length ≤ 4 ∧
      ∀ e ∈ sdTraceDecodeEdges t.1, e.1 < 6 ∧ e.2 < 6)
    (hG : (List.ofFn fun b : Fin n => (g.drop (b.val * 12)).take 12).flatten = g)
    (hL : (List.ofFn fun b : Fin n => labels.getD b.val []) = labels)
    (hstep : ∀ b : Fin n, sdTraceLabelBlockFast σ j ((g.drop (b.val * 12)).take 12) =
      labels.getD b.val []) :
    LinComb.eval (sdTraceEvalLabel (sdTraceDen k₁ k₂ L)) 0 (LinComb.sumTree 14 labels) =
      16 * sdTraceEvalLabel (sdTraceDen k₁ k₂ L) (sdTraceInsertionLabel σ j) *
        LinComb.eval (sdTraceEvalEdgeLabel (sdTraceMomentumValues k₁ k₂ L)) 0 g := by
  let J := sdTraceEvalEdgeLabel (sdTraceMomentumValues k₁ k₂ L)
  rw [LinComb.eval_sumTree, ← hL, List.map_ofFn, List.sum_ofFn, ← hG]
  have eval_flatten (ls : List LinComb) :
      LinComb.eval J 0 ls.flatten = (ls.map (LinComb.eval J 0)).sum := by
    induction ls with
    | nil => rfl
    | cons l ls ih =>
      have append_eval (a b : LinComb) :
          LinComb.eval J 0 (a ++ b) = LinComb.eval J 0 a + LinComb.eval J 0 b := by
        induction a with
        | nil => simp
        | cons a l ih => simp only [List.cons_append, LinComb.eval_cons, ih, add_assoc]
      simp only [List.flatten_cons, append_eval, ih, List.map_cons, List.sum_cons]
  change _ = _ * LinComb.eval J 0 (List.ofFn fun (b : Fin n) => _).flatten
  rw [eval_flatten, List.map_ofFn, List.sum_ofFn, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  simp only [Function.comp_apply]
  rw [← hstep b, sdTraceLabelBlockFast_eq]
  exact sdTraceLabelBlock_physical σ j k₁ k₂ L hD _
    (fun t ht => hBound t (List.mem_of_mem_drop (List.mem_of_mem_take ht)))

private theorem slot1_support :
    ∀ t ∈ sdTraceGram123Collapsed1, t.1.length ≤ 4 ∧
      ∀ e ∈ sdTraceDecodeEdges t.1, e.1 < 6 ∧ e.2 < 6 := by decide +kernel
private theorem slot2_support :
    ∀ t ∈ sdTraceGram123Collapsed2, t.1.length ≤ 4 ∧
      ∀ e ∈ sdTraceDecodeEdges t.1, e.1 < 6 ∧ e.2 < 6 := by decide +kernel
private theorem slot3_support :
    ∀ t ∈ sdTraceGram123Collapsed3, t.1.length ≤ 4 ∧
      ∀ e ∈ sdTraceDecodeEdges t.1, e.1 < 6 ∧ e.2 < 6 := by decide +kernel

private theorem slot1_split :
    (List.ofFn fun b : Fin 17 => (sdTraceGram123Collapsed1.drop (b.val * 12)).take 12).flatten =
      sdTraceGram123Collapsed1 := by decide +kernel
private theorem slot2_split :
    (List.ofFn fun b : Fin 17 => (sdTraceGram123Collapsed2.drop (b.val * 12)).take 12).flatten =
      sdTraceGram123Collapsed2 := by decide +kernel
private theorem slot3_split :
    (List.ofFn fun b : Fin 11 => (sdTraceGram123Collapsed3.drop (b.val * 12)).take 12).flatten =
      sdTraceGram123Collapsed3 := by decide +kernel

private theorem slot1_labels :
    (List.ofFn fun b : Fin 17 => sdTraceLabel123Data1.getD b.val []) =
      sdTraceLabel123Data1 := by decide +kernel
private theorem slot2_labels :
    (List.ofFn fun b : Fin 17 => sdTraceLabel123Data2.getD b.val []) =
      sdTraceLabel123Data2 := by decide +kernel
private theorem slot3_labels :
    (List.ofFn fun b : Fin 11 => sdTraceLabel123Data3.getD b.val []) =
      sdTraceLabel123Data3 := by decide +kernel

/-- On the regular locus, the ordering 123 transverse model numerator divided
by its denominator is the dimension-four PD1 label combination divided by 48. -/
theorem sdCov123_eq_pd1 (k₁ k₂ L : Fin 4 → ℂ)
    (hD : ∀ i, sdTraceDen k₁ k₂ L i ≠ 0) :
    sdCovNumerator 0 k₁ k₂ L / sdCovDenominator 0 k₁ k₂ L =
      (1 / 48 : ℂ) * LinComb.eval (sdTraceEvalLabel (sdTraceDen k₁ k₂ L)) 0
        sdTracePD1Coeffs123 := by
  have E1 := sdTraceLabelSlot_eval 0 1 17 _ _ k₁ k₂ L hD slot1_support slot1_split slot1_labels
    sdTraceLabelBlockFast_eq_label123_1
  have E2 := sdTraceLabelSlot_eval 0 2 17 _ _ k₁ k₂ L hD slot2_support slot2_split slot2_labels
    sdTraceLabelBlockFast_eq_label123_2
  have E3 := sdTraceLabelSlot_eval 0 3 11 _ _ k₁ k₂ L hD slot3_support slot3_split slot3_labels
    sdTraceLabelBlockFast_eq_label123_3
  have E := congrArg (LinComb.eval (sdTraceEvalLabel (sdTraceDen k₁ k₂ L)) 0) label_sum123_check
  rw [LinComb.eval_sumTree, LinComb.eval_smul] at E
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Poly.eval_cons,
    Poly.eval_nil, mul_zero, Int.cast_ofNat] at E
  rw [E1, E2, E3] at E
  rw [sdCov123_eq_sum_insertions k₁ k₂ L hD]
  simp only [sdTraceActiveSlots, Matrix.cons_val_zero, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero, sdTraceInsertion_eval_gram123_1,
    sdTraceInsertion_eval_gram123_2, sdTraceInsertion_eval_gram123_3,
    sdTraceGram123Collapsed_eq_1, sdTraceGram123Collapsed_eq_2, sdTraceGram123Collapsed_eq_3]
  linear_combination E / 768

end QED.ThreeLoopD.SetDTrace

end
