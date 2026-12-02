/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDTraceCovBlockEval
public import QED.ThreeLoopD.SetDTraceCovWordEval
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-! # Distributing the metric basis sums over products of the two trace expansions -/

public section

namespace QED.ThreeLoopD.SetDTrace

open QED.Algebra.DiracTrace QED.Algebra.IBPCert

/-- Assign metric rows to the indices, with their metric weights. -/
@[expose] noncomputable def sdTraceBasisSum (F : (ℕ → Fin 4 → ℂ) → ℂ)
    (v : ℕ → Fin 4 → ℂ) : List ℕ → ℂ
  | [] => F v
  | i :: is => ∑ μ, traceIndexSign μ *
    sdTraceBasisSum F (Function.update v i (traceIndexVector μ)) is

private theorem basis_sum_zero (v : ℕ → Fin 4 → ℂ) (is : List ℕ) :
    sdTraceBasisSum (fun _ => 0) v is = 0 := by
  induction is generalizing v with
  | nil => rfl
  | cons i is ih => simp [sdTraceBasisSum, ih]

private theorem basis_sum_add (F G : (ℕ → Fin 4 → ℂ) → ℂ)
    (v : ℕ → Fin 4 → ℂ) (is : List ℕ) :
    sdTraceBasisSum (fun v => F v + G v) v is =
      sdTraceBasisSum F v is + sdTraceBasisSum G v is := by
  induction is generalizing v with
  | nil => rfl
  | cons i is ih => simp [sdTraceBasisSum, ih, mul_add, Finset.sum_add_distrib]

private theorem basis_sum_const_mul (F : (ℕ → Fin 4 → ℂ) → ℂ) (c : ℂ)
    (v : ℕ → Fin 4 → ℂ) (is : List ℕ) :
    sdTraceBasisSum (fun v => c * F v) v is = c * sdTraceBasisSum F v is := by
  induction is generalizing v with
  | nil => rfl
  | cons i is ih =>
    simp only [sdTraceBasisSum, ih, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

private theorem basis_sum_edges (es : List (ℕ × ℕ)) (v : ℕ → Fin 4 → ℂ) (is : List ℕ) :
    sdTraceBasisSum (fun v => evalTraceEdges (traceGram v) es) v is =
      evalTraceContractions v is es := by
  induction is generalizing v with
  | nil => rfl
  | cons i is ih => simp [sdTraceBasisSum, evalTraceContractions, ih]

private theorem trace_eval_edgeLabel_append (v : ℕ → Fin 4 → ℂ) (l r : List ℤ) :
    sdTraceEvalEdgeLabel v (l ++ r) = sdTraceEvalEdgeLabel v l * sdTraceEvalEdgeLabel v r := by
  simp [sdTraceEvalEdgeLabel, evalTraceEdges, sdTraceDecodeEdges, List.map_append,
    List.prod_append]

private theorem basis_sum_one_pair (v : ℕ → Fin 4 → ℂ) (a b : List ℤ × Poly) :
    sdTraceBasisSum (fun w => (Poly.eval 0 a.2 * sdTraceEvalEdgeLabel w a.1) *
      (Poly.eval 0 b.2 * sdTraceEvalEdgeLabel w b.1)) v [6, 7, 8, 9, 10] =
      sdTraceEvalProduct v a b := by
  have h (w : ℕ → Fin 4 → ℂ) :
      (Poly.eval 0 a.2 * sdTraceEvalEdgeLabel w a.1) *
        (Poly.eval 0 b.2 * sdTraceEvalEdgeLabel w b.1) =
      (Poly.eval 0 a.2 * Poly.eval 0 b.2) * sdTraceEvalEdgeLabel w (a.1 ++ b.1) := by
    rw [trace_eval_edgeLabel_append]
    ring
  conv_lhs =>
    arg 1
    ext w
    rw [h w]
  simp only [basis_sum_const_mul, sdTraceEvalEdgeLabel, basis_sum_edges, sdTraceEvalProduct]

private theorem basis_sum_row (v : ℕ → Fin 4 → ℂ) (a : List ℤ × Poly) (r : LinComb) :
    sdTraceBasisSum (fun w => (Poly.eval 0 a.2 * sdTraceEvalEdgeLabel w a.1) *
      LinComb.eval (sdTraceEvalEdgeLabel w) 0 r) v [6, 7, 8, 9, 10] =
      (r.map (sdTraceEvalProduct v a)).sum := by
  induction r with
  | nil => simp only [LinComb.eval_nil, mul_zero, basis_sum_zero, List.map_nil, List.sum_nil]
  | cons b r ih =>
    simp only [LinComb.eval_cons, mul_add, basis_sum_add, basis_sum_one_pair, ih,
      List.map_cons, List.sum_cons]

/-- Metric contraction commutes with the finite expansion into pairing products. -/
theorem sdTraceBasisSum_pairings (v : ℕ → Fin 4 → ℂ) (l r : LinComb) :
    sdTraceBasisSum (fun w => LinComb.eval (sdTraceEvalEdgeLabel w) 0 l *
      LinComb.eval (sdTraceEvalEdgeLabel w) 0 r) v [6, 7, 8, 9, 10] =
      (l.map fun a => (r.map (sdTraceEvalProduct v a)).sum).sum := by
  induction l with
  | nil => simp only [LinComb.eval_nil, zero_mul, basis_sum_zero, List.map_nil, List.sum_nil]
  | cons a l ih =>
    simp only [LinComb.eval_cons, add_mul, basis_sum_add, basis_sum_row, ih,
      List.map_cons, List.sum_cons]

/-- The basis sum leaves these six momentum atoms fixed. -/
@[expose] noncomputable def sdTraceMomentumValues (k₁ k₂ L : Fin 4 → ℂ) :
    ℕ → Fin 4 → ℂ :=
  sdTraceVectors k₁ k₂ L (fun _ => 0) 0 0

private theorem update_trace_momenta (k₁ k₂ L : Fin 4 → ℂ)
    (a₁ a₂ a₃ u ρ : Fin 4) :
    Function.update (Function.update (Function.update (Function.update
      (Function.update (sdTraceMomentumValues k₁ k₂ L) 6 (traceIndexVector a₁))
        7 (traceIndexVector a₂)) 8 (traceIndexVector a₃)) 9 (traceIndexVector ρ))
        10 (traceIndexVector u) =
      sdTraceVectors k₁ k₂ L ![a₁, a₂, a₃] u ρ := by
  funext n
  by_cases hn : n < 11
  · interval_cases n <;> simp [sdTraceVectors, sdTraceMomentumValues]
  · have hh : ∃ t, n = t + 11 := ⟨n - 11, by omega⟩
    obtain ⟨t, rfl⟩ := hh
    simp [sdTraceVectors, sdTraceMomentumValues]

/-- The basis sum with fixed momentum atoms is the physical contracted insertion. -/
theorem sdTraceInsertion_eq_basisSum (σ : Fin 6) (j : Fin 4) (k₁ k₂ L : Fin 4 → ℂ)
    (hclosed : ∀ a u ρ,
      sdTraceFactorTrace (sdTraceVectors k₁ k₂ L a u ρ) (sdTraceClosedFactors σ j) =
        sdTraceClosed σ j k₁ k₂ L a u ρ) :
    sdTraceInsertion σ j k₁ k₂ L sdCovRestWeight =
      (1 / 48 : ℂ) *
        sdTraceBasisSum (sdTraceWordProduct σ j) (sdTraceMomentumValues k₁ k₂ L)
          [6, 7, 8, 9, 10] := by
  rw [sdTraceInsertion_eq_wordProduct σ j k₁ k₂ L hclosed]
  simp only [sdTraceBasisSum, update_trace_momenta]
  congr 1
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a₁ _
  apply Finset.sum_congr rfl
  intro a₂ _
  apply Finset.sum_congr rfl
  intro a₃ _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ρ _
  apply Finset.sum_congr rfl
  intro u _
  ring

/-- The basis sum gives the physical insertion of ordering 123. -/
theorem sdTraceInsertion_eq_basisSum123 (j : Fin 4) (k₁ k₂ L : Fin 4 → ℂ) :
    sdTraceInsertion 0 j k₁ k₂ L sdCovRestWeight =
      (1 / 48 : ℂ) *
        sdTraceBasisSum (sdTraceWordProduct 0 j) (sdTraceMomentumValues k₁ k₂ L)
          [6, 7, 8, 9, 10] :=
  sdTraceInsertion_eq_basisSum 0 j k₁ k₂ L
    (fun a u ρ => sdTraceClosedFactors_eval123 j k₁ k₂ L a u ρ)

end QED.ThreeLoopD.SetDTrace

end
