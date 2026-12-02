/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.Dirac
public import Mathlib.LinearAlgebra.Matrix.Trace
import QED.Algebra.FormFactorIndependence
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Abel
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Module.BigOperators

/-! # Complex slash words and their four-dimensional trace recursion -/

public section

open Matrix

namespace QED.Algebra.DiracTrace

/-- Slash a complex contravariant vector using the mostly-plus metric. -/
@[expose] noncomputable def slashV (a : Fin 4 → ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  ∑ μ, (∑ ν, (Minkowski.metric μ ν : ℂ) * a ν) • Dirac.gamma μ

/-- The bilinear Minkowski product on complex four-vectors. -/
@[expose] noncomputable def dotV (a b : Fin 4 → ℂ) : ℂ :=
  ∑ μ, ∑ ν, (Minkowski.metric μ ν : ℂ) * a μ * b ν

/-- Multiply slashes from left to right in their list order. -/
@[expose] noncomputable def slashProd : List (Fin 4 → ℂ) → Matrix (Fin 4) (Fin 4) ℂ
  | [] => 1
  | a :: l => slashV a * slashProd l

private noncomputable def diagonalSign (μ : Fin 4) : ℂ := if μ = 0 then -1 else 1

private theorem metric_eq_diagonal (μ ν : Fin 4) :
    (Minkowski.metric μ ν : ℂ) = if μ = ν then diagonalSign μ else 0 := by
  rcases eq_or_ne μ ν with rfl | h
  · by_cases h₀ : μ = 0 <;>
    simp [Minkowski.metric, diagonalSign, h₀]
  · simp [Minkowski.metric, h]

private theorem diagonalSign_sq (μ : Fin 4) : diagonalSign μ * diagonalSign μ = 1 := by
  by_cases h : μ = 0 <;> simp [diagonalSign, h]

private theorem slashV_diagonal (a : Fin 4 → ℂ) :
    slashV a = ∑ μ, (diagonalSign μ * a μ) • Dirac.gamma μ := by
  unfold slashV
  simp only [metric_eq_diagonal, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private theorem dotV_diagonal (a b : Fin 4 → ℂ) :
    dotV a b = ∑ μ, diagonalSign μ * a μ * b μ := by
  unfold dotV
  simp only [metric_eq_diagonal, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- The Clifford relation for complex slashes. -/
theorem slashV_mul_slashV_add (a b : Fin 4 → ℂ) :
    slashV a * slashV b + slashV b * slashV a =
      (-2 * dotV a b) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  classical
  simp only [slashV_diagonal, dotV_diagonal, Finset.sum_mul, Finset.mul_sum,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [Finset.sum_comm (f := fun μ ν : Fin 4 =>
    (diagonalSign μ * b μ * (diagonalSign ν * a ν)) • (Dirac.gamma ν * Dirac.gamma μ))]
  simp only [← Finset.sum_add_distrib, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro μ _
  calc
    _ = ∑ ν, (diagonalSign μ * a μ * (diagonalSign ν * b ν)) •
        (Dirac.gamma μ * Dirac.gamma ν + Dirac.gamma ν * Dirac.gamma μ) := by
      apply Finset.sum_congr rfl
      intro ν _
      rw [smul_add, mul_comm (diagonalSign ν * b ν)]
    _ = _ := by
      simp only [Dirac.gamma_anticomm, Complex.ofReal_mul, Complex.ofReal_neg,
        Complex.ofReal_ofNat, metric_eq_diagonal, mul_ite, mul_zero, ite_smul, zero_smul,
        smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, smul_smul]
      congr 1
      linear_combination (-2 * diagonalSign μ * a μ * b μ) * diagonalSign_sq μ

/-- A basis gamma is the slash of the corresponding metric row. -/
theorem gamma_eq_slashV (μ : Fin 4) :
    Dirac.gamma μ = slashV (fun ν => (Minkowski.metric μ ν : ℂ)) := by
  rw [slashV_diagonal]
  simp only [metric_eq_diagonal, mul_ite, mul_zero, ite_smul, zero_smul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, diagonalSign_sq, one_smul]

private theorem slashProd_commute (a : Fin 4 → ℂ) (l : List (Fin 4 → ℂ)) :
    slashV a * slashProd l =
      (-1 : ℂ) ^ l.length • (slashProd l * slashV a) -
        ∑ k : Fin l.length, ((-1 : ℂ) ^ (k : ℕ) * (2 * dotV a (l.get k))) •
          slashProd (l.eraseIdx k) := by
  induction l with
  | nil => simp [slashProd]
  | cons b l ih =>
    have step : slashV a * slashV b = (-2 * dotV a b) • (1 : Matrix (Fin 4) (Fin 4) ℂ)
        - slashV b * slashV a := eq_sub_of_add_eq (slashV_mul_slashV_add a b)
    rw [slashProd, ← Matrix.mul_assoc, step, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_assoc, ih]
    simp only [List.length_cons, Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_mul,
      List.get_cons_zero, List.eraseIdx_cons_zero, Fin.val_succ,
      List.eraseIdx_cons_succ, slashProd, pow_succ, mul_neg, mul_one, neg_mul, neg_smul,
      Matrix.mul_sub, Matrix.mul_smul, Finset.mul_sum,
      Finset.sum_neg_distrib, Matrix.mul_assoc]
    have get_succ (k : Fin l.length) : (b :: l).get k.succ = l.get k := rfl
    simp only [get_succ]
    abel

private theorem chirality_slashProd (l : List (Fin 4 → ℂ)) :
    Matrix.diagonal ![(-1 : ℂ), -1, 1, 1] * slashProd l =
      (-1 : ℂ) ^ l.length • (slashProd l * Matrix.diagonal ![(-1 : ℂ), -1, 1, 1]) := by
  induction l with
  | nil => simp [slashProd]
  | cons a l ih =>
    have h : Matrix.diagonal ![(-1 : ℂ), -1, 1, 1] * slashV a =
        -(slashV a * Matrix.diagonal ![(-1 : ℂ), -1, 1, 1]) := by
      simp only [slashV, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
        Dirac.chirality_mul_gamma, smul_neg, Finset.sum_neg_distrib]
    simp only [slashProd, ← Matrix.mul_assoc, h, Matrix.neg_mul]
    rw [Matrix.mul_assoc, ih, Matrix.mul_smul, ← Matrix.mul_assoc]
    simp [pow_succ, neg_smul]

/-- Pair the first slash with each later slash, with alternating signs. -/
theorem trace_slashProd_cons (a : Fin 4 → ℂ) (l : List (Fin 4 → ℂ)) :
    Matrix.trace (slashProd (a :: l)) =
      -∑ k : Fin l.length, (-1 : ℂ) ^ (k : ℕ) * dotV a (l.get k) *
        Matrix.trace (slashProd (l.eraseIdx k)) := by
  have h := congrArg Matrix.trace (slashProd_commute a l)
  simp only [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul] at h
  rw [Matrix.trace_mul_comm (slashProd l) (slashV a)] at h
  have e : (∑ k : Fin l.length, (-1 : ℂ) ^ (k : ℕ) * (2 * dotV a (l.get k)) *
        Matrix.trace (slashProd (l.eraseIdx k))) =
      2 * ∑ k : Fin l.length, (-1 : ℂ) ^ (k : ℕ) * dotV a (l.get k) *
        Matrix.trace (slashProd (l.eraseIdx k)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [e] at h
  change Matrix.trace (slashV a * slashProd l) = _
  rcases Nat.even_or_odd l.length with he | ho
  · rw [he.neg_one_pow] at h
    have hz : Matrix.trace (slashV a * slashProd l) = 0 := by
      apply Dirac.trace_eq_zero_of_chirality_anticomm
      have hc := chirality_slashProd (a :: l)
      simpa only [slashProd, List.length_cons, pow_succ, he.neg_one_pow, one_mul,
        neg_one_smul] using hc
    linear_combination h / 2 + hz
  · rw [ho.neg_one_pow] at h
    linear_combination h / 2

end QED.Algebra.DiracTrace

end
