/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.DiracTrace
public import QED.ThreeLoopD.SetDTraceCovNumerator
import QED.Algebra.FormFactorIndependence
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing

/-!
# Contraction of an index pair around a product of slashes

In four dimensions, `γ_μ S γ^μ = 2 Sᴿ` for a product `S` of an odd number of slashes, where `Sᴿ` is
the product in reverse order, and `γ_μ a S γ^μ = -2 (a Sᴿ + S a)` for a further slash `a`.
-/

public section

namespace QED.ThreeLoopE.SetETrace.Check

open QED.Dirac QED.Algebra.DiracTrace QED.ThreeLoopD.SetDTrace Matrix

/-- `Σ_μ g_{μμ} γ^μ M γ^μ`. -/
@[expose] noncomputable def contr (M : Matrix (Fin 4) (Fin 4) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  ∑ μ : Fin 4, sdTraceMetricSign μ • (gamma μ * M * gamma μ)

/-- The matrix that turns transposition into the reversal of products. -/
private noncomputable def revJ : Matrix (Fin 4) (Fin 4) ℂ := gamma 1 * gamma 3

private theorem revJ_eq : revJ = !![0, 1, 0, 0; -1, 0, 0, 0; 0, 0, 0, 1; 0, 0, -1, 0] := by
  unfold revJ
  ext i j; fin_cases i <;> fin_cases j <;> simp [gamma, Matrix.mul_apply, Fin.sum_univ_four]

private theorem revJ_sq : revJ * revJ = -1 := by
  rw [revJ_eq]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]

private theorem gamma_transpose (μ : Fin 4) : revJ * (gamma μ)ᵀ = gamma μ * revJ := by
  rw [revJ_eq]
  fin_cases μ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [gamma, Matrix.mul_apply, Fin.sum_univ_four]

private theorem slashV_transpose (a : Fin 4 → ℂ) : revJ * (slashV a)ᵀ = slashV a * revJ := by
  simp only [slashV, Matrix.transpose_sum, Matrix.transpose_smul, Finset.mul_sum,
    Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul, gamma_transpose]

theorem slashProd_append (l m : List (Fin 4 → ℂ)) :
    slashProd (l ++ m) = slashProd l * slashProd m := by
  induction l with
  | nil => simp [slashProd]
  | cons a l ih => simp [slashProd, ih, Matrix.mul_assoc]

private theorem slashProd_transpose (l : List (Fin 4 → ℂ)) :
    revJ * (slashProd l)ᵀ = slashProd l.reverse * revJ := by
  induction l with
  | nil => simp [slashProd]
  | cons a l ih =>
    rw [slashProd, Matrix.transpose_mul, ← Matrix.mul_assoc, ih, Matrix.mul_assoc,
      slashV_transpose, List.reverse_cons, slashProd_append]
    simp [slashProd, Matrix.mul_assoc]

private noncomputable def chi : Matrix (Fin 4) (Fin 4) ℂ := Matrix.diagonal ![(-1 : ℂ), -1, 1, 1]

private theorem chi_slashProd (l : List (Fin 4 → ℂ)) :
    chi * slashProd l = (-1 : ℂ) ^ l.length • (slashProd l * chi) := by
  induction l with
  | nil => simp [slashProd]
  | cons a l ih =>
    have h : chi * slashV a = -(slashV a * chi) := by
      simp only [chi, slashV, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
        Dirac.chirality_mul_gamma, smul_neg, Finset.sum_neg_distrib]
    simp only [slashProd, ← Matrix.mul_assoc, h, Matrix.neg_mul]
    rw [Matrix.mul_assoc, ih, Matrix.mul_smul, ← Matrix.mul_assoc]
    simp [pow_succ, neg_smul]

private theorem chi_sq : chi * chi = 1 := by
  unfold chi
  ext i j; fin_cases i <;> fin_cases j <;> simp

private theorem contr_offDiag (a b c d e f g h : ℂ) :
    contr !![0, 0, a, b; 0, 0, c, d; e, f, 0, 0; g, h, 0, 0] =
      (-2 : ℂ) • (revJ * (!![0, 0, a, b; 0, 0, c, d; e, f, 0, 0; g, h, 0, 0])ᵀ * revJ) := by
  have ht : (!![0, 0, a, b; 0, 0, c, d; e, f, 0, 0; g, h, 0, 0])ᵀ =
      !![0, 0, e, g; 0, 0, f, h; a, c, 0, 0; b, d, 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hj : revJ * !![0, 0, e, g; 0, 0, f, h; a, c, 0, 0; b, d, 0, 0] * revJ =
      !![0, 0, -h, f; 0, 0, g, -e; -d, b, 0, 0; c, -a, 0, 0] := by
    rw [revJ_eq]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [ht, hj]
  unfold contr
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gamma, Fin.sum_univ_four, sdTraceMetricSign]
  all_goals ring_nf
  all_goals simp only [Complex.I_sq]
  all_goals ring

private theorem contr_generic (M : Matrix (Fin 4) (Fin 4) ℂ) :
    contr (M - chi * M * chi) = (-2 : ℂ) • (revJ * (M - chi * M * chi)ᵀ * revJ) := by
  have h : M - chi * M * chi = !![0, 0, 2 * M 0 2, 2 * M 0 3; 0, 0, 2 * M 1 2, 2 * M 1 3;
      2 * M 2 0, 2 * M 2 1, 0, 0; 2 * M 3 0, 2 * M 3 1, 0, 0] := by
    unfold chi
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  rw [h, contr_offDiag]

theorem contr_add (M N : Matrix (Fin 4) (Fin 4) ℂ) : contr (M + N) = contr M + contr N := by
  simp [contr, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]

theorem contr_smul (c : ℂ) (M : Matrix (Fin 4) (Fin 4) ℂ) : contr (c • M) = c • contr M := by
  simp only [contr, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

/-- Contraction around an odd number of slashes. -/
theorem contr_odd (l : List (Fin 4 → ℂ)) (h : Odd l.length) :
    contr (slashProd l) = (2 : ℂ) • slashProd l.reverse := by
  have h1 : chi * slashProd l * chi = -slashProd l := by
    rw [chi_slashProd, h.neg_one_pow, neg_one_smul, Matrix.neg_mul, Matrix.mul_assoc, chi_sq,
      Matrix.mul_one]
  have h2 := contr_generic (slashProd l)
  rw [h1, sub_neg_eq_add, ← two_smul ℂ, contr_smul, Matrix.transpose_smul, Matrix.mul_smul,
    Matrix.smul_mul, slashProd_transpose, Matrix.mul_assoc, revJ_sq] at h2
  have h3 := congrArg (fun M => (1 / 2 : ℂ) • M) h2
  simp only [smul_smul] at h3
  norm_num at h3
  simpa using h3

/-- Contraction of a single pair. -/
theorem contr_one : contr 1 = (-4 : ℂ) • 1 := by
  unfold contr
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gamma, Fin.sum_univ_four, sdTraceMetricSign] <;> norm_num

private theorem sum_component (a : Fin 4 → ℂ) :
    ∑ μ : Fin 4, sdTraceMetricSign μ • a μ • gamma μ = slashV a := by
  simp [slashV, Fin.sum_univ_four, sdTraceMetricSign, Minkowski.metric]

theorem gamma_mul_slashV (μ : Fin 4) (a : Fin 4 → ℂ) :
    gamma μ * slashV a = -(slashV a * gamma μ) - (2 * a μ) • 1 := by
  have h := slashV_mul_slashV_add (fun ν => (Minkowski.metric μ ν : ℂ)) a
  rw [← gamma_eq_slashV] at h
  have hd : dotV (fun ν => (Minkowski.metric μ ν : ℂ)) a = a μ := by
    fin_cases μ <;> simp [dotV, Fin.sum_univ_four, Minkowski.metric]
  rw [hd] at h
  rw [eq_sub_iff_add_eq.2 h]
  module

/-- Contraction around an even positive number of slashes. -/
theorem contr_even (a : Fin 4 → ℂ) (l : List (Fin 4 → ℂ)) (h : Odd l.length) :
    contr (slashV a * slashProd l) =
      (-2 : ℂ) • (slashV a * slashProd l.reverse + slashProd l * slashV a) := by
  have h1 : contr (slashV a * slashProd l) =
      -(slashV a * contr (slashProd l)) - (2 : ℂ) • (slashProd l * slashV a) := by
    conv_rhs => rw [← sum_component a]
    unfold contr
    simp only [Finset.mul_sum, Finset.smul_sum, ← Finset.sum_neg_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [sum_component, ← Matrix.mul_assoc, gamma_mul_slashV]
    simp only [Matrix.sub_mul, Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_assoc]
    module
  rw [h1, contr_odd l h, Matrix.mul_smul]
  module

end QED.ThreeLoopE.SetETrace.Check
