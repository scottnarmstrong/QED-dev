/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Integration.LoopWickPolynomial

/-! Degree and derivative identities for polynomial substitutions in Wick rotation. -/

public section

open Complex MvPolynomial

namespace QED.Integration.LoopWick

/-- Substitution by polynomials of degree at most one does not raise total degree. -/
theorem totalDegree_eval₂Hom_le_loopWick {ι κ : Type*} (P : MvPolynomial ι ℂ)
    (g : ι → MvPolynomial κ ℂ) (hg : ∀ i, (g i).totalDegree ≤ 1) :
    (eval₂Hom C g P).totalDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [← support_sum_monomial_coeff P, map_sum]
  apply totalDegree_finsetSum_le
  intro e he
  rw [coe_eval₂Hom, eval₂_monomial, Finsupp.prod]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) (le_totalDegree he)
  exact (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (e i) (hg i))

/-- Scaling all variables by the same complex number as a polynomial homomorphism. -/
@[expose] noncomputable def scaleVariablesLoopWick {ι : Type*} (z : ℂ) :
    MvPolynomial ι ℂ →+* MvPolynomial ι ℂ :=
  eval₂Hom C (fun i => C z * X i)

/-- Evaluation of the variable scaling is evaluation at the scaled arguments. -/
theorem eval_scaleVariables_loopWick {ι : Type*} (z : ℂ) (f : ι → ℂ) (P : MvPolynomial ι ℂ) :
    eval f (scaleVariablesLoopWick z P) = eval (fun i => z * f i) P := by
  change eval f (eval₂ C (fun i => C z * X i) P) = _
  rw [eval₂_comp_left (eval f)]
  have h : (eval f).comp C = RingHom.id ℂ := by ext a; simp
  rw [h]
  congr 1
  funext i
  simp [Function.comp_apply]

/-- Partial differentiation of the scaled polynomial introduces the scaling factor. -/
theorem pderiv_scaleVariables_loopWick {ι : Type*} (z : ℂ) (P : MvPolynomial ι ℂ) (i : ι) :
    pderiv i (scaleVariablesLoopWick z P) = z • scaleVariablesLoopWick z (pderiv i P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp [scaleVariablesLoopWick]
  | add P Q hp hq => simp [hp, hq, smul_add]
  | mul_X P j hp =>
    have hX : scaleVariablesLoopWick z (X j : MvPolynomial ι ℂ) = C z * X j := by
      simp [scaleVariablesLoopWick]
    rw [map_mul, hX, pderiv_mul, hp, pderiv_C_mul, pderiv_mul, map_add, map_mul, map_mul, hX]
    by_cases h : j = i
    · subst j
      simp [smul_eq_C_mul, mul_assoc, mul_left_comm, mul_comm]
    · simp [pderiv_X_of_ne h, smul_eq_C_mul, mul_assoc]

end QED.Integration.LoopWick
