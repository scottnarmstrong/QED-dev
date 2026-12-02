/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Data.Finsupp.Weight

/-! Differentiation of polynomial numerators along real lines. -/

public section

open Complex MvPolynomial

namespace QED.Integration.LoopWick

/-- The partial derivative has degree at most the predecessor of the original degree. -/
theorem loopWick_pderiv_totalDegree_le {ι : Type*} (P : MvPolynomial ι ℂ) (i : ι) :
    (pderiv i P).totalDegree ≤ P.totalDegree - 1 := by
  classical
  conv_lhs => rw [← support_sum_monomial_coeff P, map_sum]
  apply totalDegree_finsetSum_le
  intro e he
  rw [pderiv_monomial]
  by_cases hi : e i = 0
  · simp [hi]
  · have hdeg : (e - Finsupp.single i 1).sum (fun _ m => m) + 1 = e.sum (fun _ m => m) := by
      change Finsupp.degree (e - Finsupp.single i 1) + 1 = Finsupp.degree e
      have hh := congrArg Finsupp.degree (Finsupp.sub_add_single_one_cancel hi)
      simpa only [map_add, Finsupp.degree_single] using hh
    refine (totalDegree_monomial_le _ _).trans ?_
    change (e - Finsupp.single i 1).sum (fun _ m => m) ≤ P.totalDegree - 1
    have hp := le_totalDegree he
    omega

/-- A polynomial of degree zero has zero partial derivative. -/
theorem loopWick_pderiv_eq_zero_of_degree_zero {ι : Type*} (P : MvPolynomial ι ℂ)
    (hP : P.totalDegree = 0) (i : ι) : pderiv i P = 0 := by
  have h := totalDegree_eq_zero_iff_eq_C.mp hP
  rw [h, pderiv_C]

/-- The derivative of polynomial evaluation along a real parameter is given by the
weighted sum of the formal partial derivatives. -/
theorem hasDerivAt_eval_loopWick {ι : Type*} [Fintype ι] (P : MvPolynomial ι ℂ)
    {f : ℝ → ι → ℂ} {v : ι → ℂ} {t : ℝ}
    (hf : ∀ i, HasDerivAt (fun u : ℝ => f u i) (v i) t) :
    HasDerivAt (fun u : ℝ => eval (f u) P)
      (∑ i, v i * eval (f t) (pderiv i P)) t := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simpa using hasDerivAt_const t a
  | add P Q hp hq =>
    have h := HasDerivAt.add hp hq
    simp only [map_add, mul_add, Finset.sum_add_distrib]
    exact h
  | mul_X P j hp =>
    have h := hp.mul (hf j)
    simp only [pderiv_mul, map_add, map_mul, eval_X, mul_add, Finset.sum_add_distrib]
    convert h using 1
    rw [Finset.sum_mul]
    congr 1
    · exact Finset.sum_congr rfl fun _ _ => by ring
    · rw [Finset.sum_eq_single j]
      · simp
        ring
      · intro i _ hi
        simp [pderiv_X_of_ne (Ne.symm hi)]
      · simp

end QED.Integration.LoopWick
