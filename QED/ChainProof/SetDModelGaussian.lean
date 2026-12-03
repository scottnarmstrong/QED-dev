/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDModelPositiveWick
public import QED.Integration.LoopParamNumerator
import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Finite Gaussian contractions at a fixed simplex point

The moment expression splits a polynomial into monomials. Each nonconstant
monomial contributes a Stein contraction with the inverse matrix tensored with
the Wick metric. The constant term contributes the scalar Gamma expression.
-/

public section

open Complex Matrix MeasureTheory MvPolynomial
open QED.Integration.LoopWick QED.Integration.LoopParam
open QED.Integration.Feynman (simplexPoint)

namespace QED.ChainProof.SetDModel

theorem sdModel_exists_monomial_axis {ι : Type*} (e : ι →₀ ℕ) (he : e ≠ 0) :
    ∃ i, e i ≠ 0 := by
  by_contra! h
  exact he (Finsupp.ext h)

/-- A coordinate of positive exponent in a nonconstant monomial. -/
@[expose] noncomputable def sdModelMonomialAxis {ι : Type*} (e : ι →₀ ℕ) (he : e ≠ 0) : ι :=
  Classical.choose (sdModel_exists_monomial_axis e he)

/-- Finite Wick contractions, with a recursion budget greater than the polynomial degree.
Each contraction lowers the polynomial degree and reduces the denominator exponent by one. -/
@[expose] noncomputable def sdModelWickClosed {L : ℕ} (A : Matrix (Fin L) (Fin L) ℝ) (v : ℝ) :
    ℕ → ℕ → MvPolynomial (Fin L × Fin 4) ℂ → ℂ
  | _, 0, _ => 0
  | n, k + 1, P => ∑ e ∈ P.support,
    if h : e = 0 then P.coeff e * sdModelWickScalar A v n
    else
      let i := sdModelMonomialAxis e h
      let Q := monomial (e - Finsupp.single i 1) (P.coeff e)
      (1 / (2 * ((n : ℂ) - 1))) *
        sdModelWickClosed A v (n - 1) k (wickCovDeriv (wickCovContraction A i) Q)

private theorem wickClosed_zero {L : ℕ} (A : Matrix (Fin L) (Fin L) ℝ)
    (v : ℝ) (n k : ℕ) : sdModelWickClosed A v n k 0 = 0 := by
  cases k <;> simp [sdModelWickClosed]

/-- The absolutely convergent Wick functional equals the finite contraction expression. -/
theorem sdModel_wickIntegral_eq_closed_of_pos {L n k : ℕ}
    {A : Matrix (Fin L) (Fin L) ℝ} (hA : A.PosDef) {v : ℝ} (hv : 0 < v)
    (P : MvPolynomial (Fin L × Fin 4) ℂ) (hk : P.totalDegree < k)
    (hn : P.totalDegree + 4 * L < 2 * n) :
    wickIntegral A (v : ℂ) n P = sdModelWickClosed A v n k P := by
  classical
  induction k generalizing n P with
  | zero => omega
  | succ k ih =>
    rw [sdModelWickClosed]
    have hterm (e : Fin L × Fin 4 →₀ ℕ) (he : e ∈ P.support) :
        (monomial e (P.coeff e)).totalDegree + 4 * L < 2 * n :=
      Nat.lt_of_le_of_lt (Nat.add_le_add_right
        ((totalDegree_monomial_le _ _).trans (le_totalDegree he)) _) hn
    conv_lhs => rw [← support_sum_monomial_coeff P]
    rw [sdModel_wickIntegral_finsetSum_of_pos hA hv _ _ hterm]
    refine Finset.sum_congr rfl fun e he => ?_
    by_cases hz : e = 0
    · simp only [hz, dite_eq_left, ← C_apply]
      exact sdModel_wickIntegral_C_of_pos hA hv (by omega) _
    · rw [dite_eq_right hz]
      let i := sdModelMonomialAxis e hz
      have hi : e i ≠ 0 := Classical.choose_spec (sdModel_exists_monomial_axis e hz)
      let e' := e - Finsupp.single i 1
      have hsplit : e' + Finsupp.single i 1 = e := Finsupp.sub_add_single_one_cancel hi
      have hdeg : Finsupp.degree e' + 1 = Finsupp.degree e := by
        simpa only [map_add, Finsupp.degree_single] using congrArg Finsupp.degree hsplit
      have hle : Finsupp.degree e ≤ P.totalDegree := le_totalDegree he
      let Q := monomial e' (P.coeff e)
      have hle' : Q.totalDegree ≤ Finsupp.degree e' := totalDegree_monomial_le _ _
      have hf := congrArg (fun t => monomial t (P.coeff e)) hsplit
      rw [monomial_add_single, pow_one] at hf
      rw [← hf, sdModel_wickIntegral_mul_X_of_pos hA hv Q i (by omega)]
      change _ = _ * sdModelWickClosed A v (n - 1) k (wickCovDeriv (wickCovContraction A i) Q)
      by_cases hzero : Q.totalDegree = 0
      · simp only [wickCovDeriv_eq_zero_of_degree_zero _ Q hzero, wickClosed_zero,
          wickIntegral, map_zero, zero_mul, integral_zero]
      · have hb := totalDegree_wickCovDeriv_le (wickCovContraction A i) Q
        rw [ih _ (by omega) (by omega)]

/-- Translate polynomial variables by subtracting the affine square-completion shift. -/
@[expose] noncomputable def sdModelTranslatePolynomial {L : ℕ}
    (P : MvPolynomial (Fin L × Fin 4) ℂ) (s : Fin L → Fin 4 → ℝ) :
    MvPolynomial (Fin L × Fin 4) ℂ :=
  eval₂Hom C (fun j => X j - C (s j.1 j.2 : ℂ)) P

private theorem eval_translatePolynomial {L : ℕ} (P : MvPolynomial (Fin L × Fin 4) ℂ)
    (s : Fin L → Fin 4 → ℝ) (z : Fin L × Fin 4 → ℂ) :
    eval z (sdModelTranslatePolynomial P s) = eval (fun j => z j - (s j.1 j.2 : ℂ)) P := by
  change eval z (eval₂ C (fun j => X j - C (s j.1 j.2 : ℂ)) P) = _
  rw [← eval_assoc]
  change eval (fun j => eval z (X j - C (s j.1 j.2 : ℂ))) P = _
  simp only [map_sub, eval_X, eval_C]

private theorem degree_translatePolynomial {L : ℕ} (P : MvPolynomial (Fin L × Fin 4) ℂ)
    (s : Fin L → Fin 4 → ℝ) :
    (sdModelTranslatePolynomial P s).totalDegree ≤ P.totalDegree := by
  refine totalDegree_eval₂Hom_le_loopWick P _ fun j => ?_
  exact (totalDegree_sub_C_le _ _).trans_eq (totalDegree_X j)

/-- The regulator-free inner momentum kernel is integrable at a positive simplex remainder. -/
theorem sdModel_integrable_fixed_of_pos {L m : ℕ} (a : Fin (m + 1) → Fin L → ℝ)
    (p : Fin (m + 1) → Fin 4 → ℝ) (M : Fin (m + 1) → ℝ)
    (P : MvPolynomial (Fin L × Fin 4) ℂ) (x : Fin m → ℝ)
    (hA : (symanzikMatrix a (simplexPoint x)).PosDef)
    (hV : 0 < symanzikV a p M (simplexPoint x))
    (hP : P.totalDegree + 4 * L < 2 * (m + 1)) :
    Integrable (euclNumeratorKernelLoopParam a p M P 0 x) := by
  have hb := degree_translatePolynomial P (loopParamShift a p x)
  have hi := sdModel_integrable_wick_of_slitPlane hA (ofReal_mem_slitPlane.mpr hV)
    (sdModelTranslatePolynomial P (loopParamShift a p x)) (n := m + 1) (by omega)
  change Integrable (fun ℓ => euclNumeratorKernelLoopParam a p M P 0 x ℓ)
  simpa only [eval_translatePolynomial, euclNumeratorKernelLoopParam, ofReal_zero, zero_mul,
    sub_zero] using hi

/-- Gaussian closed form at a simplex point with positive remainder
and a convergent numerator degree. -/
theorem sdModel_gaussian_closed_form_of_pos {L m : ℕ} (a : Fin (m + 1) → Fin L → ℝ)
    (p : Fin (m + 1) → Fin 4 → ℝ) (M : Fin (m + 1) → ℝ)
    (P : MvPolynomial (Fin L × Fin 4) ℂ) (x : Fin m → ℝ)
    (hA : (symanzikMatrix a (simplexPoint x)).PosDef)
    (hV : 0 < symanzikV a p M (simplexPoint x))
    (hP : P.totalDegree + 4 * L < 2 * (m + 1)) :
    (∫ ℓ, euclNumeratorKernelLoopParam a p M P 0 x ℓ) =
      sdModelWickClosed (symanzikMatrix a (simplexPoint x))
        (symanzikV a p M (simplexPoint x)) (m + 1) (P.totalDegree + 1)
        (sdModelTranslatePolynomial P (loopParamShift a p x)) := by
  have hb := degree_translatePolynomial P (loopParamShift a p x)
  rw [← sdModel_wickIntegral_eq_closed_of_pos hA hV _ (by omega) (by omega)]
  simp only [wickIntegral, eval_translatePolynomial, euclNumeratorKernelLoopParam,
    ofReal_zero, zero_mul, sub_zero]

end QED.ChainProof.SetDModel
