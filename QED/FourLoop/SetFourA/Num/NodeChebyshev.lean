/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial

/-!
# Chebyshev polynomials: integrals and the recurrence with rounding errors

* `integral_even`: the integral of `T (2 j)` over `[-1, 1]` is `2 / (1 - 4 j ^ 2)`.
* `abs_U_le`: `|U k| ≤ k + 1` on `[-1, 1]`.
* `recurrence_near`: a sequence which satisfies the recurrence of the `T j` up to errors of modulus
  at most one in each step differs from the `T j` by at most `j ^ 2`.
-/

@[expose] public section
namespace QED.FourLoop.SetFourA.Num.NodeRule
open Polynomial Polynomial.Chebyshev Finset

/-- The integral of a Chebyshev polynomial of even degree. -/
theorem integral_even (j : ℕ) :
    ∫ x in (-1 : ℝ)..1, (T ℝ (2 * j : ℤ)).eval x = 2 / (1 - 4 * (j : ℝ) ^ 2) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp; norm_num
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have h₁ : (2 * (j : ℝ) + 1) ≠ 0 := by positivity
  have h₂ : (2 * (j : ℝ) - 1) ≠ 0 := by linarith
  have key (x : ℝ) : HasDerivAt (fun x => ((T ℝ (2 * j + 1 : ℤ)).eval x / (2 * j + 1) -
      (T ℝ (2 * j - 1 : ℤ)).eval x / (2 * j - 1)) / 2) ((T ℝ (2 * j : ℤ)).eval x) x := by
    have d₁ : HasDerivAt _ _ x := (T ℝ (2 * j + 1 : ℤ)).hasDerivAt x
    have d₂ : HasDerivAt _ _ x := (T ℝ (2 * j - 1 : ℤ)).hasDerivAt x
    rw [T_derivative_eq_U] at d₁ d₂
    refine (((d₁.div_const (2 * (j : ℝ) + 1)).sub (d₂.div_const (2 * (j : ℝ) - 1))).div_const
      2).congr_deriv ?_
    have h := congrArg (Polynomial.eval x) (two_mul_T_eq_U_sub_U ℝ (2 * j - 2 : ℤ))
    rw [show (2 * j - 2 + 2 : ℤ) = 2 * j by ring] at h
    rw [show (2 * j + 1 - 1 : ℤ) = 2 * j by ring, show (2 * j - 1 - 1 : ℤ) = 2 * j - 2 by ring]
    simp only [eval_mul, eval_sub, eval_intCast, eval_ofNat] at h ⊢
    push_cast
    rw [mul_div_cancel_left₀ _ h₁, mul_div_cancel_left₀ _ h₂]
    linarith
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => key x)
    ((T ℝ (2 * j : ℤ)).continuous.intervalIntegrable _ _)]
  simp only [T_eval_one, T_eval_neg_one]
  have e₁ : ((2 * j + 1 : ℤ).negOnePow : ℝ) = -1 := by
    rw [Int.negOnePow_odd _ ⟨j, by ring⟩]; simp
  have e₂ : ((2 * j - 1 : ℤ).negOnePow : ℝ) = -1 := by
    rw [Int.negOnePow_odd _ ⟨j - 1, by ring⟩]; simp
  rw [e₁, e₂]
  have h₃ : 1 - 4 * (j : ℝ) ^ 2 ≠ 0 := by nlinarith
  rw [div_sub_div _ _ h₁ h₂, div_sub_div _ _ h₁ h₂, ← sub_div, ← sub_div, div_div,
    div_eq_div_iff (mul_ne_zero (mul_ne_zero h₁ h₂) two_ne_zero) h₃]
  ring

/-- The Chebyshev polynomials of the second kind on `[-1, 1]`. -/
theorem abs_U_le {z : ℝ} (hz : |z| ≤ 1) : ∀ k : ℕ, |(U ℝ (k : ℤ)).eval z| ≤ k + 1
  | 0 => by simp
  | k + 1 => by
    have h := congrArg (Polynomial.eval z) (U_eq_X_mul_U_add_T ℝ (k : ℤ))
    simp only [eval_add, eval_mul, eval_X] at h
    push_cast
    rw [h]
    calc |z * (U ℝ (k : ℤ)).eval z + (T ℝ (k + 1 : ℤ)).eval z|
        ≤ |z| * |(U ℝ (k : ℤ)).eval z| + |(T ℝ (k + 1 : ℤ)).eval z| := by
          rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ 1 * (k + 1) + 1 := add_le_add (mul_le_mul hz (abs_U_le hz k) (abs_nonneg _)
          zero_le_one) (abs_eval_T_real_le_one _ hz)
      _ = _ := by ring

/-- The solution of the recurrence with a right side `d` and vanishing start values. -/
theorem recurrence_sum {z : ℝ} {a d : ℕ → ℝ} {n : ℕ} (h₀ : a 0 = 0) (h₁ : a 1 = 0)
    (h : ∀ j < n, a (j + 2) = 2 * z * a (j + 1) - a j + d j) : ∀ j ≤ n + 1,
      a j = ∑ i ∈ range j, (U ℝ ((j : ℤ) - 2 - i)).eval z * d i
  | 0, _ => by simp [h₀]
  | 1, _ => by simp [h₁]
  | j + 2, hj => by
    rw [h j (by omega), recurrence_sum h₀ h₁ h (j + 1) (by omega),
      recurrence_sum h₀ h₁ h j (by omega), sum_range_succ, sum_range_succ, sum_range_succ,
      mul_add, mul_sum]
    have e₁ : ((j + 1 : ℕ) : ℤ) - 2 - (j : ℕ) = -1 := by push_cast; ring
    have e₂ : ((j + 2 : ℕ) : ℤ) - 2 - (j : ℕ) = 0 := by push_cast; ring
    have e₃ : ((j + 2 : ℕ) : ℤ) - 2 - (j + 1 : ℕ) = -1 := by push_cast; ring
    rw [e₁, e₂, e₃, U_neg_one, U_zero, eval_zero, eval_one, zero_mul, mul_zero, one_mul, zero_mul,
      add_zero, add_zero, ← sum_sub_distrib]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    have e := congrArg (Polynomial.eval z) (U_add_two ℝ ((j : ℤ) - 2 - i))
    simp only [eval_sub, eval_mul, eval_X, eval_ofNat] at e
    have e₄ : ((j + 2 : ℕ) : ℤ) - 2 - (i : ℕ) = (j : ℤ) - 2 - i + 2 := by push_cast; ring
    have e₅ : ((j + 1 : ℕ) : ℤ) - 2 - (i : ℕ) = (j : ℤ) - 2 - i + 1 := by push_cast; ring
    rw [e₄, e₅, e]
    ring

/-- **The recurrence with rounding errors.** -/
theorem recurrence_near {z D : ℝ} (hz : |z| ≤ 1) {t : ℕ → ℝ} {n : ℕ} (h₀ : t 0 = D)
    (h₁ : t 1 = D * z) (h : ∀ j < n, |t (j + 2) - (2 * z * t (j + 1) - t j)| ≤ 1) {j : ℕ}
    (hj : j ≤ n + 1) : |t j - D * (T ℝ (j : ℤ)).eval z| ≤ (j : ℝ) ^ 2 := by
  have key := recurrence_sum (z := z) (a := fun j => t j - D * (T ℝ (j : ℤ)).eval z)
    (d := fun j => t (j + 2) - (2 * z * t (j + 1) - t j)) (n := n) (by simp [h₀]) (by simp [h₁])
    (fun j _ => by
      have e := congrArg (Polynomial.eval z) (T_add_two ℝ (j : ℤ))
      simp only [eval_sub, eval_mul, eval_X, eval_ofNat] at e
      push_cast
      rw [e]; ring) j hj
  rw [key]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hb (i : ℕ) (hi : i ∈ range j) : |(U ℝ ((j : ℤ) - 2 - i)).eval z *
      (t (i + 2) - (2 * z * t (i + 1) - t i))| ≤ j := by
    have hi' := mem_range.mp hi
    rcases Nat.lt_or_ge (i + 1) j with h' | h'
    · rw [abs_mul]
      have e : (j : ℤ) - 2 - i = ((j - 2 - i : ℕ) : ℤ) := by omega
      have h₂ := abs_U_le hz (j - 2 - i)
      have h₃ : ((j - 2 - i : ℕ) : ℝ) + 1 ≤ j := by exact_mod_cast (by omega : j - 2 - i + 1 ≤ j)
      rw [e]
      calc _ ≤ (j : ℝ) * 1 := mul_le_mul (h₂.trans h₃) (h i (by omega)) (abs_nonneg _)
            (Nat.cast_nonneg _)
        _ = _ := mul_one _
    · have e : (j : ℤ) - 2 - i = -1 := by omega
      rw [e, U_neg_one, eval_zero, zero_mul, abs_zero]
      exact Nat.cast_nonneg _
  refine (sum_le_sum hb).trans (le_of_eq ?_)
  rw [sum_const, card_range, nsmul_eq_mul, sq]

end QED.FourLoop.SetFourA.Num.NodeRule
end
