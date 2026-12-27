/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.EvalConstants
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Bernoulli series with fewer terms for small arguments

At `L = a + i b` the terms of the Bernoulli series decrease at least like `(‖L‖ ^ 2 / 39) ^ k`. If
`2 ^ s * ‖L‖ ^ 2 ≤ 39`, then `P / s + 1` terms suffice for `P` binary places.
-/

@[expose] public section
namespace QED.FourLoop.SetFourA.Num.NodeSeries
open Eval

/-! ### The tail -/

theorem oddTerm_small {L : ℂ} {s : ℕ} (hs : 4 ≤ s) (hL : 2 ^ s * ‖L‖ ^ 2 ≤ 39) (k : ℕ) :
    ‖oddTerm L k‖ ≤ 1 / 6 * ((1 / 2) ^ s) ^ k := by
  have h16 : (16 : ℝ) ≤ 2 ^ s := by
    calc (16 : ℝ) = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ s := pow_le_pow_right₀ (by norm_num) hs
  have hs0 : (0 : ℝ) < 2 ^ s := by positivity
  have hr : ‖L‖ ^ 2 ≤ 39 * (1 / 2) ^ s := by
    rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ hs0, mul_comm]
    exact hL
  have hL' : ‖L‖ ^ 2 ≤ 13 / 4 := by nlinarith [sq_nonneg ‖L‖]
  have h1 : ‖oddTerm L k‖ = bernCoeff k * ‖L‖ ^ (2 * k + 3) / (2 * k + 3) := by
    have h2 : ‖(2 * (k : ℂ) + 3)‖ = 2 * (k : ℝ) + 3 := by
      have : (2 * (k : ℂ) + 3) = ((2 * (k : ℝ) + 3 : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    unfold oddTerm
    rw [norm_div, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow, h2,
      Complex.norm_real, Real.norm_of_nonneg (bernCoeff_nonneg k)]
  have h4 : ‖L‖ ^ 3 ≤ 6 := by
    have h5 : ‖L‖ ≤ 24 / 13 := by nlinarith [norm_nonneg L]
    calc ‖L‖ ^ 3 = ‖L‖ ^ 2 * ‖L‖ := by ring
      _ ≤ 13 / 4 * (24 / 13) := mul_le_mul hL' h5 (norm_nonneg L) (by norm_num)
      _ = 6 := by norm_num
  have h6 : ‖L‖ ^ (2 * k + 3) ≤ (39 * (1 / 2) ^ s) ^ k * 6 := by
    rw [pow_add, pow_mul]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) hr k) h4 (by positivity) (by positivity)
  rw [h1]
  have h7 : (3 : ℝ) ≤ 2 * k + 3 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  calc bernCoeff k * ‖L‖ ^ (2 * k + 3) / (2 * k + 3)
      ≤ 1 / 12 * (1 / 39) ^ k * ((39 * (1 / 2) ^ s) ^ k * 6) / 3 := by
        refine div_le_div₀ (by positivity) ?_ (by norm_num) h7
        exact mul_le_mul (bernCoeff_le k) h6 (by positivity) (by positivity)
    _ = 1 / 6 * (1 / 39 * (39 * (1 / 2) ^ s)) ^ k := by
      rw [mul_pow (1 / 39 : ℝ)]
      ring
    _ = _ := by
      congr 2
      ring

theorem oddSeries_small_tail {L : ℂ} {s : ℕ} (hs : 4 ≤ s) (hL : 2 ^ s * ‖L‖ ^ 2 ≤ 39) (K : ℕ) :
    ‖oddSeries L - ∑ k ∈ Finset.range K, oddTerm L k‖ ≤ 1 / 5 * ((1 / 2) ^ s) ^ K := by
  have hq : ((1 : ℝ) / 2) ^ s ≤ 1 / 16 := by
    calc ((1 : ℝ) / 2) ^ s ≤ (1 / 2) ^ 4 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hs
      _ = 1 / 16 := by norm_num
  have hq0 : (0 : ℝ) < (1 / 2) ^ s := by positivity
  have hterm := oddTerm_small hs hL
  generalize ((1 : ℝ) / 2) ^ s = q at *
  have hg := hasSum_geometric_of_lt_one hq0.le (by linarith)
  have hs : Summable (oddTerm L) := Summable.of_norm_bounded (hg.summable.mul_left (1 / 6)) hterm
  have h1 : oddSeries L - ∑ k ∈ Finset.range K, oddTerm L k = ∑' k, oddTerm L (k + K) := by
    have h0 : oddSeries L = ∑' k, oddTerm L k := rfl
    rw [h0, ← hs.sum_add_tsum_nat_add K, add_sub_cancel_left]
  have h2 := hg.mul_left (1 / 6 * q ^ K : ℝ)
  rw [h1]
  refine (tsum_of_norm_bounded h2 fun k => ?_).trans ?_
  · refine (hterm (k + K)).trans (le_of_eq ?_)
    rw [pow_add]
    ring
  · have h3 : (0 : ℝ) < q ^ K := by positivity
    have h4 : (1 - q)⁻¹ ≤ 6 / 5 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]
      linarith
    calc _ ≤ 1 / 6 * q ^ K * (6 / 5) := by gcongr
      _ = _ := by ring

/-! ### The computation -/

/-- **The Bernoulli series with fewer terms**, with an error of at most 110 units. -/
theorem shortSeries_bernoulli_error {C : Constants} (hC : C.Valid) {s : ℕ} (hs : 5 ≤ s) {a b : ℕ}
    (hab : 2 ^ s * (scaled C.table.bits a ^ 2 + scaled C.table.bits b ^ 2) ≤ 39) :
    |(bernoulliPair C.table.bits
      (bernoulliSeries C.table.bits (C.table.bits / s)) a b : ℝ) - 2 ^ C.table.bits *
      (8 + bernoulliIm (scaled C.table.bits a) (scaled C.table.bits b))| ≤ 110 := by
  have hP : C.table.bits ≤ largestBits := hC.le
  have hB := largestBits_le
  have h0 : 1 ≤ C.table.bits := hC.pos
  have hg : 0 < bernoulliTerm C.table.bits 0 := hC.bernoulliTerm
  generalize C.table.bits = P at *
  have h1 : P / s ≤ P / 5 := Nat.div_le_div_left hs (by norm_num)
  have h2 : ‖((scaled P a : ℝ) : ℂ) + (scaled P b : ℝ) * Complex.I‖ ^ 2 =
      scaled P a ^ 2 + scaled P b ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
  have h3 : (32 : ℝ) ≤ 2 ^ s := by
    calc (32 : ℝ) = 2 ^ 5 := by norm_num
      _ ≤ 2 ^ s := pow_le_pow_right₀ (by norm_num) hs
  refine bernoulliPair_error (by omega) hg ?_ ?_
  · nlinarith [sq_nonneg (scaled P a), sq_nonneg (scaled P b)]
  · have h4 := oddSeries_small_tail (by omega : 4 ≤ s) (h2.symm ▸ hab) (P / s + 1)
    have h5 : P ≤ s * (P / s + 1) := (Nat.lt_mul_div_succ P (by omega)).le
    have h6 : (2 : ℝ) ^ P * ((1 / 2) ^ s) ^ (P / s + 1) ≤ 1 := by
      rw [← pow_mul, one_div, inv_pow, ← div_eq_mul_inv, div_le_one (by positivity)]
      exact pow_le_pow_right₀ (by norm_num) h5
    calc _ ≤ 2 ^ P * (1 / 5 * ((1 / 2) ^ s) ^ (P / s + 1)) :=
          mul_le_mul_of_nonneg_left h4 (two_pos P).le
      _ ≤ 1 := by linarith

end QED.FourLoop.SetFourA.Num.NodeSeries
end
