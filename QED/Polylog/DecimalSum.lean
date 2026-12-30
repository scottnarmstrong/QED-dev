/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.ConstBounds
public import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Data.Rat.Cast.Order

/-! # Fixed-point arithmetic for finite series -/

@[expose] public section

open Finset

namespace QED.Polylog

/-- The sum of the integer floors of scaled rational terms. -/
def scaledSum (s : ℤ) (a b : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n + 1 => scaledSum s a b n + s * a n / b n

/-- Each division loses less than one unit of the integer scale. -/
theorem scaledSum_bounds (s : ℤ) (a b : ℕ → ℤ) (n : ℕ)
    (hb : ∀ i, 0 < b i) :
    (scaledSum s a b n : ℝ) ≤ ∑ i ∈ range n, (s : ℝ) * a i / b i ∧
      (∑ i ∈ range n, (s : ℝ) * a i / b i) ≤ (scaledSum s a b n : ℝ) + n := by
  induction n with
  | zero => simp [scaledSum]
  | succ n ih =>
    have hpos : (0 : ℝ) < b n := by exact_mod_cast hb n
    have h1 : (s * a n / b n) * b n ≤ s * a n :=
      Int.ediv_mul_le _ (ne_of_gt (hb n))
    have h2 : s * a n < (s * a n / b n + 1) * b n := by
      exact (Int.ediv_lt_iff_lt_mul (hb n)).mp (by omega)
    have h3 : ((s * a n / b n : ℤ) : ℝ) ≤ (s : ℝ) * a n / b n := by
      rw [le_div_iff₀ hpos]
      exact_mod_cast h1
    have h4 : (s : ℝ) * a n / b n ≤ ((s * a n / b n : ℤ) : ℝ) + 1 := by
      rw [div_le_iff₀ hpos]
      exact_mod_cast h2.le
    rw [scaledSum, Int.cast_add, sum_range_succ, Nat.cast_succ]
    constructor <;> linarith [ih.1, ih.2]

/-- Integer arithmetic gives the rational endpoints of a finite real sum. -/
theorem scaledSum_div_bounds (s : ℤ) (a b : ℕ → ℤ) (n : ℕ) (hs : 0 < s)
    (hb : ∀ i, 0 < b i) :
    (scaledSum s a b n : ℝ) / s ≤ ∑ i ∈ range n, (a i : ℝ) / b i ∧
      (∑ i ∈ range n, (a i : ℝ) / b i) ≤ ((scaledSum s a b n : ℝ) + n) / s := by
  have h := scaledSum_bounds s a b n hb
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  simp_rw [mul_div_assoc, ← mul_sum] at h
  constructor
  · rw [div_le_iff₀ hs', mul_comm]
    exact h.1
  · rw [le_div_iff₀ hs', mul_comm]
    exact h.2

end QED.Polylog
