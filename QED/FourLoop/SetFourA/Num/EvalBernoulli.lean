/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Bernoulli series of the dilogarithm

`primitive L = L - L ^ 2 / 4 + ∑ B_(2 k) L ^ (2 k + 1) / (2 k + 1)!` has the derivative
`L / (exp L - 1)` for `|L| ^ 2 < 39`. The coefficients `bernCoeff k` are positive and decrease at
least by the factor `39`.
-/

@[expose] public section

namespace QED.FourLoop.SetFourA.Num.Eval

open Complex Finset

noncomputable section

/-! ### The coefficients -/

/-- The absolute value of `B_(2 k + 2) / (2 k + 2)!`. -/
def bernCoeff (k : ℕ) : ℝ := (-1) ^ k * (bernoulli (2 * k + 2) : ℝ) / (2 * k + 2).factorial

theorem bernCoeff_zeta (k : ℕ) :
    HasSum (fun n : ℕ => 1 / (n : ℝ) ^ (2 * (k + 1)))
      ((2 * Real.pi) ^ (2 * k + 2) / 2 * bernCoeff k) := by
  have h := hasSum_zeta_nat (Nat.succ_ne_zero k)
  have e : (-1 : ℝ) ^ (k + 1 + 1) * (2 : ℝ) ^ (2 * (k + 1) - 1) * Real.pi ^ (2 * (k + 1)) *
      bernoulli (2 * (k + 1)) / (2 * (k + 1)).factorial
      = (2 * Real.pi) ^ (2 * k + 2) / 2 * bernCoeff k := by
    rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega, show 2 * (k + 1) = 2 * k + 2 by ring]
    unfold bernCoeff
    ring
  rw [← e]
  exact h

theorem bernCoeff_nonneg (k : ℕ) : 0 ≤ bernCoeff k := by
  have h : 0 ≤ (2 * Real.pi) ^ (2 * k + 2) / 2 * bernCoeff k :=
    (bernCoeff_zeta k).nonneg fun n => by positivity
  have hp : 0 < (2 * Real.pi) ^ (2 * k + 2) / 2 := by positivity
  exact (mul_nonneg_iff_of_pos_left hp).mp h

/-- The coefficients decrease at least by the factor `39 < 4 π ^ 2`. -/
theorem bernCoeff_succ_le (k : ℕ) : 39 * bernCoeff (k + 1) ≤ bernCoeff k := by
  have h : (2 * Real.pi) ^ (2 * (k + 1) + 2) / 2 * bernCoeff (k + 1)
      ≤ (2 * Real.pi) ^ (2 * k + 2) / 2 * bernCoeff k := by
    refine hasSum_le (fun n => ?_) (bernCoeff_zeta (k + 1)) (bernCoeff_zeta k)
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ h1 (by omega))
  have hp : 0 < (2 * Real.pi) ^ (2 * k + 2) / 2 := by positivity
  have hpi : 39 ≤ (2 * Real.pi) ^ 2 := by nlinarith [Real.pi_gt_d2]
  have e : (2 * Real.pi) ^ (2 * (k + 1) + 2) / 2 * bernCoeff (k + 1)
      = (2 * Real.pi) ^ (2 * k + 2) / 2 * ((2 * Real.pi) ^ 2 * bernCoeff (k + 1)) := by ring
  rw [e] at h
  exact (mul_le_mul_of_nonneg_right hpi (bernCoeff_nonneg _)).trans (le_of_mul_le_mul_left h hp)

theorem bernCoeff_zero : bernCoeff 0 = 1 / 12 := by
  unfold bernCoeff
  norm_num [bernoulli_two, Nat.factorial]

theorem bernCoeff_le (k : ℕ) : bernCoeff k ≤ 1 / 12 * (1 / 39) ^ k := by
  induction k with
  | zero => rw [bernCoeff_zero, pow_zero, mul_one]
  | succ k ih =>
    have := bernCoeff_succ_le k
    rw [pow_succ]
    linarith

/-! ### The generating function -/

/-- The general term of the generating function of the Bernoulli numbers. -/
def genTerm (L : ℂ) (n : ℕ) : ℂ := (bernoulli n : ℂ) / n.factorial * L ^ n

/-- The general term of the even part, without the first. -/
def evenTerm (L : ℂ) (k : ℕ) : ℂ := (-1) ^ k * (bernCoeff k : ℂ) * L ^ (2 * k + 2)

theorem genTerm_even (L : ℂ) (k : ℕ) : genTerm L (2 * (k + 1)) = evenTerm L k := by
  unfold genTerm evenTerm bernCoeff
  have h : ((-1 : ℂ) ^ k) * (-1) ^ k = 1 := by
    rw [← mul_pow]
    norm_num
  rw [show 2 * (k + 1) = 2 * k + 2 by ring]
  push_cast
  linear_combination (-(bernoulli (2 * k + 2) : ℂ) / (2 * k + 2).factorial * L ^ (2 * k + 2)) * h

theorem genTerm_odd (L : ℂ) (k : ℕ) (hk : k ≠ 0) : genTerm L (2 * k + 1) = 0 := by
  unfold genTerm
  rw [bernoulli_eq_zero_of_odd ⟨k, rfl⟩ (by omega)]
  simp

theorem evenTerm_norm_le {L : ℂ} {r : ℝ} (hL : ‖L‖ ^ 2 ≤ r) (k : ℕ) :
    ‖evenTerm L k‖ ≤ r / 12 * (r / 39) ^ k := by
  have h1 : ‖evenTerm L k‖ = bernCoeff k * (‖L‖ ^ 2) ^ (k + 1) := by
    unfold evenTerm
    rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow,
      Complex.norm_real, Real.norm_of_nonneg (bernCoeff_nonneg k), ← pow_mul,
      show 2 * (k + 1) = 2 * k + 2 by ring]
  have h0 : 0 ≤ ‖L‖ ^ 2 := by positivity
  rw [h1]
  calc _ ≤ 1 / 12 * (1 / 39) ^ k * r ^ (k + 1) :=
        mul_le_mul (bernCoeff_le k) (pow_le_pow_left₀ h0 hL _) (by positivity) (by positivity)
    _ = _ := by
      rw [div_pow, div_pow, one_pow, pow_succ]
      ring

theorem ratio_summable {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 39) :
    Summable fun k : ℕ => r / 12 * (r / 39) ^ k := by
  have h : r / 39 < 1 := (div_lt_one (by norm_num)).mpr hr
  exact (summable_geometric_of_lt_one (by positivity) h).mul_left _

theorem evenTerm_summable {L : ℂ} (hL : ‖L‖ ^ 2 < 39) : Summable fun k => ‖evenTerm L k‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (evenTerm_norm_le le_rfl)
    (ratio_summable (by positivity) hL)

/-- The function `L / (exp L - 1)` as a series. -/
def generating (L : ℂ) : ℂ := 1 - L / 2 + ∑' k, evenTerm L k

theorem genTerm_hasSum {L : ℂ} (hL : ‖L‖ ^ 2 < 39) : HasSum (genTerm L) (generating L) := by
  have h1 : HasSum (fun k => genTerm L (2 * k)) (1 + ∑' k, evenTerm L k) := by
    have h := (evenTerm_summable hL).of_norm.hasSum
    refine (hasSum_nat_add_iff' (f := fun k => genTerm L (2 * k)) 1).mp ?_
    have e : genTerm L (2 * 0) = 1 := by simp [genTerm]
    rw [sum_range_one, e, add_sub_cancel_left]
    exact h.congr_fun fun k => (genTerm_even L k)
  have h2 : HasSum (fun k => genTerm L (2 * k + 1)) (-(L / 2)) := by
    have e : genTerm L (2 * 0 + 1) = -(L / 2) := by
      simp [genTerm, bernoulli_one]
      ring
    rw [← e]
    exact hasSum_single 0 fun k hk => genTerm_odd L k hk
  have h := h1.even_add_odd h2
  have e : 1 + ∑' k, evenTerm L k + -(L / 2) = generating L := by
    unfold generating
    ring
  rwa [e] at h

theorem genTerm_summable {L : ℂ} (hL : ‖L‖ ^ 2 < 39) : Summable fun n => ‖genTerm L n‖ :=
  (genTerm_hasSum hL).summable.norm

theorem expTerm_hasSum (L : ℂ) :
    HasSum (fun j : ℕ => L ^ j / (j + 1).factorial * L) (Complex.exp L - 1) := by
  have h : HasSum (fun n : ℕ => L ^ n / n.factorial) (Complex.exp L) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp L
  have h1 := (hasSum_nat_add_iff' 1).mpr h
  rw [sum_range_one] at h1
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at h1
  refine h1.congr_fun fun j => ?_
  rw [pow_succ]
  ring

theorem generating_mul {L : ℂ} (hL : ‖L‖ ^ 2 < 39) :
    generating L * (Complex.exp L - 1) = L := by
  have h1 := expTerm_hasSum L
  have h2 := genTerm_hasSum hL
  rw [← h1.tsum_eq, ← h2.tsum_eq,
    tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (genTerm_summable hL) h1.summable.norm]
  have e : ∀ n : ℕ, ∑ p ∈ antidiagonal n, genTerm L p.1 * (L ^ p.2 / (p.2 + 1).factorial * L)
      = if n = 0 then L else 0 := by
    intro n
    have h3 := bernoulli_spec' n
    have h4 : ∀ p ∈ antidiagonal n, genTerm L p.1 * (L ^ p.2 / (p.2 + 1).factorial * L)
        = L ^ (n + 1) / n.factorial *
          (((((p.1 + p.2).choose p.2 : ℚ) / (p.2 + 1) * bernoulli p.1 : ℚ)) : ℂ) := by
      intro p hp
      rw [mem_antidiagonal] at hp
      have h5 : ((p.1 + p.2).choose p.2 : ℂ) * p.2.factorial * p.1.factorial
          = (p.1 + p.2).factorial := by
        have := Nat.add_choose_mul_factorial_mul_factorial p.1 p.2
        exact_mod_cast (by rw [← this]; ring :
          (p.1 + p.2).choose p.2 * p.2.factorial * p.1.factorial = (p.1 + p.2).factorial)
      have h6 : (p.1.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
      have h7 : (p.2.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
      have h8 : ((p.1 + p.2).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
      have h9 : ((p.2 : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero p.2
      unfold genTerm
      rw [← hp, Nat.factorial_succ]
      push_cast
      field_simp
      rw [← h5]
      ring
    rw [sum_congr rfl h4, ← mul_sum, ← Rat.cast_sum, h3]
    split_ifs with h
    · subst h
      simp
    · simp
  rw [tsum_congr e, tsum_ite_eq]

/-! ### The primitive -/

/-- The general term of the odd series. -/
def oddTerm (L : ℂ) (k : ℕ) : ℂ := (-1) ^ k * (bernCoeff k : ℂ) * L ^ (2 * k + 3) / (2 * k + 3)

/-- The sum of `B_(2 k) L ^ (2 k + 1) / (2 k + 1)!` over `k ≥ 1`. -/
def oddSeries (L : ℂ) : ℂ := ∑' k, oddTerm L k

/-- The function `Li₂ (1 - exp (-L))`. -/
def primitive (L : ℂ) : ℂ := L - L ^ 2 / 4 + oddSeries L

theorem oddTerm_hasDerivAt (L : ℂ) (k : ℕ) :
    HasDerivAt (fun L => oddTerm L k) (evenTerm L k) L := by
  have h := ((hasDerivAt_pow (2 * k + 3) L).const_mul
    ((-1) ^ k * (bernCoeff k : ℂ))).div_const (2 * (k : ℂ) + 3)
  refine h.congr_deriv ?_
  have : (2 * (k : ℂ) + 3) ≠ 0 := by exact_mod_cast (by omega : 2 * k + 3 ≠ 0)
  unfold evenTerm
  rw [show 2 * k + 3 - 1 = 2 * k + 2 by omega]
  push_cast
  field_simp

theorem oddTerm_zero (k : ℕ) : oddTerm 0 k = 0 := by
  unfold oddTerm
  rw [zero_pow (by omega)]
  simp

theorem oddSeries_hasDerivAt {L : ℂ} (hL : ‖L‖ ^ 2 < 39) :
    HasDerivAt oddSeries (∑' k, evenTerm L k) L := by
  obtain ⟨r, hr1, hr2⟩ := exists_between hL
  have hr0 : 0 ≤ r := (by positivity : (0 : ℝ) ≤ ‖L‖ ^ 2).trans hr1.le
  have hmem : ∀ y : ℂ, y ∈ Metric.ball (0 : ℂ) (√r) ↔ ‖y‖ ^ 2 < r := by
    intro y
    rw [mem_ball_zero_iff, Real.lt_sqrt (norm_nonneg y)]
  refine hasDerivAt_tsum_of_isPreconnected (ratio_summable hr0 hr2) Metric.isOpen_ball
    (convex_ball (0 : ℂ) (√r)).isPreconnected (fun k y _ => oddTerm_hasDerivAt y k)
    (fun k y hy => evenTerm_norm_le ((hmem y).mp hy).le k) (y₀ := 0) ?_ ?_ ((hmem L).mpr hr1)
  · rw [hmem, norm_zero]
    refine lt_of_le_of_lt ?_ hr1
    rw [zero_pow two_ne_zero]
    positivity
  · simp only [oddTerm_zero]
    exact summable_zero

/-- **The derivative of the primitive.** -/
theorem primitive_hasDerivAt {L : ℂ} (hL : ‖L‖ ^ 2 < 39) :
    HasDerivAt primitive (generating L) L := by
  have h := ((hasDerivAt_id L).sub ((hasDerivAt_pow 2 L).div_const 4)).add
    (oddSeries_hasDerivAt hL)
  refine h.congr_deriv ?_
  unfold generating
  norm_num
  ring

theorem primitive_zero : primitive 0 = 0 := by
  unfold primitive oddSeries
  simp only [oddTerm_zero, tsum_zero]
  ring

end

end QED.FourLoop.SetFourA.Num.Eval
end
