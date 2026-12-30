/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.DecimalEuler
import Mathlib.Data.Nat.Choose.Sum

/-! # Fixed-point evaluation of the Euler-accelerated zeta five series -/

@[expose] public section

open Finset

namespace QED.Polylog


theorem fifthTerm_summable : Summable fifthTerm :=
  summable_one_div_add_one_pow (by norm_num)

/-- The alternating reciprocal fifth powers sum to fifteen sixteenths of zeta five. -/
theorem fifth_alt_eq : altTail fifthTerm 0 = 15 / 16 * zeta5 := by
  have h := fifthTerm_summable
  have he : Summable (fun i : ℕ => fifthTerm (2 * i)) := h.comp_injective (by
    intro a b hab; omega)
  have ho : Summable (fun i : ℕ => fifthTerm (2 * i + 1)) := h.comp_injective (by
    intro a b hab; dsimp at hab; omega)
  have hoa : (∑' i : ℕ, fifthTerm (2 * i + 1)) = zeta5 / 32 := by
    unfold zeta5
    rw [← tsum_div_const]
    apply tsum_congr
    intro i
    unfold fifthTerm
    push_cast
    have hh : (2 * (i : ℝ) + 1 + 1) ^ 5 = 32 * ((i : ℝ) + 1) ^ 5 := by ring
    rw [hh, div_div, mul_comm 32]
  have hs : (∑' i : ℕ, fifthTerm (2 * i)) + (∑' i : ℕ, fifthTerm (2 * i + 1)) = zeta5 := by
    exact tsum_even_add_odd he ho
  have heq : (∑' i : ℕ, (-1 : ℝ) ^ i * fifthTerm i) =
      (∑' i : ℕ, fifthTerm (2 * i)) - (∑' i : ℕ, fifthTerm (2 * i + 1)) := by
    have hh := tsum_even_add_odd (f := fun i => (-1 : ℝ) ^ i * fifthTerm i)
      (h.alternating.comp_injective (by intro a b hab; omega))
      (h.alternating.comp_injective (by intro a b hab; dsimp at hab; omega))
    rw [show (fun i : ℕ => (-1 : ℝ) ^ (2 * i) * fifthTerm (2 * i)) =
      (fun i => fifthTerm (2 * i)) by funext i; simp,
      show (fun i : ℕ => (-1 : ℝ) ^ (2 * i + 1) * fifthTerm (2 * i + 1)) =
      (fun i => -fifthTerm (2 * i + 1)) by funext i; simp [pow_succ],
      tsum_neg] at hh
    linarith
  simp only [altTail, Nat.add_zero]
  linarith

/-- The integer denominator of the alternating zeta series. -/
def fifthDen (i : ℕ) : ℤ := (i + 1 : ℤ) ^ 5

/-- A binomial coefficient computed by a product and one integer division. -/
def fastChoose (n i : ℕ) : ℕ := n.descFactorial i / i.factorial

theorem fastChoose_eq (n i : ℕ) : fastChoose n i = n.choose i :=
  (Nat.choose_eq_descFactorial_div_factorial n i).symm

/-- Accumulate the partial sum and its binomial-weighted sum together. -/
def fifthAcc (n : ℕ) : ℕ → ℤ × ℤ
  | 0 => (0, 0)
  | i + 1 =>
    let p := fifthAcc n i
    (p.1 + decimalScale * atanNum i / fifthDen i, p.2 + fastChoose n i * p.1)

theorem fifthAcc_fst (n i : ℕ) : (fifthAcc n i).1 =
    scaledSum decimalScale atanNum fifthDen i := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [fifthAcc, scaledSum, ih]

theorem fifthAcc_snd (n m : ℕ) : (fifthAcc n m).2 =
    ∑ i ∈ range m, (n.choose i : ℤ) * scaledSum decimalScale atanNum fifthDen i := by
  induction m with
  | zero => simp [fifthAcc]
  | succ m ih =>
    simp only [fifthAcc, sum_range_succ, ih, fastChoose_eq, fifthAcc_fst]

/-- Fixed-point bounds on the binomial average, including the rounding error. -/
theorem fifth_average (n : ℕ) :
    (fifthAcc n (n + 1)).2 / (decimalScale : ℝ) ≤ binomialSum n (altPartial fifthTerm) ∧
      binomialSum n (altPartial fifthTerm) ≤
        (fifthAcc n (n + 1)).2 / (decimalScale : ℝ) + n * 2 ^ n / decimalScale := by
  have h (i : ℕ) := scaledSum_div_bounds decimalScale atanNum fifthDen i
    (by norm_num [decimalScale]) (fun j => by unfold fifthDen; positivity)
  have he (i : ℕ) : (∑ j ∈ range i, (atanNum j : ℝ) / (fifthDen j : ℤ)) =
      altPartial fifthTerm i := by
    unfold altPartial fifthTerm
    apply sum_congr rfl
    intro j _
    push_cast [atanNum, fifthDen]
    rw [mul_one_div]
  have hs : (0 : ℝ) < decimalScale := by norm_num [decimalScale]
  have hsum : ((fifthAcc n (n + 1)).2 : ℝ) / decimalScale =
      ∑ i ∈ range (n + 1), (n.choose i : ℝ) *
        (scaledSum decimalScale atanNum fifthDen i / (decimalScale : ℝ)) := by
    rw [fifthAcc_snd, Int.cast_sum, sum_div]
    push_cast
    simp_rw [mul_div_assoc]
  rw [hsum, binomialSum]
  constructor
  · apply sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_left ((he i) ▸ (h i).1) (by positivity)
  · calc
      _ ≤ ∑ i ∈ range (n + 1), (n.choose i : ℝ) *
          (scaledSum decimalScale atanNum fifthDen i / (decimalScale : ℝ) +
            n / (decimalScale : ℝ)) := by
        apply sum_le_sum
        intro i hi
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hi' : (i : ℝ) ≤ n := by exact_mod_cast (Nat.lt_succ_iff.mp (mem_range.mp hi))
        rw [← add_div]
        exact ((he i) ▸ (h i).2).trans (div_le_div_of_nonneg_right (by linarith) hs.le)
      _ = _ := by simp_rw [mul_add, sum_add_distrib, ← sum_mul, ← Nat.cast_sum,
                  Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]; ring

/-- The accumulated integer and the explicit tail give a rational enclosure of zeta five. -/
theorem fifth_interval (n : ℕ) :
    DecimalContains
      (16 / 15 * ((fifthAcc n (n + 1)).2 / ((decimalScale : ℚ) * 2 ^ n)))
      (16 / 15 * ((fifthAcc n (n + 1)).2 / ((decimalScale : ℚ) * 2 ^ n) +
        n / (decimalScale : ℚ) + 1 / 2 ^ n)) zeta5 := by
  have h := binomial_alt_bounds n fifthTerm fifthTerm_summable fifthTerm_positive
  rw [fifth_alt_eq] at h
  have ha := fifth_average n
  have hf : fifthTerm 0 = 1 := by norm_num [fifthTerm]
  rw [hf] at h
  have hp : (0 : ℝ) < 2 ^ n := by positivity
  have hs : (0 : ℝ) < decimalScale := by norm_num [decimalScale]
  have h1 := (div_le_div_of_nonneg_right (ha.1.trans h.1) hp.le)
  have h2 := (div_le_div_of_nonneg_right (h.2.trans (add_le_add ha.2 (le_refl (1 : ℝ)))) hp.le)
  rw [mul_div_cancel_left₀ _ hp.ne'] at h1 h2
  unfold DecimalContains
  push_cast
  have he : (((fifthAcc n (n + 1)).2 : ℝ) / decimalScale + n * 2 ^ n / decimalScale + 1) /
      2 ^ n = ((fifthAcc n (n + 1)).2 : ℝ) / (decimalScale * 2 ^ n) +
        n / (decimalScale : ℝ) + 1 / 2 ^ n := by
    field_simp
  rw [he] at h2
  rw [div_div] at h1
  constructor <;> linarith

end QED.Polylog
