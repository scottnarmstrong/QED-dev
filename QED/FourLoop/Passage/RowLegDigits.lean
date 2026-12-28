/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Passage.RowLegCore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polynomials from the digits of a number

The digits of a wide number `S` in the base `2 ^ w`, minus the digits of the number `low` of the
offsets, are the coefficients of a polynomial `upol`. The numbers `S - low` and
`slopeL S - slopeL low` are the values of `p = upol` and of `p + X p'` at `2 ^ w`.
-/

@[expose] public section

namespace QED.FourLoop.Passage.Leg

open Polynomial Finset
open QED.Quadrature.ComplexPanel (bindN bindN_eq land_sum)

noncomputable section

/-! ### Digits -/

/-- The digit with the number `k` in the base `2 ^ w`. -/
def dg (w S k : ℕ) : ℕ := S / 2 ^ (w * k) % 2 ^ w

theorem digSum_eq (w : ℕ) (g : ℕ → ℕ) (n : ℕ) :
    digSum w g n = ∑ k ∈ range n, g k * 2 ^ (w * k) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum_range_succ, ← ih, ← Nat.shiftLeft_eq]; rfl

theorem sum_shift (w : ℕ) (g : ℕ → ℕ) (n : ℕ) : ∑ k ∈ range (n + 1), g k * 2 ^ (w * k) =
    g 0 + 2 ^ w * ∑ k ∈ range n, g (k + 1) * 2 ^ (w * k) := by
  rw [sum_range_succ', mul_sum, add_comm, mul_zero, pow_zero, mul_one]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  rw [mul_add, pow_add, mul_one]; ring

theorem dg_succ (w S k : ℕ) : dg w S (k + 1) = dg w (S / 2 ^ w) k := by
  rw [dg, dg, Nat.div_div_eq_div_mul, ← pow_add, mul_add, mul_one, add_comm]

/-- The digits of a sum of digits. -/
theorem dg_sum {w : ℕ} : ∀ (n : ℕ) (g : ℕ → ℕ), (∀ k, g k < 2 ^ w) → ∀ k < n,
    dg w (∑ k ∈ range n, g k * 2 ^ (w * k)) k = g k := by
  intro n
  induction n with
  | zero => intro _ _ k hk; exact absurd hk (Nat.not_lt_zero _)
  | succ n ih =>
    intro g hg k hk
    rw [sum_shift]
    cases k with
    | zero =>
      rw [dg, mul_zero, pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hg 0)]
    | succ k =>
      rw [dg_succ, Nat.add_mul_div_left _ _ (Nat.two_pow_pos w), Nat.div_eq_of_lt (hg 0), zero_add]
      exact ih (fun k => g (k + 1)) (fun k => hg _) k (by omega)

theorem sum_lt_pow {w : ℕ} (n : ℕ) (g : ℕ → ℕ) (hg : ∀ k, g k < 2 ^ w) :
    ∑ k ∈ range n, g k * 2 ^ (w * k) < 2 ^ (w * n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add, mul_one, pow_add]
    have := Nat.mul_le_mul_right (2 ^ (w * n)) (Nat.succ_le_of_lt (hg n))
    rw [Nat.succ_mul, mul_comm (2 ^ w)] at this
    omega

/-- What the test of the digits gives: a number with `M` digits, all below `2 ^ v`. -/
structure Fits (w v M S : ℕ) : Prop where
  /-- the digits -/
  lt : ∀ k, dg w S k < 2 ^ v
  /-- the number is the sum of its digits -/
  sum : ∑ k ∈ range M, dg w S k * 2 ^ (w * k) = S

theorem fits_of_land {w v M S : ℕ} (hv : v ≤ w)
    (h : Nat.beq (Nat.land S (digSum w (fun _ => Nat.pred (Nat.pow 2 v)) M)) S = true) :
    Fits w v M S := by
  have h1 : S &&& ((2 ^ v - 1) * ∑ k ∈ range M, (2 ^ w) ^ k * 1) * 2 ^ (w * 0) = S := by
    have h2 : S &&& (digSum w (fun _ => 2 ^ v - 1) M) = S := Nat.eq_of_beq_eq_true h
    rw [digSum_eq] at h2
    rw [mul_zero, pow_zero, mul_one, mul_sum]
    simpa only [mul_one, ← pow_mul] using h2
  simp only [mul_one] at h1
  obtain ⟨g, hg, hS⟩ := QED.Quadrature.Residual.digits_of_land hv h1
  have hw : ∀ k, g k < 2 ^ w := fun k => (hg k).trans_le (Nat.pow_le_pow_right two_pos hv)
  have hS' : S = ∑ k ∈ range M, g k * 2 ^ (w * k) := by
    conv_lhs => rw [hS]
    simp only [zero_add, ← pow_mul]
  have h3 (k : ℕ) (hk : k < M) : dg w S k = g k := by rw [hS']; exact dg_sum M g hw k hk
  refine ⟨fun k => ?_, ?_⟩
  · by_cases hk : k < M
    · rw [h3 k hk]; exact hg k
    · have h4 : S < 2 ^ (w * k) := (hS' ▸ sum_lt_pow M g hw).trans_le
        (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left w (not_lt.1 hk)))
      rw [dg, Nat.div_eq_of_lt h4, Nat.zero_mod]
      positivity
  · conv_rhs => rw [hS']
    exact sum_congr rfl fun k hk => by rw [h3 k (mem_range.1 hk)]

/-! ### The numbers of `u + X u'` -/

/-- The masks. -/
def masks (w n T : ℕ) : List ℕ := Nat.rec [] (fun t l => bitMask w n t :: l) T

/-- The result of `slopeK`. -/
def slopeL (u : ℕ) (ms : List ℕ) (a : ℕ) : ℕ := ms.foldl (fun a m => 2 * a + (u &&& m) - u) a

theorem slopeK_eq (u : ℕ) (c : ℕ → Bool) : ∀ (ms : List ℕ) (a : ℕ),
    slopeK u ms a c = c (slopeL u ms a)
  | [], _ => rfl
  | m :: ms, a => by
    change bindN _ (fun a => slopeK u ms a c) = _
    rw [bindN_eq, slopeK_eq u c ms]
    rfl

theorem withMasks_eq {β : Type} (w n : ℕ) : ∀ (T : ℕ) (f : List ℕ → β),
    withMasks w n T f = f (masks w n T)
  | 0, _ => rfl
  | T + 1, f => by
    change bindN _ (fun m => withMasks w n T fun l => f (m :: l)) = _
    rw [bindN_eq, withMasks_eq w n T]
    rfl

theorem land_bitMask {w v M S : ℕ} (h : Fits w v M S) (t : ℕ) :
    S &&& bitMask w M t = ∑ k ∈ range M, (k >>> t % 2 * dg w S k) * 2 ^ (w * k) := by
  have hw (k : ℕ) : dg w S k < 2 ^ w := Nat.mod_lt _ (Nat.two_pow_pos w)
  have h1 : 0 < 2 ^ w := Nat.two_pow_pos w
  have h2 (k : ℕ) : k >>> t % 2 = 0 ∨ k >>> t % 2 = 1 := Nat.mod_two_eq_zero_or_one _
  have h3 : bitMask w M t = ∑ k ∈ range M, (k >>> t % 2 * (2 ^ w - 1)) * 2 ^ (w * k) :=
    digSum_eq _ _ _
  have e (f : ℕ → ℕ) : ∑ k ∈ range M, f k * 2 ^ (w * k) = ∑ k ∈ range M, (2 ^ w) ^ k * f k :=
    sum_congr rfl fun k _ => by rw [pow_mul, mul_comm]
  conv_lhs => rw [← h.sum, h3, e, e]
  rw [land_sum M _ _ hw fun k => by rcases h2 k with h | h <;> rw [h] <;> omega, e]
  refine sum_congr rfl fun k _ => ?_
  congr 1
  rcases h2 k with h | h
  · rw [h, zero_mul, zero_mul, Nat.and_zero]
  · rw [h, one_mul, one_mul, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (hw k)]

theorem slopeL_eq {w v M S T : ℕ} (h : Fits w v M S) (hT : M ≤ 2 ^ T) :
    slopeL S (masks w M T) S = ∑ k ∈ range M, ((k + 1) * dg w S k) * 2 ^ (w * k) := by
  have key : ∀ T, slopeL S (masks w M T)
      (∑ k ∈ range M, ((k >>> T + 1) * dg w S k) * 2 ^ (w * k)) =
        ∑ k ∈ range M, ((k + 1) * dg w S k) * 2 ^ (w * k) := by
    intro T
    induction T with
    | zero => simp [masks, slopeL]
    | succ T ih =>
      rw [← ih]
      change slopeL S (masks w M T) (2 * _ + (S &&& bitMask w M T) - S) = _
      congr 1
      refine Nat.sub_eq_of_eq_add ?_
      refine Eq.trans ?_ (congrArg (_ + ·) h.sum)
      rw [land_bitMask h, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun k _ => ?_
      have h1 : 2 * (k >>> (T + 1)) + k >>> T % 2 = k >>> T := by
        rw [Nat.shiftRight_succ]; omega
      conv_rhs => rw [← h1]
      ring
  rw [← key T]
  congr 1
  conv_lhs => rw [← h.sum]
  refine sum_congr rfl fun k hk => ?_
  rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt ((mem_range.1 hk).trans_le hT), zero_add, one_mul]

/-! ### The polynomials -/

/-- The polynomial with the digits of `S` as coefficients. -/
def dpol (w M S : ℕ) : ℤ[X] := ∑ k ∈ range M, C (dg w S k : ℤ) * X ^ k

/-- **The polynomial with the wide number `S`**, where `low` contains the offsets. -/
def upol (w M low S : ℕ) : ℤ[X] := dpol w M S - dpol w M low

theorem coeff_dpol (w M S k : ℕ) : (dpol w M S).coeff k = if k < M then (dg w S k : ℤ) else 0 := by
  simp [dpol, finsetSum_coeff, coeff_X_pow]

theorem eval_dpol {w v M S : ℕ} (h : Fits w v M S) : (dpol w M S).eval (2 ^ w) = S := by
  conv_rhs => rw [← h.sum]
  simp [dpol, eval_finsetSum, pow_mul]

theorem eval_dpol_slope {w v M S T : ℕ} (h : Fits w v M S) (hT : M ≤ 2 ^ T) :
    (dpol w M S + X * derivative (dpol w M S)).eval (2 ^ w) =
      ((slopeL S (masks w M T) S : ℕ) : ℤ) := by
  rw [slopeL_eq h hT, dpol, derivative_sum, mul_sum, ← sum_add_distrib, eval_finsetSum]
  push_cast
  refine sum_congr rfl fun k _ => ?_
  rcases k with _ | k
  · simp
  · simp only [derivative_C_mul_X_pow, eval_add, eval_mul, eval_C, eval_pow, eval_X,
      Nat.add_sub_cancel]
    push_cast; ring

variable {w v M low S T : ℕ}

theorem upol_self (w M low : ℕ) : upol w M low low = 0 := sub_self _

theorem eval_upol (hl : Fits w v M low) (h : Fits w v M S) :
    (upol w M low S).eval (2 ^ w) = (S : ℤ) - low := by
  rw [upol, eval_sub, eval_dpol h, eval_dpol hl]

theorem eval_upol_slope (hT : M ≤ 2 ^ T) (hl : Fits w v M low) (h : Fits w v M S) :
    (upol w M low S + X * derivative (upol w M low S)).eval (2 ^ w) =
      (slopeL S (masks w M T) S : ℤ) - slopeL low (masks w M T) low := by
  rw [← eval_dpol_slope h hT, ← eval_dpol_slope hl hT, ← eval_sub, upol, derivative_sub]
  congr 1
  ring

theorem coeff_upol_le (hl : Fits w v M low) (h : Fits w v M S) (k : ℕ) :
    |(upol w M low S).coeff k| ≤ 2 ^ v := by
  have h1 : (dg w S k : ℤ) < 2 ^ v := by exact_mod_cast h.lt k
  have h2 : (dg w low k : ℤ) < 2 ^ v := by exact_mod_cast hl.lt k
  rw [upol, coeff_sub, coeff_dpol, coeff_dpol, abs_le]
  split_ifs
  · constructor <;> omega
  · have : (0 : ℤ) < 2 ^ v := by positivity
    constructor <;> omega

theorem coeff_upol_eq_zero {k : ℕ} (hk : M ≤ k) : (upol w M low S).coeff k = 0 := by
  rw [upol, coeff_sub, coeff_dpol, coeff_dpol, ite_eq_right (by omega), ite_eq_right (by omega),
    sub_zero]

/-- The coefficients of `X p'`, if `p` has at most `M` coefficients. -/
theorem coeff_X_mul_derivative_le {p : ℤ[X]} {q : ℤ} (h : ∀ k, |p.coeff k| ≤ q)
    (h0 : ∀ k, M ≤ k → p.coeff k = 0) (k : ℕ) : |(X * derivative p).coeff k| ≤ M * q := by
  have hq : 0 ≤ q := (abs_nonneg _).trans (h 0)
  rcases k with _ | k
  · simp only [mul_coeff_zero, coeff_X_zero, zero_mul, abs_zero]; positivity
  · rw [coeff_X_mul, coeff_derivative]
    by_cases hk : M ≤ k + 1
    · rw [h0 _ hk, zero_mul, abs_zero]; positivity
    · have h3 : |((k : ℤ) + 1)| ≤ M := by rw [abs_of_nonneg (by positivity)]; omega
      rw [abs_mul, mul_comm]
      exact mul_le_mul h3 (h _) (abs_nonneg _) (by positivity)

end

end QED.FourLoop.Passage.Leg
