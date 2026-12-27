/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Quadrature.ResidualPanel
public import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Group I(c), decimals: the passage from one panel to the next

The approximate solution on a panel is a list of codes in the variable `X`, `|X| ≤ 1`. Its values
at `X = 1` and at `X = -1` are sums of coefficients. `joinAll` compares the values at `X = 1` with
those of the next panel at `X = -1`, for all functions, with natural numbers; `join_sound` is the
inequality needed in `chain`. `exp_step` replaces the exponential in the error of a panel by a power
of `3`.
-/

@[expose] public section

open Finset Polynomial

open QED.Quadrature.Residual hiding val

local notation "val" => QED.Quadrature.Residual.val

namespace QED.FourLoop.DressedLoop.Num.Final

noncomputable section

/-- The sum of the coefficients. -/
def atOne (a : ℕ) (c : Code) : ℤ :=
  Nat.rec 0 (fun k s => Int.add s (coef a c k)) c.len

/-- The sum of the coefficients with alternating signs. -/
def atNeg (a : ℕ) (c : Code) : ℤ :=
  Nat.rec 0 (fun k s => cond (Nat.beq (Nat.mod k 2) 0) (Int.add s (coef a c k))
    (Int.sub s (coef a c k))) c.len

theorem atOne_eq (a : ℕ) (c : Code) : atOne a c = ∑ k ∈ range c.len, coef a c k := by
  unfold atOne
  induction c.len with
  | zero => rfl
  | succ n ih => rw [sum_range_succ, ← ih]; rfl

theorem atNeg_eq (a : ℕ) (c : Code) :
    atNeg a c = ∑ k ∈ range c.len, coef a c k * (-1) ^ k := by
  unfold atNeg
  induction c.len with
  | zero => rfl
  | succ n ih =>
    rw [sum_range_succ, ← ih]
    change cond (Nat.beq (n % 2) 0) (_ + coef a c n) (_ - coef a c n) = _
    rcases Nat.even_or_odd n with h | h
    · have h2 : Nat.beq (n % 2) 0 = true := by rw [Nat.even_iff.mp h]; rfl
      rw [h2, h.neg_one_pow, Bool.cond_true, mul_one]
    · have h2 : Nat.beq (n % 2) 0 = false := by rw [Nat.odd_iff.mp h]; rfl
      rw [h2, h.neg_one_pow, Bool.cond_false, mul_neg_one, sub_eq_add_neg]

theorem val_eq (a p : ℕ) (c : Code) (x : ℝ) :
    val a p c x = (∑ k ∈ range c.len, (coef a c k : ℝ) * x ^ k) / 2 ^ p := by
  rw [QED.Quadrature.Residual.val, poly, map_sum]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  rw [map_mul, map_pow, aeval_X, aeval_C]
  simp

theorem val_one (a p : ℕ) (c : Code) : val a p c 1 = atOne a c / 2 ^ p := by
  rw [val_eq, atOne_eq]; push_cast; simp

theorem val_neg_one (a p : ℕ) (c : Code) : val a p c (-1) = atNeg a c / 2 ^ p := by
  rw [val_eq, atNeg_eq]; push_cast; rfl

/-- The value at `X = 0` is the first coefficient. -/
theorem val_zero (a p : ℕ) (c : Code) (h : 0 < c.len) : val a p c 0 = coef a c 0 / 2 ^ p := by
  rw [val_eq, sum_eq_single_of_mem 0 (mem_range.mpr h) fun k _ hk => by
    rw [zero_pow hk, mul_zero], pow_zero, mul_one]

/-- **The test at the common end point of two panels**, for the first `N` functions. The errors
`U`, `u` and the values are counted in units of `2 ^ (-q)`. -/
def joinAll (a a' p p' q U u : ℕ) (P P' : List Code) (w w' : List ℕ) (N : ℕ) : Bool :=
  Nat.rec true (fun i s => and (Nat.ble
    (Nat.add (Nat.mul (w.getD i 0) U) (Int.natAbs (Int.sub
      (Int.mul (atOne a (P.getD i nil)) (Int.ofNat (Nat.pow 2 (Nat.sub q p))))
      (Int.mul (atNeg a' (P'.getD i nil)) (Int.ofNat (Nat.pow 2 (Nat.sub q p')))))))
    (Nat.mul (w'.getD i 0) u)) s) N

theorem join_sound {a a' p p' q U u N : ℕ} {P P' : List Code} {w w' : List ℕ} (hp : p ≤ q)
    (hp' : p' ≤ q) (h : joinAll a a' p p' q U u P P' w w' N = true) (i : Fin N) :
    (w.getD i 0 : ℝ) * (U / 2 ^ q) + |val a p (P.getD i nil) 1 - val a' p' (P'.getD i nil) (-1)| ≤
      (w'.getD i 0 : ℝ) * (u / 2 ^ q) := by
  have key : ∀ M, joinAll a a' p p' q U u P P' w w' M = true → ∀ i < M, w.getD i 0 * U +
      (atOne a (P.getD i nil) * ((2 ^ (q - p) : ℕ) : ℤ) -
        atNeg a' (P'.getD i nil) * ((2 ^ (q - p') : ℕ) : ℤ)).natAbs ≤ w'.getD i 0 * u := by
    intro M
    induction M with
    | zero => intro _ i hi; omega
    | succ N ih =>
      intro h
      have h' : (Nat.ble (w.getD N 0 * U + (atOne a (P.getD N nil) * ((2 ^ (q - p) : ℕ) : ℤ) -
          atNeg a' (P'.getD N nil) * ((2 ^ (q - p') : ℕ) : ℤ)).natAbs) (w'.getD N 0 * u) &&
            joinAll a a' p p' q U u P P' w w' N) = true := h
      rw [Bool.and_eq_true] at h'
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h1 | h1
      · exact ih h'.2 i h1
      · rw [h1]; exact Nat.le_of_ble_eq_true h'.1
  have h1 := key N h i i.2
  have h2 : (w.getD i 0 : ℝ) * U + |(atOne a (P.getD i nil) : ℝ) * 2 ^ (q - p) -
      atNeg a' (P'.getD i nil) * 2 ^ (q - p')| ≤ (w'.getD i 0 : ℝ) * u := by
    have h3 : ((w.getD i 0 * U + (atOne a (P.getD i nil) * ((2 ^ (q - p) : ℕ) : ℤ) -
      atNeg a' (P'.getD i nil) * ((2 ^ (q - p') : ℕ) : ℤ)).natAbs : ℕ) : ℝ) ≤
        ((w'.getD i 0 * u : ℕ) : ℝ) := Nat.cast_le.mpr h1
    push_cast [Nat.cast_natAbs] at h3
    exact h3
  have hq : (0 : ℝ) < 2 ^ q := by positivity
  have e1 : (2 : ℝ) ^ q = 2 ^ (q - p) * 2 ^ p := by rw [← pow_add, Nat.sub_add_cancel hp]
  have e2 : (2 : ℝ) ^ q = 2 ^ (q - p') * 2 ^ p' := by rw [← pow_add, Nat.sub_add_cancel hp']
  have e3 : val a p (P.getD i nil) 1 - val a' p' (P'.getD i nil) (-1) =
      ((atOne a (P.getD i nil) : ℝ) * 2 ^ (q - p) - atNeg a' (P'.getD i nil) * 2 ^ (q - p')) /
        2 ^ q := by
    rw [val_one, val_neg_one, sub_div]
    congr 1
    · rw [e1]; field_simp
    · rw [e2]; field_simp
  rw [e3, abs_div, abs_of_pos hq, ← mul_div_assoc, ← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right h2 hq.le

/-- The exponential in the error of a panel, for an exponent at most `c`. -/
theorem exp_step {L e U : ℝ} {c : ℕ} (hL : L ≤ c) (he : 0 ≤ e) (hU : 3 ^ c * e ≤ U) :
    Real.exp L * e ≤ U := by
  refine le_trans (mul_le_mul_of_nonneg_right ?_ he) hU
  calc Real.exp L ≤ Real.exp (c * 1) := Real.exp_le_exp.mpr (by rwa [mul_one])
    _ = Real.exp 1 ^ c := Real.exp_nat_mul 1 c
    _ ≤ 3 ^ c := pow_le_pow_left₀ (Real.exp_pos 1).le
        (by linarith [Real.exp_one_lt_d9]) c

end

end QED.FourLoop.DressedLoop.Num.Final

end
