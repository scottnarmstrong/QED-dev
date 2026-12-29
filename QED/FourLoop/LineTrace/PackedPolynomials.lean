/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Tactic

/-! # Polynomials with small integer coefficients in one number

`W` bits for each coefficient, `D` coefficients. `Is W D v f`: the number `v` is the value of `f` at
`2 ^ W` modulo `2 ^ (W * D)`.

* `Is.unique`: **two polynomials of degree below `D` with the same number are equal** if their
  coefficients differ by less than `2 ^ W`;
* `dec W D v`: the polynomial of the number `v` with coefficients between `-2 ^ (W - 1)` and `2 ^ (W
  - 1)`;
* `Bdd B d f`: the degree is at most `d`, the coefficients at most `B` in absolute value. -/

@[expose] public section

open Finset Polynomial

namespace QED.FourLoop.LineTrace.Packed

/-- Digits of `W` bits: if a sum of digits below `2 ^ W` in absolute value is divisible by `2 ^ (W *
D)`, all digits are zero. -/
theorem digits_zero (W D : ℕ) (x : ℕ → ℤ) (hx : ∀ j < D, |x j| < 2 ^ W)
    (h : (2 ^ (W * D) : ℤ) ∣ ∑ j ∈ range D, x j * 2 ^ (W * j)) : ∀ j < D, x j = 0 := by
  induction D generalizing x with
  | zero => exact fun j hj => absurd hj (Nat.not_lt_zero j)
  | succ D ih =>
    have h1 : ∑ j ∈ range (D + 1), x j * 2 ^ (W * j) = 2 ^ W *
        (∑ j ∈ range D, x (j + 1) * 2 ^ (W * j)) + x 0 := by
      rw [sum_range_succ', mul_sum, mul_zero, pow_zero, mul_one]
      congr 1
      exact sum_congr rfl fun j _ => by rw [Nat.mul_succ, pow_add]; ring
    rw [h1, Nat.mul_succ, pow_add, mul_comm ((2 : ℤ) ^ (W * D))] at h
    have h0 : x 0 = 0 := by
      refine Int.eq_zero_of_abs_lt_dvd ?_ (hx 0 (Nat.succ_pos D))
      exact (dvd_add_right (dvd_mul_right _ _)).mp ((dvd_mul_right _ _).trans h)
    rw [h0, add_zero] at h
    have h2 := ih (fun j => x (j + 1)) (fun j hj => hx _ (Nat.succ_lt_succ hj))
      ((mul_dvd_mul_iff_left (by positivity)).mp h)
    intro j hj
    cases j with
    | zero => exact h0
    | succ j => exact h2 j (Nat.lt_of_succ_lt_succ hj)

/-! ### Bounded polynomials -/

/-- The degree is at most `d`, the coefficients are at most `B` in absolute value. -/
structure Bdd (B d : ℕ) (f : ℤ[X]) : Prop where
  deg : ∀ j, d < j → f.coeff j = 0
  le : ∀ j, |f.coeff j| ≤ B

variable {B B' d d' : ℕ} {f g : ℤ[X]}

theorem Bdd.mono (h : Bdd B d f) (hB : B ≤ B') (hd : d ≤ d') : Bdd B' d' f :=
  ⟨fun j hj => h.deg j (by omega), fun j => (h.le j).trans (by exact_mod_cast hB)⟩
theorem bdd_zero (B d : ℕ) : Bdd B d 0 := ⟨fun _ _ => coeff_zero _, fun j => by simp⟩
theorem Bdd.add (h : Bdd B d f) (h' : Bdd B' d g) : Bdd (B + B') d (f + g) :=
  ⟨fun j hj => by rw [coeff_add, h.deg j hj, h'.deg j hj, add_zero], fun j => by
    rw [coeff_add, Nat.cast_add]; exact (abs_add_le _ _).trans (add_le_add (h.le j) (h'.le j))⟩
theorem Bdd.neg (h : Bdd B d f) : Bdd B d (-f) :=
  ⟨fun j hj => by rw [coeff_neg, h.deg j hj, neg_zero], fun j => by
    rw [coeff_neg, abs_neg]; exact h.le j⟩
theorem Bdd.sub (h : Bdd B d f) (h' : Bdd B' d g) : Bdd (B + B') d (f - g) := by
  rw [sub_eq_add_neg]; exact h.add h'.neg
theorem Bdd.C_mul (h : Bdd B d f) (a : ℤ) : Bdd (a.natAbs * B) d (C a * f) :=
  ⟨fun j hj => by rw [coeff_C_mul, h.deg j hj, mul_zero], fun j => by
    rw [coeff_C_mul, abs_mul, Nat.cast_mul, Int.natCast_natAbs]
    exact mul_le_mul_of_nonneg_left (h.le j) (abs_nonneg _)⟩
theorem Bdd.X_mul (h : Bdd B d f) : Bdd B (d + 1) (X * f) := by
  refine ⟨fun j hj => ?_, fun j => ?_⟩
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
    rw [Nat.succ_eq_add_one, coeff_X_mul]; exact h.deg j (by omega)
  · cases j with
    | zero => rw [coeff_X_mul_zero, abs_zero]; exact Int.natCast_nonneg _
    | succ j => rw [coeff_X_mul]; exact h.le j

/-! ### The number of a polynomial -/

/-- The number `v` is the value of `f` at `2 ^ W`, modulo `2 ^ (W * D)`. -/
def Is (W D : ℕ) (v : ℕ) (f : ℤ[X]) : Prop := (v : ZMod (2 ^ (W * D))) =
    ((f.eval (2 ^ W) : ℤ) : ZMod (2 ^ (W * D)))

variable {W D : ℕ} {v v' : ℕ}

theorem is_zero : Is W D 0 0 := by rw [Is, eval_zero, Nat.cast_zero, Int.cast_zero]
theorem Is.add (h : Is W D v f) (h' : Is W D v' g) : Is W D (v + v') (f + g) := by
  rw [Is, eval_add, Nat.cast_add, Int.cast_add, h, h']
theorem Is.mod (h : Is W D v f) : Is W D (v % 2 ^ (W * D)) f := by
  rw [Is, ZMod.natCast_mod]; exact h

/-- **The polynomial is unique.** -/
theorem Is.unique (h : Is W D v f) (h' : Is W D v g) (hf : ∀ j, D ≤ j → f.coeff j = 0)
    (hg : ∀ j, D ≤ j → g.coeff j = 0) (hb : ∀ j < D, |f.coeff j - g.coeff j| < 2 ^ W) : f = g := by
  have h1 : (((f - g).eval (2 ^ W) : ℤ) : ZMod (2 ^ (W * D))) = 0 := by
    rw [eval_sub, Int.cast_sub, ← h, ← h', sub_self]
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h1
  have h2 : (f - g).natDegree < D + 1 := by
    refine Nat.lt_succ_of_le (natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_)
    rw [coeff_sub, hf j (by omega), hg j (by omega), sub_zero]
  have h3 : (f - g).eval (2 ^ W) = ∑ j ∈ range D, (f - g).coeff j * 2 ^ (W * j) := by
    rw [eval_eq_sum_range' h2, sum_range_succ, coeff_sub, hf D le_rfl, hg D le_rfl, sub_zero,
        zero_mul, add_zero]
    exact sum_congr rfl fun j _ => by rw [← pow_mul]
  rw [h3] at h1
  have h4 := digits_zero W D (fun j => (f - g).coeff j) (fun j hj => by
    rw [coeff_sub]; exact hb j hj)
    (by exact_mod_cast h1)
  ext j
  by_cases hj : j < D
  · have := h4 j hj
    rwa [coeff_sub, sub_eq_zero] at this
  · rw [hf j (by omega), hg j (by omega)]

theorem Is.unique' {n : ℕ} (h : Is W (n + 1) v f) (h' : Is W (n + 1) v g) (hf : Bdd B n f)
    (hg : Bdd B' n g)
    (hb : B + B' < 2 ^ W) : f = g := by
  refine h.unique h' (fun j hj => hf.deg j hj) (fun j hj => hg.deg j hj) fun j _ => ?_
  have h1 := abs_sub (f.coeff j) (g.coeff j)
  have h2 := hf.le j
  have h3 := hg.le j
  have h4 : ((B : ℤ) + B') < 2 ^ W := by exact_mod_cast hb
  omega

/-! ### The polynomial of a number -/

/-- The digits of `n` with `W` bits. -/
noncomputable def ofDigits (W : ℕ) : ℕ → ℕ → ℤ[X]
  | 0, _ => 0
  | D + 1, n => C ((n % 2 ^ W : ℕ) : ℤ) + X * ofDigits W D (n / 2 ^ W)

theorem coeff_ofDigits (W D n j : ℕ) :
    (ofDigits W D n).coeff j = if j < D then ((n / 2 ^ (W * j) % 2 ^ W : ℕ) : ℤ) else 0 := by
  induction D generalizing n j with
  | zero => rw [ofDigits, coeff_zero, ite_eq_right (Nat.not_lt_zero j)]
  | succ D ih =>
    cases j with
    | zero => rw [ofDigits, coeff_add, coeff_C_zero, coeff_X_mul_zero, add_zero,
          ite_eq_left (Nat.succ_pos D), mul_zero,
        pow_zero, Nat.div_one]
    | succ j =>
      rw [ofDigits, coeff_add, coeff_C_succ, coeff_X_mul, zero_add, ih, Nat.div_div_eq_div_mul,
          ← pow_add,
        show W + W * j = W * (j + 1) by ring]
      by_cases h : j < D
      · rw [ite_eq_left h, ite_eq_left (Nat.succ_lt_succ h)]
      · rw [ite_eq_right h, ite_eq_right fun h' => h (Nat.lt_of_succ_lt_succ h')]

theorem eval_ofDigits (W D n : ℕ) (hn : n < 2 ^ (W * D)) : (ofDigits W D n).eval (2 ^ W) = n := by
  induction D generalizing n with
  | zero =>
    have : n = 0 := by simpa using hn
    rw [this, ofDigits, eval_zero, Nat.cast_zero]
  | succ D ih =>
    have h : n / 2 ^ W < 2 ^ (W * D) := by
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
      exact hn
    rw [ofDigits, eval_add, eval_C, eval_mul, eval_X, ih _ h]
    exact_mod_cast Nat.mod_add_div n (2 ^ W)

/-- `2 ^ b` in each digit. -/
def bias (W b D : ℕ) : ℕ := ∑ j ∈ range D, 2 ^ (b + W * j)

theorem is_bias (W b D : ℕ) (D' : ℕ) : Is W D' (bias W b D) (∑ j ∈ range D, C (2 ^ b) * X ^ j) := by
  have : (∑ j ∈ range D, (C (2 ^ b) * X ^ j : ℤ[X])).eval (2 ^ W) = ((bias W b D : ℕ) : ℤ) := by
    rw [eval_finsetSum, bias, Nat.cast_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [eval_mul, eval_C, eval_pow, eval_X]
    push_cast
    rw [pow_add, pow_mul]
  rw [Is, this, Int.cast_natCast]

theorem coeff_bias (b D j : ℕ) : (∑ i ∈ range D, (C (2 ^ b) * X ^ i : ℤ[X])).coeff j = if j <
    D then 2 ^ b else 0 := by
  rw [finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [sum_ite_eq]
  simp only [mem_range]

/-- **The polynomial of a number**, with coefficients between `-2 ^ (W - 1)` and `2 ^ (W - 1)`. -/
noncomputable def dec (W D v : ℕ) : ℤ[X] :=
  ofDigits W D ((v + bias W (W - 1) D) % 2 ^ (W * D)) - ∑ j ∈ range D, C (2 ^ (W - 1)) * X ^ j

theorem is_ofDigits {n : ℕ} (hn : n < 2 ^ (W * D)) : Is W D n (ofDigits W D n) := by
  rw [Is, eval_ofDigits _ _ _ hn, Int.cast_natCast]

theorem is_dec (v : ℕ) : Is W D v (dec W D v) := by
  have h1 := is_ofDigits (W := W) (D := D) (Nat.mod_lt (v + bias W (W - 1) D) (by positivity))
  have h2 := is_bias W (W - 1) D D
  rw [Is, ZMod.natCast_mod, Nat.cast_add] at h1
  rw [Is, dec, eval_sub, Int.cast_sub, ← h1, ← h2, add_sub_cancel_right]

theorem bdd_dec {n : ℕ} (hW : 0 < W) (v : ℕ) : Bdd (2 ^ (W - 1)) n (dec W (n + 1) v) := by
  have h2 : (2 : ℤ) ^ W = 2 ^ (W - 1) + 2 ^ (W - 1) := by
    rw [← two_mul, ← pow_succ', Nat.sub_add_cancel hW]
  constructor
  · intro j hj
    rw [dec, coeff_sub, coeff_ofDigits, coeff_bias, ite_eq_right (by omega),
        ite_eq_right (by omega), sub_zero]
  · intro j
    rw [dec, coeff_sub, coeff_ofDigits, coeff_bias]
    split_ifs
    · have h1 : (((v + bias W (W - 1) (n + 1)) % 2 ^ (W * (n + 1)) / 2 ^ (W * j) % 2 ^ W : ℕ) : ℤ) <
          2 ^ W := by
        exact_mod_cast Nat.mod_lt _ (by positivity)
      have h3 := Int.natCast_nonneg ((v + bias W (W - 1) (n + 1)) % 2 ^ (W * (n + 1)) / 2 ^ (W * j)
          % 2 ^ W)
      push_cast at h1 h3 ⊢
      rw [abs_le]
      constructor <;> linarith
    · rw [sub_zero, abs_zero]; positivity

/-- **A polynomial with small coefficients is the polynomial of its number.** -/
theorem Is.dec_eq {n : ℕ} (hW : 0 < W) (h : Is W (n + 1) v f) (hf : Bdd B n f)
    (hB : B < 2 ^ (W - 1)) :
    dec W (n + 1) v = f := by
  refine (is_dec v).unique' h (bdd_dec hW v) hf ?_
  have h2 : 2 ^ W = 2 ^ (W - 1) + 2 ^ (W - 1) := by
    rw [← two_mul, ← pow_succ', Nat.sub_add_cancel hW]
  omega

theorem dec_zero {n : ℕ} (hW : 0 < W) : dec W (n + 1) 0 = 0 := is_zero.dec_eq hW (bdd_zero 0 n)
    (by positivity)

end QED.FourLoop.LineTrace.Packed
