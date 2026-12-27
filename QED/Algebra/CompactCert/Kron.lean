/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.CompactCert.Core
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Int.ModEq

/-!
# Integer polynomials in three variables, evaluated at one large point

The facts on which `QED.Algebra.CompactCert.Core` rests:

* `boxSum D E F a x y z` is the polynomial with the coefficients `a i j k`, for `i < D`, `j < E`,
  `k < F`, evaluated at a point of a commutative ring;
* if `2 |a i j k| < 2^W` and the value at `(2^W, 2^(W D), 2^(W D E))` is divisible by
  `2^(W D E F)`, then all coefficients vanish (`QED.Algebra.CompactCert.eq_zero_of_dvd`);
* the product of a polynomial in a box with an affine form (`boxSum_affine`).
-/

@[expose] public section

namespace QED.Algebra.CompactCert

open Finset

/-! ### One variable -/

/-- The value of a polynomial with coefficients below `X / 2` at `X` is below `X^n / 2`. -/
theorem two_abs_sum_lt {X : ℤ} (hX : 0 < X) (a : ℕ → ℤ) :
    ∀ n, (∀ i < n, 2 * |a i| < X) → 2 * |∑ i ∈ range n, a i * X ^ i| < X ^ n
  | 0, _ => by simp
  | n + 1, h => by
    have h1 := two_abs_sum_lt hX a n fun i hi => h i (hi.trans n.lt_succ_self)
    have h2 := h n n.lt_succ_self
    rw [sum_range_succ]
    have h3 := abs_add_le (∑ i ∈ range n, a i * X ^ i) (a n * X ^ n)
    have h4 : |a n * X ^ n| = |a n| * X ^ n := by rw [abs_mul, abs_of_pos (pow_pos hX n)]
    have h5 : (2 * |a n| + 1) * X ^ n ≤ X * X ^ n :=
      mul_le_mul_of_nonneg_right (by omega) (pow_pos hX n).le
    rw [pow_succ']
    linarith

/-- Uniqueness of the expansion with digits below `X / 2` in absolute value. -/
theorem eq_zero_of_sum_eq_zero {X : ℤ} (hX : 0 < X) :
    ∀ (n : ℕ) (a : ℕ → ℤ), (∀ i < n, 2 * |a i| < X) → ∑ i ∈ range n, a i * X ^ i = 0 →
      ∀ i < n, a i = 0
  | 0, _, _, _, i, hi => absurd hi i.not_lt_zero
  | n + 1, a, h, h0, i, hi => by
    rw [sum_range_succ'] at h0
    have e : ∑ k ∈ range n, a (k + 1) * X ^ (k + 1) = X * ∑ k ∈ range n, a (k + 1) * X ^ k := by
      rw [mul_sum]; exact sum_congr rfl fun k _ => by ring
    rw [e, pow_zero, mul_one] at h0
    have ha : a 0 = 0 := by
      refine Int.eq_zero_of_abs_lt_dvd (m := X) ⟨-∑ k ∈ range n, a (k + 1) * X ^ k, by
        linear_combination h0⟩ ?_
      have := h 0 n.succ_pos
      have := abs_nonneg (a 0)
      omega
    rw [ha, add_zero] at h0
    have h1 := (mul_eq_zero.1 h0).resolve_left hX.ne'
    rcases i with _ | i
    · exact ha
    · exact eq_zero_of_sum_eq_zero hX n (fun k => a (k + 1)) (fun k hk => h _ (by omega)) h1 i
        (by omega)

/-! ### Three variables -/

section Box

variable {K : Type*} [CommRing K]

/-- The polynomial with the coefficients `a i j k` in the box `D × E × F`, at the point
`(x, y, z)`. -/
def boxSum (D E F : ℕ) (a : ℕ → ℕ → ℕ → ℤ) (x y z : K) : K :=
  ∑ k ∈ range F, (∑ j ∈ range E, (∑ i ∈ range D, (a i j k : K) * x ^ i) * y ^ j) * z ^ k

/-- A polynomial with small coefficients whose value at the large point is divisible by the
modulus is zero. -/
theorem eq_zero_of_dvd {W D E F : ℕ} {a : ℕ → ℕ → ℕ → ℤ}
    (h : ∀ i < D, ∀ j < E, ∀ k < F, 2 * |a i j k| < 2 ^ W)
    (h0 : (2 : ℤ) ^ (W * D * E * F) ∣
      boxSum D E F a ((2 : ℤ) ^ W) (2 ^ (W * D)) (2 ^ (W * D * E))) :
    ∀ i < D, ∀ j < E, ∀ k < F, a i j k = 0 := by
  have p : ∀ n : ℕ, (0 : ℤ) < 2 ^ n := fun n => pow_pos two_pos n
  have b1 : ∀ j < E, ∀ k < F,
      2 * |∑ i ∈ range D, ((a i j k : ℤ) : ℤ) * ((2 : ℤ) ^ W) ^ i| < 2 ^ (W * D) :=
    fun j hj k hk => by
      rw [pow_mul]; exact two_abs_sum_lt (p W) _ D fun i hi => h i hi j hj k hk
  have b2 : ∀ k < F, 2 * |∑ j ∈ range E, (∑ i ∈ range D, ((a i j k : ℤ) : ℤ) *
      ((2 : ℤ) ^ W) ^ i) * ((2 : ℤ) ^ (W * D)) ^ j| < 2 ^ (W * D * E) := fun k hk => by
    rw [pow_mul 2 (W * D) E]; exact two_abs_sum_lt (p _) _ E fun j hj => b1 j hj k hk
  have b3 := two_abs_sum_lt (p (W * D * E)) _ F b2
  rw [← pow_mul] at b3
  have b4 : 2 * |boxSum D E F a ((2 : ℤ) ^ W) (2 ^ (W * D)) (2 ^ (W * D * E))| <
      2 ^ (W * D * E * F) := b3
  have e : boxSum D E F a ((2 : ℤ) ^ W) (2 ^ (W * D)) (2 ^ (W * D * E)) = 0 :=
    Int.eq_zero_of_abs_lt_dvd h0 (lt_of_le_of_lt (by
      have := abs_nonneg (boxSum D E F a ((2 : ℤ) ^ W) (2 ^ (W * D)) (2 ^ (W * D * E)))
      linarith) b4)
  intro i hi j hj k hk
  have e1 := eq_zero_of_sum_eq_zero (p _) F _ b2 e k hk
  have e2 := eq_zero_of_sum_eq_zero (p _) E _ (fun j hj => b1 j hj k hk) e1 j hj
  exact eq_zero_of_sum_eq_zero (p _) D _ (fun i hi => h i hi j hj k hk) e2 i hi

theorem boxSum_congr {D E F : ℕ} {a b : ℕ → ℕ → ℕ → ℤ} (x y z : K)
    (h : ∀ i < D, ∀ j < E, ∀ k < F, a i j k = b i j k) :
    boxSum D E F a x y z = boxSum D E F b x y z :=
  sum_congr rfl fun k hk => congrArg (· * z ^ k) <| sum_congr rfl fun j hj =>
    congrArg (· * y ^ j) <| sum_congr rfl fun i hi => by
      rw [h i (mem_range.1 hi) j (mem_range.1 hj) k (mem_range.1 hk)]

theorem boxSum_zero (D E F : ℕ) (x y z : K) : boxSum D E F (fun _ _ _ => 0) x y z = 0 := by
  simp [boxSum]

theorem boxSum_add (D E F : ℕ) (a b : ℕ → ℕ → ℕ → ℤ) (x y z : K) :
    boxSum D E F (fun i j k => a i j k + b i j k) x y z =
      boxSum D E F a x y z + boxSum D E F b x y z := by
  simp [boxSum, add_mul, sum_add_distrib]

theorem boxSum_smul (D E F : ℕ) (c : ℤ) (a : ℕ → ℕ → ℕ → ℤ) (x y z : K) :
    boxSum D E F (fun i j k => c * a i j k) x y z = c * boxSum D E F a x y z := by
  simp only [boxSum, mul_sum, sum_mul]
  refine sum_congr rfl fun k _ => sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  push_cast; ring

/-- The coefficients `a`, set to zero outside the box. -/
def ext (D E F : ℕ) (a : ℕ → ℕ → ℕ → ℤ) (i j k : ℕ) : ℤ :=
  if i < D ∧ j < E ∧ k < F then a i j k else 0

/-- The coefficients of `x p`. -/
def sh0 (a : ℕ → ℕ → ℕ → ℤ) (i j k : ℕ) : ℤ := if i = 0 then 0 else a (i - 1) j k

/-- The coefficients of `y p`. -/
def sh1 (a : ℕ → ℕ → ℕ → ℤ) (i j k : ℕ) : ℤ := if j = 0 then 0 else a i (j - 1) k

/-- The coefficients of `z p`. -/
def sh2 (a : ℕ → ℕ → ℕ → ℤ) (i j k : ℕ) : ℤ := if k = 0 then 0 else a i j (k - 1)

variable (D E F : ℕ) (a : ℕ → ℕ → ℕ → ℤ) (x y z : K)

theorem boxSum_ext :
    boxSum (D + 1) (E + 1) (F + 1) (ext D E F a) x y z = boxSum D E F a x y z := by
  unfold boxSum
  rw [sum_range_succ, sum_eq_zero (s := range (E + 1)), zero_mul, add_zero]
  · refine sum_congr rfl fun k hk => ?_
    rw [sum_range_succ, sum_eq_zero (s := range (D + 1)), zero_mul, add_zero]
    · refine congrArg (· * z ^ k) (sum_congr rfl fun j hj => ?_)
      rw [sum_range_succ]
      simp only [ext, mem_range] at *
      rw [ite_eq_right (by omega), Int.cast_zero, zero_mul, add_zero]
      refine congrArg (· * y ^ j) (sum_congr rfl fun i hi => ?_)
      rw [ite_eq_left ⟨mem_range.1 hi, hj, hk⟩]
    · intro i _
      rw [ext, ite_eq_right (by omega), Int.cast_zero, zero_mul]
  · intro j _
    rw [sum_eq_zero, zero_mul]
    intro i _
    rw [ext, ite_eq_right (by omega), Int.cast_zero, zero_mul]

theorem boxSum_sh0 : boxSum (D + 1) (E + 1) (F + 1) (sh0 (ext D E F a)) x y z =
    x * boxSum D E F a x y z := by
  rw [← boxSum_ext D E F a]
  simp only [boxSum, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [← mul_assoc, mul_sum]
  refine congrArg (· * z ^ k) (sum_congr rfl fun j _ => ?_)
  rw [← mul_assoc]
  refine congrArg (· * y ^ j) ?_
  rw [sum_range_succ', sum_range_succ, mul_add, mul_sum]
  simp only [sh0, ext, ite_true, Int.cast_zero, zero_mul, lt_irrefl, false_and, ite_false, mul_zero]
  refine congrArg (· + 0) (sum_congr rfl fun i _ => ?_)
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel]
  ring

theorem boxSum_sh1 : boxSum (D + 1) (E + 1) (F + 1) (sh1 (ext D E F a)) x y z =
    y * boxSum D E F a x y z := by
  rw [← boxSum_ext D E F a]
  simp only [boxSum, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [← mul_assoc]
  refine congrArg (· * z ^ k) ?_
  rw [sum_range_succ', sum_range_succ (fun j => (∑ i ∈ range (D + 1), (ext D E F a i j k : K) *
    x ^ i) * y ^ j) E, mul_add, mul_sum]
  simp only [sh1, ext, ite_true, Int.cast_zero, zero_mul, lt_irrefl, false_and, and_false,
    ite_false, mul_zero, sum_const_zero]
  refine congrArg (· + 0) (sum_congr rfl fun j _ => ?_)
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel]
  ring

theorem boxSum_sh2 : boxSum (D + 1) (E + 1) (F + 1) (sh2 (ext D E F a)) x y z =
    z * boxSum D E F a x y z := by
  rw [← boxSum_ext D E F a]
  simp only [boxSum]
  rw [sum_range_succ', sum_range_succ (fun k => (∑ j ∈ range (E + 1), (∑ i ∈ range (D + 1),
    (ext D E F a i j k : K) * x ^ i) * y ^ j) * z ^ k) F, mul_add, mul_sum]
  simp only [sh2, ext, ite_true, Int.cast_zero, zero_mul, lt_irrefl, and_false, ite_false,
    mul_zero, sum_const_zero]
  refine congrArg (· + 0) (sum_congr rfl fun k _ => ?_)
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel]
  ring

/-- The coefficients of the product of a polynomial with `c₀ + c₁ x + c₂ y + c₃ z`. -/
def affMul (c₀ c₁ c₂ c₃ : ℤ) (i j k : ℕ) : ℤ :=
  (c₀ * ext D E F a i j k + c₁ * sh0 (ext D E F a) i j k) +
    (c₂ * sh1 (ext D E F a) i j k + c₃ * sh2 (ext D E F a) i j k)

theorem boxSum_affMul (c₀ c₁ c₂ c₃ : ℤ) :
    boxSum (D + 1) (E + 1) (F + 1) (affMul D E F a c₀ c₁ c₂ c₃) x y z =
      (c₀ + c₁ * x + c₂ * y + c₃ * z) * boxSum D E F a x y z := by
  unfold affMul
  rw [boxSum_add, boxSum_add, boxSum_add, boxSum_smul, boxSum_smul, boxSum_smul, boxSum_smul,
    boxSum_ext, boxSum_sh0, boxSum_sh1, boxSum_sh2]
  ring

theorem abs_affMul_le {a : ℕ → ℕ → ℕ → ℤ} {B : ℤ} (hB : ∀ i j k, |a i j k| ≤ B) (h0 : 0 ≤ B)
    (c₀ c₁ c₂ c₃ : ℤ) (i j k : ℕ) :
    |affMul D E F a c₀ c₁ c₂ c₃ i j k| ≤ (|c₀| + |c₁| + |c₂| + |c₃|) * B := by
  have e : ∀ i j k, |ext D E F a i j k| ≤ B := fun i j k => by
    unfold ext; split_ifs
    · exact hB i j k
    · simpa using h0
  have m : ∀ c u : ℤ, |u| ≤ B → |c * u| ≤ |c| * B := fun c u hu => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hu (abs_nonneg c)
  have h1 := m c₀ _ (e i j k)
  have h2 := m c₁ (sh0 (ext D E F a) i j k) (by unfold sh0; split_ifs <;> simp [e, h0])
  have h3 := m c₂ (sh1 (ext D E F a) i j k) (by unfold sh1; split_ifs <;> simp [e, h0])
  have h4 := m c₃ (sh2 (ext D E F a) i j k) (by unfold sh2; split_ifs <;> simp [e, h0])
  unfold affMul
  have h5 := abs_add_le (c₀ * ext D E F a i j k + c₁ * sh0 (ext D E F a) i j k)
    (c₂ * sh1 (ext D E F a) i j k + c₃ * sh2 (ext D E F a) i j k)
  have h6 := abs_add_le (c₀ * ext D E F a i j k) (c₁ * sh0 (ext D E F a) i j k)
  have h7 := abs_add_le (c₂ * sh1 (ext D E F a) i j k) (c₃ * sh2 (ext D E F a) i j k)
  linarith

end Box

end QED.Algebra.CompactCert
