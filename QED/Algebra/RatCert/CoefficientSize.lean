/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Order.BigOperators.Group.List

/-!
# The size of the coefficients of a polynomial

`IsSize` is a size of the elements of a ring that is small for sums and products. The value of an
integer polynomial at `x`, with the absolute values of its coefficients, is such a size (`sizeAt`).

If a polynomial vanishes at the integer `x`, then the quotient by `X - x` has a sum of absolute
values of coefficients that is smaller by the factor `|x| - 1`. So a polynomial that vanishes at one
large integer and has small coefficients is zero (`eq_zero_of_eval_eq_zero`). This turns an identity
of polynomials into an identity of integers.
-/

@[expose] public section

namespace QED.Algebra.RatCert

open Polynomial

/-- A size of the elements of a ring: natural numbers that are small for sums and products. -/
structure IsSize {R : Type*} [CommRing R] (ν : R → ℕ) : Prop where
  zero : ν 0 = 0
  one : ν 1 = 1
  neg (a : R) : ν (-a) = ν a
  add_le (a b : R) : ν (a + b) ≤ ν a + ν b
  mul_le (a b : R) : ν (a * b) ≤ ν a * ν b

/-- The absolute value is a size of the integers. -/
private theorem isSize_natAbs : IsSize Int.natAbs :=
  ⟨rfl, rfl, Int.natAbs_neg, Int.natAbs_add_le, fun a b => (Int.natAbs_mul a b).le⟩

namespace IsSize

variable {R : Type*} [CommRing R] {ν : R → ℕ} (h : IsSize ν)
include h

/-- The size of a sum. -/
theorem sum_le {ι : Type*} (s : Finset ι) (f : ι → R) : ν (∑ i ∈ s, f i) ≤ ∑ i ∈ s, ν (f i) :=
  Finset.le_sum_of_subadditive ν h.zero.le h.add_le s f

/-- The size of a difference. -/
theorem sub_le (a b : R) : ν (a - b) ≤ ν a + ν b := by
  rw [sub_eq_add_neg, ← h.neg b]
  exact h.add_le _ _

/-- The size of a power. -/
theorem pow_le (a : R) (n : ℕ) : ν (a ^ n) ≤ ν a ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, h.one]
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (h.mul_le _ _).trans (Nat.mul_le_mul_right _ ih)

/-- **The sum of the sizes of the coefficients**, times powers of a number `x`, is a size of the
polynomials. -/
theorem polynomial (x : ℕ) : IsSize fun P : R[X] => ∑ i ∈ P.support, ν (P.coeff i) * x ^ i := by
  have h1 {P : R[X]} {s : Finset ℕ} (hs : P.support ⊆ s) :
      ∑ i ∈ P.support, ν (P.coeff i) * x ^ i = ∑ i ∈ s, ν (P.coeff i) * x ^ i :=
    Finset.sum_subset hs fun i _ hi => by rw [notMem_support_iff.1 hi, h.zero, Nat.zero_mul]
  have h2 (P Q : R[X]) : ∑ i ∈ (P + Q).support, ν ((P + Q).coeff i) * x ^ i ≤
      ∑ i ∈ P.support, ν (P.coeff i) * x ^ i + ∑ i ∈ Q.support, ν (Q.coeff i) * x ^ i := by
    rw [h1 support_add, h1 (Finset.subset_union_left (s₂ := Q.support)),
      h1 (Finset.subset_union_right (s₁ := P.support)), ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [coeff_add, ← Nat.add_mul]
    exact Nat.mul_le_mul_right _ (h.add_le _ _)
  refine ⟨by simp, ?_, fun P => by simp [h.neg], h2, fun P Q => ?_⟩
  · rw [h1 (s := {0}) (by rw [← C_1]; exact support_C_subset 1)]
    simp [h.one]
  · conv_lhs => rw [mul_eq_sum_sum]
    refine (Finset.le_sum_of_subadditive (fun P : R[X] => ∑ i ∈ P.support, ν (P.coeff i) * x ^ i)
      (by simp) h2 _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Polynomial.sum]
    refine (Finset.le_sum_of_subadditive (fun P : R[X] => ∑ i ∈ P.support, ν (P.coeff i) * x ^ i)
      (by simp) h2 _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [h1 (support_monomial_subset (i + j) _), Finset.sum_singleton, coeff_monomial_same, pow_add,
      Nat.mul_mul_mul_comm]
    exact Nat.mul_le_mul_right _ (h.mul_le _ _)

end IsSize

/-- The value of a polynomial at `x`, if each coefficient is replaced by its absolute value. For
`x = 1` it is the sum of the absolute values of the coefficients. -/
def sizeAt (x : ℕ) (P : ℤ[X]) : ℕ := ∑ i ∈ P.support, (P.coeff i).natAbs * x ^ i

/-- It is a size of the polynomials. -/
theorem isSize_sizeAt (x : ℕ) : IsSize (sizeAt x) := isSize_natAbs.polynomial x

/-- The value of a polynomial is not larger. -/
theorem natAbs_eval_le_sizeAt (x : ℕ) (P : ℤ[X]) : (P.eval (x : ℤ)).natAbs ≤ sizeAt x P := by
  rw [eval_eq_sum, Polynomial.sum]
  refine (isSize_natAbs.sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]

/-- The sum may go over any larger set. -/
theorem sizeAt_eq_sum {x : ℕ} {P : ℤ[X]} {s : Finset ℕ} (h : P.support ⊆ s) :
    sizeAt x P = ∑ i ∈ s, (P.coeff i).natAbs * x ^ i :=
  Finset.sum_subset h fun i _ hi => by simp [notMem_support_iff.1 hi]

/-- Division by `X - x` makes the coefficients smaller. -/
private theorem sizeAt_mul_X_sub_C (Q : ℤ[X]) (x : ℤ) :
    (x.natAbs - 1) * sizeAt 1 Q ≤ sizeAt 1 ((X - C x) * Q) := by
  obtain ⟨n, hn⟩ : ∃ n, Q.natDegree < n := ⟨_, Nat.lt_succ_self _⟩
  have h1 : sizeAt 1 Q = ∑ i ∈ Finset.range n, (Q.coeff i).natAbs := by
    simpa using sizeAt_eq_sum (x := 1) (supp_subset_range hn)
  have h2 : sizeAt 1 ((X - C x) * Q) =
      ∑ i ∈ Finset.range (n + 1), (((X - C x) * Q).coeff i).natAbs := by
    refine (sizeAt_eq_sum (x := 1) (s := Finset.range (n + 1)) (supp_subset_range
      (natDegree_mul_le.trans_lt ?_))).trans (by simp only [one_pow, Nat.mul_one])
    rw [natDegree_X_sub_C]
    omega
  have h3 : Q.coeff n = 0 := coeff_eq_zero_of_natDegree_lt hn
  have h4 : ∑ i ∈ Finset.range (n + 1), (x * Q.coeff i).natAbs = x.natAbs * sizeAt 1 Q := by
    rw [Finset.sum_range_succ, h3, h1, Finset.mul_sum]
    simp [Int.natAbs_mul]
  have h5 : ∑ i ∈ Finset.range (n + 1), ((X * Q).coeff i).natAbs = sizeAt 1 Q := by
    rw [Finset.sum_range_succ', h1]
    simp
  have h6 : x.natAbs * sizeAt 1 Q ≤ sizeAt 1 ((X - C x) * Q) + sizeAt 1 Q := by
    rw [← h4, h2, ← h5, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [sub_mul, coeff_sub, coeff_C_mul]
    omega
  rw [Nat.sub_mul, Nat.one_mul]
  omega

/-- **A polynomial with small coefficients that vanishes at a large integer is zero.** -/
theorem eq_zero_of_eval_eq_zero {x : ℤ} {P : ℤ[X]} (h : P.eval x = 0)
    (hP : sizeAt 1 P < x.natAbs - 1) : P = 0 := by
  obtain ⟨Q, rfl⟩ := dvd_iff_isRoot.2 h
  by_contra h1
  obtain ⟨i, hi⟩ := nonempty_support_iff.2 (right_ne_zero_of_mul h1)
  have h2 := Finset.single_le_sum (f := fun i => (Q.coeff i).natAbs * 1 ^ i)
    (fun _ _ => Nat.zero_le _) hi
  change _ ≤ sizeAt 1 Q at h2
  rw [one_pow, Nat.mul_one] at h2
  have h3 := (Nat.mul_le_mul_left (x.natAbs - 1) ((Nat.one_le_iff_ne_zero.2
    (Int.natAbs_ne_zero.2 (mem_support_iff.1 hi))).trans h2)).trans (sizeAt_mul_X_sub_C Q x)
  rw [Nat.mul_one] at h3
  exact absurd hP h3.not_gt

end QED.Algebra.RatCert

end
