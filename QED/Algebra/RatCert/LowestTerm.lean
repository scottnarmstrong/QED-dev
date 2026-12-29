/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.RatCert.CoefficientSize
public import QED.Algebra.RowCert.Num

/-!
# The lowest term of a polynomial from its value at one point

A polynomial in `z` and `e` with small coefficients is known from its value at `z = 2 ^ B` and
`e = 2 ^ F`. `eq_lowest_add_of_dvd` finds its lowest term: if the value of `P - e ^ n t` is
divisible by `2 ^ (F (n + 1))`, then `P` is `e ^ n t` plus a multiple of `e ^ (n + 1)`.
-/

@[expose] public section

namespace QED.Algebra.RatCert

open Polynomial Finset
open QED.Algebra.RowCert (Pol2 ev)

/-- **Signed lanes.** Numbers below `2 ^ L` in absolute value are zero, if their sum in lanes of `L`
bits is divisible by `2 ^ (L n)`. -/
private theorem lanes_eq_zero_of_dvd {L : ℕ} : ∀ {n : ℕ} {c : ℕ → ℤ}, (∀ k < n, |c k| < 2 ^ L) →
    (2 : ℤ) ^ (L * n) ∣ ∑ k ∈ range n, c k * 2 ^ (L * k) → ∀ k < n, c k = 0
  | 0, _, _, _, k, hk => absurd hk k.not_lt_zero
  | n + 1, c, hc, h, k, hk => by
    have h1 : ∑ k ∈ range (n + 1), c k * 2 ^ (L * k) =
        c 0 + 2 ^ L * ∑ k ∈ range n, c (k + 1) * 2 ^ (L * k) := by
      rw [Finset.sum_range_succ', add_comm, Finset.mul_sum]
      simp only [Nat.mul_zero, pow_zero, mul_one, Nat.mul_succ, pow_add]
      exact congrArg _ (Finset.sum_congr rfl fun _ _ => by ring)
    rw [h1, Nat.mul_succ, pow_add, mul_comm ((2 : ℤ) ^ (L * n))] at h
    have h2 : c 0 = 0 := Int.eq_zero_of_abs_lt_dvd
      ((dvd_add_left (Dvd.intro _ rfl)).1 ((Dvd.intro _ rfl).trans h)) (hc 0 n.succ_pos)
    rw [h2, zero_add] at h
    cases k with
    | zero => exact h2
    | succ k =>
      have h3 := (mul_dvd_mul_iff_left (pow_ne_zero L two_ne_zero)).1 h
      have h4 := lanes_eq_zero_of_dvd (fun k hk => hc (k + 1) (Nat.succ_lt_succ hk)) h3
      exact h4 k (Nat.lt_of_succ_lt_succ hk)

/-- The powers from `n` on do not change the value of a polynomial modulo `y ^ n`. -/
theorem pow_dvd_ev_sub (P : Pol2) (x y : ℤ) (n : ℕ) :
    y ^ n ∣ ev x y P - ∑ j ∈ range n, (P.coeff j).eval x * y ^ j := by
  have h1 : (X : Pol2) ^ n ∣ P - ∑ j ∈ range n, monomial j (P.coeff j) := by
    refine X_pow_dvd_iff.2 fun j hj => ?_
    rw [coeff_sub, finsetSum_coeff, Finset.sum_eq_single j, coeff_monomial_same, sub_self]
    · exact fun i _ hi => coeff_monomial_of_ne _ hi.symm
    · exact fun h => absurd (mem_range.2 hj) h
  obtain ⟨q, hq⟩ := h1
  refine ⟨ev x y q, ?_⟩
  have h2 := congrArg (ev x y) hq
  have h3 : ev x y (X : Pol2) = y := RowCert.ev_py x y
  rw [map_sub, map_sum, map_mul, map_pow, h3] at h2
  rw [← h2]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [RowCert.ev_monomial, Int.castRingHom_int, eval₂_id]

/-- **One point is enough.** If the value of `P - e ^ n t` at `z = 2 ^ B` and `e = 2 ^ F` is
divisible by `2 ^ (F (n + 1))`, and the coefficients are small, then `t` is the lowest coefficient
of `P`, at the order `n`. -/
theorem eq_lowest_add_of_dvd {P : Pol2} {t : ℤ[X]} {B F n : ℕ}
    (h : (2 : ℤ) ^ (F * (n + 1)) ∣ ev ((2 ^ B : ℕ) : ℤ) (2 ^ F) (P - X ^ n * C t))
    (h1 : ∀ i ≤ n, sizeAt (2 ^ B) ((P - X ^ n * C t).coeff i) < 2 ^ F)
    (h2 : ∀ i ≤ n, sizeAt 1 ((P - X ^ n * C t).coeff i) < 2 ^ B - 1) :
    ∃ q : Pol2, P = X ^ n * C t + X ^ (n + 1) * q := by
  set W : Pol2 := P - X ^ n * C t with hW
  have h3 : ∀ i < n + 1, (W.coeff i).eval ((2 ^ B : ℕ) : ℤ) = 0 := by
    refine lanes_eq_zero_of_dvd (L := F) (fun i hi => ?_) ?_
    · rw [Int.abs_eq_natAbs]
      exact_mod_cast (natAbs_eval_le_sizeAt (2 ^ B) (W.coeff i)).trans_lt
        (h1 i (Nat.lt_succ_iff.1 hi))
    · have h4 := pow_dvd_ev_sub W ((2 ^ B : ℕ) : ℤ) (2 ^ F) (n + 1)
      rw [← pow_mul] at h4
      have h5 := (dvd_sub_right h).1 h4
      simpa only [← pow_mul] using h5
  have h4 : (X : Pol2) ^ (n + 1) ∣ W := by
    refine X_pow_dvd_iff.2 fun i hi => ?_
    refine eq_zero_of_eval_eq_zero (h3 i hi) ?_
    rw [Int.natAbs_natCast]
    exact h2 i (Nat.lt_succ_iff.1 hi)
  obtain ⟨q, hq⟩ := h4
  exact ⟨q, by rw [← hq, hW]; ring⟩

end QED.Algebra.RatCert

end
