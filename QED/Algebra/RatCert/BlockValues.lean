/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.RatCert.NumberLanes
public import QED.Algebra.RatCert.RowProducts
public import QED.Algebra.RatCert.Stored
import all QED.Algebra.RatCert.StoredBlock

/-!
# The value of a block of digits at powers of two

A block has rows of digits, and each row is a polynomial in `z`. The kernel puts the digits at the
places of `z = 2 ^ B` and `e = 2 ^ (B nz)`. The result is the value of the block at this point
(`blockValue_sub_bias`), as the difference of two numbers without signs.
-/

@[expose] public section

namespace QED.Algebra.RatCert.Replay

open Finset Polynomial

/-- The least `l` is large enough. -/
private theorem le_two_pow_levels {n : ℕ} (hn : n ≤ 2 ^ 20) : n ≤ 2 ^ levels n := by
  have h : ∀ k l : ℕ, n ≤ 2 ^ (l + k) → n ≤ 2 ^ (Nat.rec (motive := fun _ => ℕ → ℕ) (fun l => l)
      (fun _ ih l => Bool.rec (ih (Nat.succ l)) l (Nat.ble n (twoPow l))) k l : ℕ) := by
    intro k
    induction k with
    | zero => exact fun l h => h
    | succ k ih =>
      intro l h
      rcases h1 : Nat.ble n (twoPow l) with _ | _
      · simp only [h1]
        exact ih (l + 1) (by rwa [Nat.add_right_comm])
      · simp only [h1]
        exact Nat.le_of_ble_eq_true h1
  exact h 20 0 (by simpa using hn)

/-- The digits of `n` rows at larger distances. -/
private theorem spreadBlock_eq {w nz b z n y : ℕ} (hz : z ≤ nz) (hb : b ≤ w)
    (hy : y < 2 ^ (b * (z * n))) (hn : z * n ≤ 2 ^ 20) (hz0 : 0 < z) :
    spreadBlock ⟨w, nz⟩ ⟨b, z, levels (Nat.mul z n), levels n, y⟩ =
      ∑ r ∈ range n, ∑ i ∈ range z, packedLane b y (z * r + i) * 2 ^ (w * (nz * r + i)) := by
  have hn' : n ≤ 2 ^ levels n :=
    le_two_pow_levels ((Nat.le_mul_of_pos_left n hz0).trans hn)
  have hd (i : ℕ) : packedLane b y i < 2 ^ w :=
    (readDigit_lt b y i).trans_le (Nat.pow_le_pow_right Nat.zero_lt_two hb)
  have h1 : spread b w (levels (z * n)) y = packDigits w (z * n) (packedLane b y) := by
    refine (spread_eq hb (hy.trans_le (Nat.pow_le_pow_right Nat.zero_lt_two
      (Nat.mul_le_mul_left b (le_two_pow_levels hn))))).trans (pack_pad (le_two_pow_levels hn) ?_)
    exact fun i hi => readDigit_zero hy hi
  have h2 : packDigits w (z * n) (packedLane b y) < 2 ^ (w * z * 2 ^ levels n) := by
    refine (pack_lt fun i _ => hd i).trans_le (Nat.pow_le_pow_right Nat.zero_lt_two ?_)
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left w (Nat.mul_le_mul_left z hn')
  change spread (w * z) (w * nz) (levels n) (spread b w (levels (z * n)) y) = _
  rw [h1, spread_eq (Nat.mul_le_mul_left w hz) h2]
  have h3 (r : ℕ) : readDigit (w * z) (packDigits w (z * n) (packedLane b y)) r =
      packDigits w z fun i => packedLane b y (z * r + i) := by
    rw [readDigit, Nat.mul_assoc]
    exact pack_window hd (fun i hi => readDigit_zero hy hi) (z * r) z
  rw [pack_pad hn' fun r hr => ?_]
  · refine Finset.sum_congr rfl fun r _ => ?_
    rw [h3, packDigits, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Nat.mul_add, pow_add, Nat.mul_assoc w nz r]
    ring
  · rw [h3]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h4 : packedLane b y (z * r + i) = 0 :=
      readDigit_zero hy ((Nat.mul_le_mul_left z hr).trans (Nat.le_add_right _ _))
    simp only [h4, Nat.zero_mul]

/-- **The row `r` of a block** as a polynomial in `z`. -/
noncomputable def digitRow (b z y r : ℕ) : ℤ[X] :=
  ∑ i ∈ range z, Polynomial.C ((packedLane b y (z * r + i) : ℤ) - 2 ^ (b - 1)) * X ^ i

/-- The number of the offsets of a block. -/
theorem blockBias_eq {B nz b z : ℕ} (hb0 : 1 ≤ b) (hb : b ≤ B) (hz : z ≤ nz) (a : ℕ) :
    blockBias ⟨B, nz⟩ b z a =
      (∑ i ∈ range z, 2 ^ (b - 1) * 2 ^ (B * i)) * ∑ r ∈ range a, 2 ^ (B * nz * r) := by
  have hh : 2 ^ (b - 1) < 2 ^ B := Nat.pow_lt_pow_right Nat.one_lt_two (by omega)
  change copies (copies (2 ^ (b - 1)) B z) (B * nz) a = _
  have h1 : copies (2 ^ (b - 1)) B z = ∑ i ∈ range z, 2 ^ (b - 1) * 2 ^ (B * i) := repEq _ _ _ hh
  rw [h1, repEq, Finset.mul_sum]
  exact (pack_lt fun _ _ => hh).trans_le
    (Nat.pow_le_pow_right Nat.zero_lt_two (Nat.mul_le_mul_left B hz))

/-- The offsets do not reach the next row. -/
theorem blockBias_lt (B nz b z a : ℕ) : blockBias ⟨B, nz⟩ b z a < 2 ^ (B * nz * a) :=
  Nat.mod_lt _ (Nat.two_pow_pos _)

/-- **The value of a block** at `z = 2 ^ B` and `e = 2 ^ (B nz)`, the difference of two numbers
without signs. -/
theorem blockValue_sub_bias {B nz b z a y : ℕ} (hb0 : 1 ≤ b) (hb : b ≤ B) (hz0 : 1 ≤ z)
    (hz : z ≤ nz) (ha : z * a ≤ 2 ^ 20) (hy : y < 2 ^ (b * (z * a))) (t : ℕ) :
    (blockValue B nz b z a y t : ℤ) - (blockBias ⟨B, nz⟩ b z a + t) =
      ∑ r ∈ range a, (digitRow b z y r).eval ((2 ^ B : ℕ) : ℤ) * 2 ^ (B * nz * r) := by
  change ((spreadBlock ⟨B, nz⟩ ⟨b, z, levels (Nat.mul z a), levels a, y⟩ + t : ℕ) : ℤ) - _ = _
  rw [spreadBlock_eq hz hb hy ha hz0, blockBias_eq hb0 hb hz, Finset.mul_sum]
  push_cast
  rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [digitRow, eval_finsetSum, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eval_mul, eval_C, eval_pow, eval_X, Nat.mul_add, pow_add, pow_mul 2 B i, Nat.mul_assoc]
  ring

end QED.Algebra.RatCert.Replay

end
