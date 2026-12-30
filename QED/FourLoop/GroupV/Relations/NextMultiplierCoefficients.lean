/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Relations.NextScaledMultipliers

/-!
# The coefficients of a multiplier, 24 orders

A closing record stores the numerators of its 32 rows as one number, with few bits for each.
`zd_multipliers` says what the coefficients of the row `r` are: the factor to the common denominator
times the stored numerators without their bias.
-/

open Finset

@[expose] public section

namespace QED.FourLoop.GroupV.Relations.Next

/-- The number without its tag. -/
private theorem tag_div (z s : ℕ) : (z * 2 ^ (64 + s) + 1) / 2 ^ 64 = z * 2 ^ s := by
  have e : z * 2 ^ (64 + s) + 1 = 1 + z * 2 ^ s * 2 ^ 64 := by
    rw [pow_add]; ring
  rw [e, Nat.add_mul_div_right _ _ (Nat.two_pow_pos 64), Nat.div_eq_of_lt (by norm_num),
    Nat.zero_add]

/-- **The coefficients of a multiplier**: the factor `S` times the stored numerators without their
bias. -/
private theorem scalingZD_multiplier (w c k m b S M o i : ℕ) (hc : c + 1 ≤ w) (hb : 1 ≤ b)
    (hw : b ≤ w) (hS : S * 2 ^ (b - 1) ≤ 2 ^ c) (hi : i < k + m) :
    scalingZD w c (k + m)
        (multiplier M (rowMask w b (w * m)) S (biasCorrection w b (w * m) S)
          (lowBits (w * m)) (64 + w * k) o) i =
      (S : ℤ) * if i < k then 0 else
        (((M >>> o &&& ∑ j ∈ range m, (2 ^ b - 1) * 2 ^ (w * j)) / 2 ^ (w * (i - k)) % 2 ^ w : ℕ) :
          ℤ) - 2 ^ (b - 1) := by
  have hbw : (2 : ℕ) ^ b - 1 < 2 ^ w :=
    lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos b) one_pos) (Nat.pow_le_pow_right two_pos hw)
  obtain ⟨f, hf, hmask⟩ := land_mask w (2 ^ b - 1) m (M >>> o) hbw
  have hdig (u : ℕ) (hu : u < m) :
      (∑ j ∈ range m, f j * 2 ^ (w * j)) / 2 ^ (w * u) % 2 ^ w = f u := by
    have h := digit_of_sum w m 0 f (fun j => (hf j).trans_lt hbw) u hu
    rwa [zero_mul, add_zero] at h
  rw [multiplier_eq w m b S _ o M (by omega)]
  unfold scalingZD scalingBI
  rw [tag_div, hmask]
  have hA : 2 ^ b = 2 * 2 ^ (b - 1) := by rw [← pow_succ', Nat.sub_add_cancel hb]
  have hB : 2 ^ c < (2 : ℕ) ^ w := Nat.pow_lt_pow_right (by decide) (by omega)
  let d (j : ℕ) := f j * S + 2 ^ c - 2 ^ (b - 1) * S
  have hd (j : ℕ) : f j * S + 2 ^ c = d j + 2 ^ (b - 1) * S ∧ d j < 2 ^ w := by
    have h1 : (f j + 1) * S ≤ 2 * (2 ^ (b - 1) * S) := by
      rw [← mul_assoc, ← hA]
      exact Nat.mul_le_mul_right S (by have := hf j; have := Nat.two_pow_pos b; omega)
    have h2 : 2 * (2 : ℕ) ^ c ≤ 2 ^ w := by
      rw [← pow_succ']
      exact Nat.pow_le_pow_right two_pos hc
    rw [Nat.add_mul, one_mul] at h1
    rw [Nat.mul_comm S] at hS
    dsimp [d]
    rcases Nat.eq_zero_or_pos S with rfl | hSpos
    · simp only [Nat.mul_zero, zero_add, Nat.sub_zero, add_zero, true_and]
      exact hB
    · omega
  have hO : (∑ j ∈ range m, 2 ^ (w * j)) * 2 ^ (b - 1) * S ≤ 2 ^ (w * m + w) := by
    rw [mul_assoc, pow_add, mul_comm (2 ^ (b - 1)) S]
    refine Nat.mul_le_mul ?_ (hS.trans hB.le)
    have h := sum_digits_lt w m (fun _ => 1) fun _ => Nat.one_lt_two_pow (by omega)
    simpa only [one_mul] using h.le
  have e1 : (∑ j ∈ range m, f j * 2 ^ (w * j)) * S +
      (2 ^ (w * m + w) - (∑ j ∈ range m, 2 ^ (w * j)) * 2 ^ (b - 1) * S) +
      ∑ j ∈ range m, 2 ^ c * 2 ^ (w * j) =
      ∑ j ∈ range m, d j * 2 ^ (w * j) + 2 ^ w * 2 ^ (w * m) := by
    have e : (∑ j ∈ range m, f j * 2 ^ (w * j)) * S + ∑ j ∈ range m, 2 ^ c * 2 ^ (w * j) =
        ∑ j ∈ range m, d j * 2 ^ (w * j) +
          (∑ j ∈ range m, 2 ^ (w * j)) * 2 ^ (b - 1) * S := by
      rw [mul_assoc, Finset.sum_mul, Finset.sum_mul, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      linear_combination 2 ^ (w * j) * (hd j).1
    rw [pow_add] at hO ⊢
    rw [mul_comm (2 ^ w)]
    omega
  rcases Nat.lt_or_ge i k with hlow | hhigh
  · generalize (∑ j ∈ range m, f j * 2 ^ (w * j)) * S +
        (2 ^ (w * m + w) - (∑ j ∈ range m, 2 ^ (w * j)) * 2 ^ (b - 1) * S) = y at e1 ⊢
    have e2 : y % 2 ^ (w * m) * 2 ^ (w * k) + ∑ j ∈ range (k + m), 2 ^ c * 2 ^ (w * j) =
        ∑ j ∈ range k, 2 ^ c * 2 ^ (w * j) +
          (y % 2 ^ (w * m) + ∑ j ∈ range m, 2 ^ c * 2 ^ (w * j)) * 2 ^ (w * k) := by
      rw [sum_range_add, Nat.add_mul, Finset.sum_mul, add_left_comm]
      congr 2
      refine sum_congr rfl fun j _ => ?_
      rw [Nat.mul_add, pow_add]; ring
    rw [e2, digit_of_sum w k _ (fun _ => 2 ^ c) (fun _ => hB) i hlow, ite_eq_left hlow, mul_zero]
    push_cast
    exact sub_self _
  · obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hhigh
    rw [ite_eq_right (Nat.not_lt.mpr hhigh), Nat.add_sub_cancel_left, hdig u (by omega)]
    generalize (∑ j ∈ range m, f j * 2 ^ (w * j)) * S +
        (2 ^ (w * m + w) - (∑ j ∈ range m, 2 ^ (w * j)) * 2 ^ (b - 1) * S) = y at e1 ⊢
    have e2 : y % 2 ^ (w * m) * 2 ^ (w * k) + ∑ j ∈ range (k + m), 2 ^ c * 2 ^ (w * j) =
        ∑ j ∈ range k, 2 ^ c * 2 ^ (w * j) +
          (y % 2 ^ (w * m) + ∑ j ∈ range m, 2 ^ c * 2 ^ (w * j)) * 2 ^ (w * k) := by
      rw [sum_range_add, Nat.add_mul, Finset.sum_mul, add_left_comm]
      congr 2
      refine sum_congr rfl fun j _ => ?_
      rw [Nat.mul_add, pow_add]; ring
    rw [e2, Nat.mul_add, pow_add, ← Nat.div_div_eq_div_mul,
      Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),
      Nat.div_eq_of_lt (sum_digits_lt w k (fun _ => 2 ^ c) fun _ => hB), Nat.zero_add,
      ← digit_add_mul w m (y / 2 ^ (w * m)) _ u (by omega), add_right_comm,
      Nat.mod_add_div' y, e1, digit_of_sum w m _ d (fun j => (hd j).2) u (by omega)]
    have hcast : (f u : ℤ) * (S : ℤ) + 2 ^ c = (d u : ℤ) + 2 ^ (b - 1) * (S : ℤ) := by
      exact_mod_cast (hd u).1
    linear_combination -hcast

/-- The mask for the numerators of one row as a sum. -/
theorem rowMask_eq (w b m : ℕ) (hw : 0 < w) :
    rowMask w b (w * m) = ∑ j ∈ range m, (2 ^ b - 1) * 2 ^ (w * j) := by
  have h : coefficientOnes w (w * m) = ∑ j ∈ range m, 2 ^ (w * j) := by
    have e := Nat.geomSum_eq (m := 2 ^ w) (Nat.one_lt_two_pow hw.ne') m
    simp only [← pow_mul] at e
    exact e.symm
  change coefficientOnes w (w * m) * (2 ^ b - 1) = _
  rw [h, Finset.sum_mul]
  exact sum_congr rfl fun _ _ => mul_comm _ _

/-- **The coefficients of the row `r` of a record**: the factor to the common denominator times the
stored numerators without their bias. -/
theorem zd_multipliers {N n g b k D M r j w c : ℕ} (hw : w = 5248) (hc : c = 5230) (hb : 1 ≤ b)
    (hbw : b ≤ w) (hk : k ≤ 24) (hS : N / D * 2 ^ (b - 1) ≤ 2 ^ c) (hr : r < 32) (hn : r < n)
    (hj : j < 24) :
    zd ((multipliers N n g b k D M).sel r) j = ((N / D : ℕ) : ℤ) * if j < k then 0 else
      (((M >>> rowStart g (w / g) (w * (24 - k)) r &&&
        ∑ i ∈ range (24 - k), (2 ^ b - 1) * 2 ^ (w * i)) / 2 ^ (w * (j - k)) % 2 ^ w : ℕ) : ℤ) -
          2 ^ (b - 1) := by
  have hrow (o : ℕ) := scalingZD_multiplier w c k (24 - k) b (N / D) M o j (by omega) hb hbw hS
    (by omega)
  rw [Nat.add_sub_of_le hk] at hrow
  have key : scalingZD w c 24 ((scalingMultipliers w 24 N n g b k D M).sel r) j = _ :=
    (congrArg (scalingZD w c 24 · j) (?_ : _ = multiplier M (rowMask w b (w * (24 - k)))
      (N / D) (biasCorrection w b (w * (24 - k)) (N / D)) (lowBits (w * (24 - k)))
        (64 + w * k) (rowStart g (w / g) (w * (24 - k)) r))).trans (hrow _)
  · rw [← key]
    subst hw hc
    rfl
  · have h1 : Nat.ble (r + 1) n = true := Nat.ble_eq_true_of_le hn
    have h2 (x : ℕ) : one (Nat.ble (r + 1) n) x = x := by rw [h1]; rfl
    unfold scalingMultipliers unpack
    cases Nat.beq n (nat_lit 32)
    · interval_cases r <;> exact h2 _
    · interval_cases r <;> rfl

end QED.FourLoop.GroupV.Relations.Next
