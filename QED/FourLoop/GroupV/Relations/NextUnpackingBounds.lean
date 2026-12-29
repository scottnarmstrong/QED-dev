/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Relations.NextCancellation
public import QED.FourLoop.GroupV.Relations.NextUnpacking

/-!
# The size of the unpacked multipliers

Each multiplier that `multipliers` gives has the tag 1, and its 24 coefficients are at most
`2 ^ 2798` in absolute value, whatever the packed number `M` is: the numerators have `b` bits, and
`b` bits and the factor to the common denominator fit together. So the kernel has to test only
these few numbers of a record, and not its 32 multipliers.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.Relations.Next

open Finset

/-- A sum over digits of `w` bits, with the lowest digit written apart. -/
private theorem sum_digits_succ {R : Type*} [CommSemiring R] (w n : ℕ) (f : ℕ → R) :
    ∑ j ∈ range (n + 1), f j * 2 ^ (w * j) =
      f 0 + (∑ j ∈ range n, f (j + 1) * 2 ^ (w * j)) * 2 ^ w := by
  rw [sum_range_succ', Nat.mul_zero, pow_zero, mul_one, add_comm, Finset.sum_mul]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [Nat.mul_succ, pow_add, mul_assoc]

/-- The digits of a sum of numbers below `2 ^ w` times powers of `2 ^ w`. -/
private theorem digit_of_sum (w n t : ℕ) (d : ℕ → ℕ) (hd : ∀ j, d j < 2 ^ w) (i : ℕ) (hi : i < n) :
    (∑ j ∈ range n, d j * 2 ^ (w * j) + t * 2 ^ (w * n)) / 2 ^ (w * i) % 2 ^ w = d i := by
  induction n generalizing d i with
  | zero => omega
  | succ n ih =>
    have e : ∑ j ∈ range (n + 1), d j * 2 ^ (w * j) + t * 2 ^ (w * (n + 1)) =
        d 0 + (∑ j ∈ range n, d (j + 1) * 2 ^ (w * j) + t * 2 ^ (w * n)) * 2 ^ w := by
      rw [sum_digits_succ, Nat.mul_succ, pow_add]; ring
    rw [e]
    cases i with
    | zero =>
      rw [Nat.mul_zero, pow_zero, Nat.div_one, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hd 0)]
    | succ i =>
      rw [Nat.mul_succ, Nat.add_comm (w * i), pow_add, ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_right _ _ (Nat.two_pow_pos w), Nat.div_eq_of_lt (hd 0), Nat.zero_add]
      exact ih (fun j => d (j + 1)) (fun j => hd (j + 1)) i (by omega)

/-- A mask with the same bits in each digit cuts a number to digits that are not larger than it. -/
private theorem land_mask (w a n X : ℕ) (ha : a < 2 ^ w) :
    ∃ f : ℕ → ℕ, (∀ j, f j ≤ a) ∧
      X &&& (∑ j ∈ range n, a * 2 ^ (w * j)) = ∑ j ∈ range n, f j * 2 ^ (w * j) := by
  induction n generalizing X with
  | zero => exact ⟨fun _ => 0, fun _ => Nat.zero_le _, by simp⟩
  | succ n ih =>
    obtain ⟨f, hf, h⟩ := ih (X / 2 ^ w)
    refine ⟨fun j => if j = 0 then X % 2 ^ w &&& a else f (j - 1), fun j => ?_, ?_⟩
    · beta_reduce
      split_ifs
      · exact Nat.and_le_right
      · exact hf _
    · rw [sum_digits_succ w n fun _ => a, sum_digits_succ]
      conv_lhs => rw [(Nat.mod_add_div' X (2 ^ w)).symm]
      rw [land_lane w _ _ _ _ (Nat.mod_lt _ (Nat.two_pow_pos _)) ha, h]
      simp

/-- A sum of numbers below `2 ^ w` times powers of `2 ^ w` is below the next power. -/
private theorem sum_digits_lt (w n : ℕ) (d : ℕ → ℕ) (hd : ∀ j, d j < 2 ^ w) :
    ∑ j ∈ range n, d j * 2 ^ (w * j) < 2 ^ (w * n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, Nat.mul_succ, Nat.add_comm (w * n), pow_add]
    calc _ < 2 ^ (w * n) + d n * 2 ^ (w * n) := Nat.add_lt_add_right ih _
      _ = (d n + 1) * 2 ^ (w * n) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (hd n)

/-- Digits below the number `n` do not see a multiple of `2 ^ (w n)`. -/
private theorem digit_add_mul (w n t x i : ℕ) (hi : i < n) :
    (x + t * 2 ^ (w * n)) / 2 ^ (w * i) % 2 ^ w = x / 2 ^ (w * i) % 2 ^ w := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_lt hi
  have e : t * 2 ^ (w * (i + u + 1)) = t * 2 ^ (w * u) * 2 ^ w * 2 ^ (w * i) := by
    rw [mul_assoc, mul_assoc, ← pow_add, ← pow_add]; congr 2; ring
  rw [e, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.add_mul_mod_self_right]

/-- **The digits of a multiplier.** `X` has the numerators, `b` bits for each of the `m` orders with
the bias `2 ^ (b - 1)`; after the multiplication by `S` and the correction of the bias, each digit
is at most `2 ^ c` in absolute value if `2 ^ (b - 1) * S ≤ 2 ^ c`. -/
private theorem multiplier_digit (w c k m b S X : ℕ) (hc : c + 1 ≤ w) (hb : 1 ≤ b) (hw : b ≤ w)
    (hS : 2 ^ (b - 1) * S ≤ 2 ^ c) (i : ℕ) (hi : i < k + m) :
    (((X &&& ∑ j ∈ range m, (2 ^ b - 1) * 2 ^ (w * j)) * S +
        (2 ^ (w * m + w) - (∑ j ∈ range m, 2 ^ (w * j)) * 2 ^ (b - 1) * S)) % 2 ^ (w * m) *
        2 ^ (w * k) + ∑ j ∈ range (k + m), 2 ^ c * 2 ^ (w * j)) / 2 ^ (w * i) % 2 ^ w ≤
      2 ^ (c + 1) := by
  obtain ⟨f, hf, h⟩ := land_mask w (2 ^ b - 1) m X
    (lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos b) one_pos) (Nat.pow_le_pow_right two_pos hw))
  rw [h]
  have hA : 2 ^ b = 2 * 2 ^ (b - 1) := by rw [← pow_succ', Nat.sub_add_cancel hb]
  have hcc : 2 ^ (c + 1) = 2 * 2 ^ c := pow_succ' 2 c
  have hw' : 2 ^ (c + 1) ≤ 2 ^ w := Nat.pow_le_pow_right two_pos hc
  -- the digits with the bias `2 ^ c`
  have hd : ∀ j, f j * S + 2 ^ c = (f j * S + 2 ^ c - 2 ^ (b - 1) * S) + 2 ^ (b - 1) * S ∧
      f j * S + 2 ^ c - 2 ^ (b - 1) * S ≤ 2 ^ (c + 1) ∧
      f j * S + 2 ^ c - 2 ^ (b - 1) * S < 2 ^ w := by
    intro j
    have h1 : (f j + 1) * S ≤ 2 * (2 ^ (b - 1) * S) := by
      rw [← mul_assoc, ← hA]
      exact Nat.mul_le_mul_right S (by have := hf j; have := Nat.two_pow_pos b; omega)
    rw [Nat.add_mul, one_mul] at h1
    have h0 : S = 0 ∨ 0 < S := Nat.eq_zero_or_pos S
    have h2 := Nat.two_pow_pos c
    rcases h0 with rfl | h0
    · simp only [Nat.mul_zero] at *; omega
    · generalize f j * S = y at *; generalize 2 ^ (b - 1) * S = z at *; omega
  obtain ⟨d, hd⟩ : ∃ d : ℕ → ℕ, ∀ j, f j * S + 2 ^ c = d j + 2 ^ (b - 1) * S ∧ d j ≤ 2 ^ (c + 1) ∧
      d j < 2 ^ w := ⟨_, hd⟩
  have h2 : 2 ^ c < 2 ^ w := by have := Nat.two_pow_pos c; omega
  have hO : (∑ j ∈ range m, 2 ^ (w * j)) * 2 ^ (b - 1) * S ≤ 2 ^ (w * m + w) := by
    rw [mul_assoc, pow_add]
    refine Nat.mul_le_mul ?_ (hS.trans h2.le)
    have := sum_digits_lt w m (fun _ => 1) fun _ => Nat.one_lt_two_pow (by omega)
    simp only [one_mul] at this
    exact this.le
  have e1 : (∑ j ∈ range m, f j * 2 ^ (w * j)) * S +
      (2 ^ (w * m + w) - (∑ j ∈ range m, 2 ^ (w * j)) * 2 ^ (b - 1) * S) +
      ∑ j ∈ range m, 2 ^ c * 2 ^ (w * j) =
      ∑ j ∈ range m, d j * 2 ^ (w * j) + 2 ^ w * 2 ^ (w * m) := by
    have e : (∑ j ∈ range m, f j * 2 ^ (w * j)) * S + ∑ j ∈ range m, 2 ^ c * 2 ^ (w * j) =
        ∑ j ∈ range m, d j * 2 ^ (w * j) + (∑ j ∈ range m, 2 ^ (w * j)) * 2 ^ (b - 1) * S := by
      rw [mul_assoc, Finset.sum_mul, Finset.sum_mul, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      linear_combination 2 ^ (w * j) * (hd j).1
    rw [pow_add] at hO ⊢
    rw [mul_comm (2 ^ w)]
    omega
  generalize (∑ j ∈ range m, f j * 2 ^ (w * j)) * S +
      (2 ^ (w * m + w) - (∑ j ∈ range m, 2 ^ (w * j)) * 2 ^ (b - 1) * S) = y at e1 ⊢
  have e2 : y % 2 ^ (w * m) * 2 ^ (w * k) + ∑ j ∈ range (k + m), 2 ^ c * 2 ^ (w * j) =
      ∑ j ∈ range k, 2 ^ c * 2 ^ (w * j) +
        (y % 2 ^ (w * m) + ∑ j ∈ range m, 2 ^ c * 2 ^ (w * j)) * 2 ^ (w * k) := by
    rw [sum_range_add, Nat.add_mul, Finset.sum_mul, add_left_comm]
    congr 2
    refine sum_congr rfl fun j _ => ?_
    rw [Nat.mul_add, pow_add]; ring
  rw [e2]
  rcases Nat.lt_or_ge i k with h3 | h3
  · rw [digit_of_sum w k _ (fun _ => 2 ^ c) (fun _ => h2) i h3]; omega
  · obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le h3
    rw [Nat.mul_add, pow_add, ← Nat.div_div_eq_div_mul,
      Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),
      Nat.div_eq_of_lt (sum_digits_lt w k (fun _ => 2 ^ c) fun _ => h2), Nat.zero_add,
      ← digit_add_mul w m (y / 2 ^ (w * m)) _ u (by omega), add_right_comm,
      Nat.mod_add_div' y, e1, digit_of_sum w m _ d (fun j => (hd j).2.2) u (by omega)]
    exact (hd u).2.1

/-- A digit below `2 ^ (c + 1)` without its bias `2 ^ c`. -/
private theorem abs_sub_bias_le (y c : ℕ) (h : y ≤ 2 ^ (c + 1)) : |(y : ℤ) - 2 ^ c| ≤ 2 ^ c := by
  have h1 : (y : ℤ) ≤ 2 * 2 ^ c := by rw [← pow_succ']; exact_mod_cast h
  have h2 : (0 : ℤ) ≤ y := Int.natCast_nonneg y
  generalize (2 : ℤ) ^ c = q at *
  rw [abs_le]; constructor <;> omega

/-- The test of the factor `a` to the common denominator, with usual operations. -/
private theorem pow_mul_le_of_shiftLeft (a s c : ℕ)
    (h : Nat.ble (Nat.shiftLeft a s) (Nat.pow (nat_lit 2) c) = true) : 2 ^ s * a ≤ 2 ^ c := by
  rw [Nat.mul_comm, ← Nat.shiftLeft_eq]; exact Nat.le_of_ble_eq_true h

/-- One multiplier, with the operations of the kernel replaced by the usual ones. -/
private theorem multiplier_eq (w m b S s o M : ℕ) (hw : 0 < w) :
    multiplier M (rowMask w b (w * m)) S (biasCorrection w b (w * m) S) (lowBits (w * m)) s o =
    ((M >>> o &&& ∑ j ∈ range m, (2 ^ b - 1) * 2 ^ (w * j)) * S +
      (2 ^ (w * m + w) - (∑ j ∈ range m, 2 ^ (w * j)) * 2 ^ (b - 1) * S)) % 2 ^ (w * m) * 2 ^ s
      + 1 := by
  have h : coefficientOnes w (w * m) = ∑ j ∈ range m, 2 ^ (w * j) := by
    have e := Nat.geomSum_eq (m := 2 ^ w) (Nat.one_lt_two_pow hw.ne') m
    simp only [← pow_mul] at e
    exact e.symm
  rw [← mul_sum, Nat.mul_comm (2 ^ b - 1), ← h, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_eq,
    ← Nat.and_two_pow_sub_one_eq_mod]
  rfl

/-- **Every multiplier that the unpacking gives has coefficients of the right size and the tag 1**,
whatever the number `M` is, if the bits of the numerators and of the factor `S` fit together. -/
private theorem multiplier_good (M S b k o w q s c : ℕ) (hw : w = 2816) (hq : q = w * (24 - k))
    (hs : s = 64 + w * k) (hb : 1 ≤ b) (hbw : b ≤ 2816) (hc : c = 2798)
    (hA : 2 ^ (b - 1) * S ≤ 2 ^ c) (hk : k ≤ 24) :
    ZV (multiplier M (rowMask w b q) S (biasCorrection w b q S) (lowBits q) s o) := by
  subst hq hs hc
  rw [multiplier_eq w (24 - k) b S _ o M (by omega)]
  subst hw
  have hd := fun i hi => multiplier_digit 2816 2798 k (24 - k) b S (M >>> o) (by norm_num) hb
    (by omega) hA i hi
  have hz := Nat.mod_lt ((M >>> o &&& ∑ j ∈ range (24 - k), (2 ^ b - 1) * 2 ^ (2816 * j)) * S +
    (2 ^ (2816 * (24 - k) + 2816) - (∑ j ∈ range (24 - k), 2 ^ (2816 * j)) * 2 ^ (b - 1) * S))
    (Nat.two_pow_pos (2816 * (24 - k)))
  rw [Nat.add_sub_of_le hk] at hd
  generalize ((M >>> o &&& ∑ j ∈ range (24 - k), (2 ^ b - 1) * 2 ^ (2816 * j)) * S +
    (2 ^ (2816 * (24 - k) + 2816) - (∑ j ∈ range (24 - k), 2 ^ (2816 * j)) * 2 ^ (b - 1) * S)) %
    2 ^ (2816 * (24 - k)) = z at hd hz ⊢
  have e1 : z * 2 ^ (64 + 2816 * k) + 1 = 1 + z * 2 ^ (2816 * k) * 2 ^ 64 := by
    rw [pow_add]; ring
  have e2 : (z * 2 ^ (64 + 2816 * k) + 1) / 2 ^ 64 = z * 2 ^ (2816 * k) := by
    rw [e1, Nat.add_mul_div_right _ _ (Nat.two_pow_pos 64), Nat.div_eq_of_lt (by norm_num),
      Nat.zero_add]
  refine ⟨⟨by rw [e1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by norm_num)], ?_⟩,
    fun i hi => ?_⟩
  · have h : ∀ n, 2816 * (24 - k) + (64 + 2816 * k) ≤ n → 2 ^ (2816 * (24 - k) + (64 + 2816 * k)) ≤
        2 ^ n := fun n hn => Nat.pow_le_pow_right two_pos hn
    calc z * 2 ^ (64 + 2816 * k) + 1 ≤ z * 2 ^ (64 + 2816 * k) + 2 ^ (64 + 2816 * k) :=
        Nat.add_le_add_left (Nat.two_pow_pos _) _
      _ = (z + 1) * 2 ^ (64 + 2816 * k) := by ring
      _ ≤ 2 ^ (2816 * (24 - k)) * 2 ^ (64 + 2816 * k) := Nat.mul_le_mul_right _ hz
      _ = 2 ^ (2816 * (24 - k) + (64 + 2816 * k)) := (pow_add _ _ _).symm
      _ ≤ _ := h _ (by omega)
  · unfold zd
    rw [e2]
    exact abs_sub_bias_le _ _ (hd i hi)

/-- **A chunk with multipliers from the unpacking is good**: the tests of a record. The chunk is
given as a function `f` of its multipliers, so that the kernel does not compute them here. -/
theorem goodD_multipliers (f : VR → Dat) (hv : ∀ v, (f v).v = v) (N n g b k D M : ℕ)
    (hst : Nat.ble (f (multipliers N n g b k D M)).st (nat_lit 1024) = true)
    (hb : Nat.ble (nat_lit 1) b = true) (hbw : Nat.ble b (nat_lit 2816) = true)
    (hS : Nat.ble (Nat.shiftLeft (Nat.div N D) (Nat.sub b (nat_lit 1)))
      (Nat.pow (nat_lit 2) (nat_lit 2798)) = true)
    (hk : Nat.ble k (nat_lit 24) = true) : GoodD (f (multipliers N n g b k D M)) := by
  refine ⟨Nat.le_of_ble_eq_true hst, fun r hr => ?_⟩
  have hA := pow_mul_le_of_shiftLeft _ _ _ hS
  have h : ∀ o, ZV (multiplier M (rowMask (nat_lit 2816) b _) (Nat.div N D) _ _ _ o) := fun o =>
    multiplier_good M (Nat.div N D) b k o (nat_lit 2816) _ _ (nat_lit 2798) rfl rfl rfl
      (Nat.le_of_ble_eq_true hb) (Nat.le_of_ble_eq_true hbw) rfl hA (Nat.le_of_ble_eq_true hk)
  have h1 : ∀ (e : Bool) (o : ℕ), ZV (one e (multiplier M _ (Nat.div N D) _ _ _ o)) := fun e o => by
    cases e
    · exact z1
    · exact h o
  rw [hv]
  unfold multipliers unpack
  cases Nat.beq n (nat_lit 32)
  · interval_cases r <;> exact h1 _ _
  · interval_cases r <;> exact h _

end QED.FourLoop.GroupV.Relations.Next
