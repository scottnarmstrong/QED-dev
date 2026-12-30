/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Relations.NextUnpackingBounds

/-!
# The same numerators for two common denominators, 24 orders

A record stores its numerators over a denominator `D` of its own. A closing record is used twice: in
its file with the common denominator `P`, and in a table of closing rows with the common denominator
`Q`. `mul_zd_multipliers` says that both uses are the same rational numbers: `P` times a coefficient
for `Q` is `Q` times the coefficient for `P`. The test `fitsBoth` is what the kernel checks for each
closing record that is repeated in a table.
-/

@[expose] public section

open Finset

namespace QED.FourLoop.GroupV.Relations.Next

/-- The record with numerators of `b` bits over the denominator `D`, first order `k`, can be used
with both common denominators: `D` divides `P` and `Q`, and the scaled numerators have room. -/
def fitsBoth (P Q b k D : ℕ) : Bool :=
  Nat.ble 1 P && Nat.ble 1 Q && Nat.beq (Nat.mod P D) 0 && Nat.beq (Nat.mod Q D) 0 &&
    Nat.ble 1 b && Nat.ble b 5248 && Nat.ble k 24 &&
    Nat.ble (Nat.shiftLeft (Nat.div P D) (Nat.sub b 1)) (Nat.pow 2 5230) &&
    Nat.ble (Nat.shiftLeft (Nat.div Q D) (Nat.sub b 1)) (Nat.pow 2 5230)

/-- The packed decoding bias with `2 ^ c` in each of the `L` fields of width `w`. -/
def scalingBI (w c L : ℕ) : ℕ := ∑ j ∈ range L, 2 ^ c * 2 ^ (w * j)

/-- The signed coefficient in field `j` of a tagged multiplier. -/
def scalingZD (w c L v j : ℕ) : ℤ :=
  ((v / 2 ^ 64 + scalingBI w c L) / 2 ^ (w * j) % 2 ^ w : ℕ) - 2 ^ c

/-- The multipliers of a record with `L` orders and `w` bits per coefficient, starting at order
`k` and scaled from the record denominator `D` to the common denominator `N`. -/
noncomputable def scalingMultipliers (w L N n g b k D M : ℕ) : VR :=
  unpack n M g w b (w * (L - k)) (N / D) (64 + w * k)

/-- The number without its tag. -/
private theorem tag_div (z s : ℕ) : (z * 2 ^ (64 + s) + 1) / 2 ^ 64 = z * 2 ^ s := by
  have e : z * 2 ^ (64 + s) + 1 = 1 + z * 2 ^ s * 2 ^ 64 := by
    rw [pow_add]; ring
  rw [e, Nat.add_mul_div_right _ _ (Nat.two_pow_pos 64), Nat.div_eq_of_lt (by norm_num),
    Nat.zero_add]

/-- An unused row has the number 1, whose coefficients are zero. -/
private theorem scalingZD_one (w c L j : ℕ) (hc : c + 1 ≤ w) (hj : j < L) :
    scalingZD w c L 1 j = 0 := by
  have hB : 2 ^ c < (2 : ℕ) ^ w := Nat.pow_lt_pow_right (by decide) (by omega)
  have hd := digit_of_sum w L 0 (fun _ => 2 ^ c) (fun _ => hB) j hj
  simp only [zero_mul, add_zero] at hd
  unfold scalingZD scalingBI
  rw [Nat.div_eq_of_lt (show 1 < (2 : ℕ) ^ 64 by norm_num), zero_add, hd]
  push_cast
  exact sub_self _

/-- The coefficients of a multiplier are the factor `S` times numbers that do not depend on `S`. -/
private theorem row_numerators (w c k m b M o : ℕ) (hc : c + 1 ≤ w)
    (hb : 1 ≤ b) (hw : b ≤ w) :
    ∃ a : ℕ → ℤ, ∀ S : ℕ, S * 2 ^ (b - 1) ≤ 2 ^ c → ∀ i < k + m,
      scalingZD w c (k + m)
        (multiplier M (rowMask w b (w * m)) S (biasCorrection w b (w * m) S)
          (lowBits (w * m)) (64 + w * k) o) i = (S : ℤ) * a i := by
  obtain ⟨f, hf, hmask⟩ := land_mask w (2 ^ b - 1) m (M >>> o)
    (lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos b) one_pos) (Nat.pow_le_pow_right two_pos hw))
  refine ⟨fun i => if i < k then 0 else (f (i - k) : ℤ) - 2 ^ (b - 1), ?_⟩
  intro S hS i hi
  beta_reduce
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
  rcases Nat.lt_or_ge i k with hlow | hhigh
  · rw [digit_of_sum w k _ (fun _ => 2 ^ c) (fun _ => hB) i hlow, ite_eq_left hlow, mul_zero]
    push_cast
    exact sub_self _
  · obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hhigh
    rw [Nat.mul_add, pow_add, ← Nat.div_div_eq_div_mul,
      Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),
      Nat.div_eq_of_lt (sum_digits_lt w k (fun _ => 2 ^ c) fun _ => hB), Nat.zero_add,
      ← digit_add_mul w m (y / 2 ^ (w * m)) _ u (by omega), add_right_comm,
      Nat.mod_add_div' y, e1, digit_of_sum w m _ d (fun j => (hd j).2) u (by omega),
      ite_eq_right (Nat.not_lt.mpr hhigh), Nat.add_sub_cancel_left]
    have hcast : (f u : ℤ) * (S : ℤ) + 2 ^ c = (d u : ℤ) + 2 ^ (b - 1) * (S : ℤ) := by
      exact_mod_cast (hd u).1
    calc
      (d u : ℤ) - 2 ^ c = (f u : ℤ) * S - 2 ^ (b - 1) * S := by
        linear_combination -hcast
      _ = _ := by ring

/-- `P Q / D` in two ways. -/
private theorem cross_scale (P Q D : ℕ) (hDP : D ∣ P) (hDQ : D ∣ Q) (a : ℤ) :
    (P : ℤ) * ((Q / D : ℕ) * a) = (Q : ℤ) * ((P / D : ℕ) * a) := by
  have hP : ((P / D : ℕ) : ℤ) * (D : ℤ) = (P : ℤ) := by
    exact_mod_cast Nat.div_mul_cancel hDP
  have hQ : ((Q / D : ℕ) : ℤ) * (D : ℤ) = (Q : ℤ) := by
    exact_mod_cast Nat.div_mul_cancel hDQ
  rw [← hP, ← hQ]
  ring

/-- When both common denominators are multiples of the record denominator and both scales fit,
the decoded coefficients are proportional to the common denominators. -/
theorem scalingAtWidth (w c L P Q n g b k D M : ℕ) (hc : c + 1 ≤ w)
    (hDP : D ∣ P) (hDQ : D ∣ Q) (hb : 1 ≤ b) (hbw : b ≤ w) (hk : k ≤ L)
    (hP : P / D * 2 ^ (b - 1) ≤ 2 ^ c) (hQ : Q / D * 2 ^ (b - 1) ≤ 2 ^ c)
    (r : ℕ) (hr : r < 32) (j : ℕ) (hj : j < L) :
    (P : ℤ) * scalingZD w c L ((scalingMultipliers w L Q n g b k D M).sel r) j =
      (Q : ℤ) * scalingZD w c L ((scalingMultipliers w L P n g b k D M).sel r) j := by
  have hrow (o : ℕ) : (P : ℤ) * scalingZD w c L
      (multiplier M (rowMask w b (w * (L - k))) (Q / D)
        (biasCorrection w b (w * (L - k)) (Q / D)) (lowBits (w * (L - k))) (64 + w * k) o) j =
      (Q : ℤ) * scalingZD w c L
      (multiplier M (rowMask w b (w * (L - k))) (P / D)
        (biasCorrection w b (w * (L - k)) (P / D)) (lowBits (w * (L - k))) (64 + w * k) o) j := by
    obtain ⟨a, ha⟩ := row_numerators w c k (L - k) b M o hc hb hbw
    rw [Nat.add_sub_of_le hk] at ha
    rw [ha _ hQ _ hj, ha _ hP _ hj]
    exact cross_scale P Q D hDP hDQ (a j)
  have hsome (e : Bool) (o : ℕ) : (P : ℤ) * scalingZD w c L
      (one e (multiplier M (rowMask w b (w * (L - k))) (Q / D)
        (biasCorrection w b (w * (L - k)) (Q / D)) (lowBits (w * (L - k))) (64 + w * k) o)) j =
      (Q : ℤ) * scalingZD w c L
      (one e (multiplier M (rowMask w b (w * (L - k))) (P / D)
        (biasCorrection w b (w * (L - k)) (P / D)) (lowBits (w * (L - k))) (64 + w * k) o)) j := by
    cases e
    · simp only [one, scalingZD_one w c L j hc hj, mul_zero]
    · exact hrow o
  unfold scalingMultipliers unpack
  cases Nat.beq n (nat_lit 32)
  · interval_cases r <;> exact hsome _ _
  · interval_cases r <;> exact hrow _

/-- **The same stored numerators for two common denominators**, for a record that passes the test
`fitsBoth`. -/
theorem mul_zd_multipliers {P Q n g b k D M r j : ℕ} (h : fitsBoth P Q b k D = true) (hr : r < 32)
    (hj : j < 24) : (P : ℤ) * zd ((multipliers Q n g b k D M).sel r) j =
      (Q : ℤ) * zd ((multipliers P n g b k D M).sel r) j := by
  obtain ⟨c, hc⟩ : ∃ c, c = 5230 := ⟨_, rfl⟩
  simp only [fitsBoth, ← hc, Bool.and_eq_true, and_assoc] at h
  obtain ⟨-, -, h3, h4, h5, h6, h7, h8, h9⟩ := h
  have room {a : ℕ} (h : Nat.ble (Nat.shiftLeft a (Nat.sub b 1)) (Nat.pow 2 c) = true) :
      a * 2 ^ (b - 1) ≤ 2 ^ c := by
    rw [← Nat.shiftLeft_eq]
    exact Nat.le_of_ble_eq_true h
  have key := scalingAtWidth 5248 c 24 P Q n g b k D M (by omega)
    (Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true h3))
    (Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true h4)) (Nat.le_of_ble_eq_true h5)
    (Nat.le_of_ble_eq_true h6) (Nat.le_of_ble_eq_true h7) (room h8) (room h9) r hr j hj
  subst hc
  exact key

end QED.FourLoop.GroupV.Relations.Next
