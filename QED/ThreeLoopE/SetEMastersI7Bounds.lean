/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI7Wire

/-!
# A polynomial lower bound for the dotted I7

On each part of the simplex where a coordinate is at least one sixth, a product
of ten monomials from each Symanzik polynomial bounds the denominator. The dot
accounts for the extra power of the first coordinate in the bound.
-/

public section

namespace QED.ThreeLoopE

private theorem i7_pow_le_of_ge_sixth {x : ℝ} (hx : 1 / 6 ≤ x) (h1 : x ≤ 1) {k : ℕ}
    (hk : k ≤ 70) : (1 / 6 : ℝ) ^ 70 * x ^ 9 ≤ x ^ k := by
  calc
    _ ≤ x ^ 70 * 1 := mul_le_mul (pow_le_pow_left₀ (by norm_num) hx 70)
      (pow_le_one₀ (by positivity) h1) (by positivity) (by positivity)
    _ ≤ x ^ k := by rw [mul_one]; exact pow_le_pow_of_le_one (by positivity) h1 hk

private theorem i7_pow_le_of_ge_sixth_dot {x : ℝ} (hx : 1 / 6 ≤ x) (h1 : x ≤ 1) {k : ℕ}
    (hk : k ≤ 70) : (1 / 6 : ℝ) ^ 70 * x ^ 19 ≤ x ^ k := by
  calc
    _ ≤ x ^ 70 * 1 := mul_le_mul (pow_le_pow_left₀ (by norm_num) hx 70)
      (pow_le_one₀ (by positivity) h1) (by positivity) (by positivity)
    _ ≤ x ^ k := by rw [mul_one]; exact pow_le_pow_of_le_one (by positivity) h1 hk

private theorem i7_mul_le {a b c d : ℝ} (h₁ : a ≤ b) (h₂ : c ≤ d)
    (hc : 0 ≤ c) (hb : 0 ≤ b) : a * c ≤ b * d :=
  mul_le_mul h₁ h₂ hc hb

private theorem i7_bound_a {a b c l m n : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hl : 0 < l) (hm : 0 < m) (hn : 0 < n)
    (hs : a + b + c + l + m + n = 1) (h : 1 / 6 ≤ a) :
    (1 / 6 : ℝ) ^ 70 * a ^ 10 * (a * b * c * l * m * n) ^ 9 ≤
      i7U a b c l m n ^ 10 * i7F a b c l m n ^ 10 := by
  have ha1 : a ≤ 1 := by linarith
  have hb1 : b ≤ 1 := by linarith
  have hc1 : c ≤ 1 := by linarith
  have hl1 : l ≤ 1 := by linarith
  have hm1 : m ≤ 1 := by linarith
  have hn1 : n ≤ 1 := by linarith
  have hU4 : a * c * l ≤ i7U a b c l m n := by
    have h : 0 ≤ a * b * c + a * b * l + a * b * m + a * b * n + a * c * m + a * l * n + a * m * n +
      b * c * l + b * l * m + b * l * n + c * l * m + l * m * n := by positivity
    unfold i7U
    linarith only [h]
  have hU6 : a * l * n ≤ i7U a b c l m n := by
    have h : 0 ≤ a * b * c + a * b * l + a * b * m + a * b * n + a * c * l + a * c * m + a * m * n +
      b * c * l + b * l * m + b * l * n + c * l * m + l * m * n := by positivity
    unfold i7U
    linarith only [h]
  have hU7 : a * m * n ≤ i7U a b c l m n := by
    have h : 0 ≤ a * b * c + a * b * l + a * b * m + a * b * n + a * c * l + a * c * m + a * l * n +
      b * c * l + b * l * m + b * l * n + c * l * m + l * m * n := by positivity
    unfold i7U
    linarith only [h]
  have hF0 : a ^ 2 * b * c ≤ i7F a b c l m n := by
    have h : 0 ≤ a ^ 2 * b * l + a ^ 2 * b * m + a ^ 2 * b * n + a ^ 2 * c * l + a ^ 2 * c * m + a ^
      2 * l * n + a ^ 2 * m * n + a * b ^ 2 * c + a * b ^ 2 * l + a * b ^ 2 * m + a * b ^ 2 * n + a
      * b * c ^ 2 + 2 * a * b * c * l + 2 * a * b * c * m + 2 * a * b * l * n + a * c ^ 2 * l + a *
      c ^ 2 * m + b ^ 2 * c * l + b ^ 2 * l * m + b ^ 2 * l * n + b * c ^ 2 * l + 2 * b * c * l * m
      + c ^ 2 * l * m := by positivity
    unfold i7F
    linarith only [h]
  have hF2 : a ^ 2 * b * m ≤ i7F a b c l m n := by
    have h : 0 ≤ a ^ 2 * b * c + a ^ 2 * b * l + a ^ 2 * b * n + a ^ 2 * c * l + a ^ 2 * c * m + a ^
      2 * l * n + a ^ 2 * m * n + a * b ^ 2 * c + a * b ^ 2 * l + a * b ^ 2 * m + a * b ^ 2 * n + a
      * b * c ^ 2 + 2 * a * b * c * l + 2 * a * b * c * m + 2 * a * b * l * n + a * c ^ 2 * l + a *
      c ^ 2 * m + b ^ 2 * c * l + b ^ 2 * l * m + b ^ 2 * l * n + b * c ^ 2 * l + 2 * b * c * l * m
      + c ^ 2 * l * m := by positivity
    unfold i7F
    linarith only [h]
  have hF4 : a ^ 2 * c * l ≤ i7F a b c l m n := by
    have h : 0 ≤ a ^ 2 * b * c + a ^ 2 * b * l + a ^ 2 * b * m + a ^ 2 * b * n + a ^ 2 * c * m + a ^
      2 * l * n + a ^ 2 * m * n + a * b ^ 2 * c + a * b ^ 2 * l + a * b ^ 2 * m + a * b ^ 2 * n + a
      * b * c ^ 2 + 2 * a * b * c * l + 2 * a * b * c * m + 2 * a * b * l * n + a * c ^ 2 * l + a *
      c ^ 2 * m + b ^ 2 * c * l + b ^ 2 * l * m + b ^ 2 * l * n + b * c ^ 2 * l + 2 * b * c * l * m
      + c ^ 2 * l * m := by positivity
    unfold i7F
    linarith only [h]
  have hF6 : a ^ 2 * l * n ≤ i7F a b c l m n := by
    have h : 0 ≤ a ^ 2 * b * c + a ^ 2 * b * l + a ^ 2 * b * m + a ^ 2 * b * n + a ^ 2 * c * l + a ^
      2 * c * m + a ^ 2 * m * n + a * b ^ 2 * c + a * b ^ 2 * l + a * b ^ 2 * m + a * b ^ 2 * n + a
      * b * c ^ 2 + 2 * a * b * c * l + 2 * a * b * c * m + 2 * a * b * l * n + a * c ^ 2 * l + a *
      c ^ 2 * m + b ^ 2 * c * l + b ^ 2 * l * m + b ^ 2 * l * n + b * c ^ 2 * l + 2 * b * c * l * m
      + c ^ 2 * l * m := by positivity
    unfold i7F
    linarith only [h]
  have hu : 0 ≤ i7U a b c l m n := by unfold i7U; positivity
  have hf : 0 ≤ i7F a b c l m n := by unfold i7F; positivity
  calc
    _ = ((1 / 6 : ℝ) ^ 70 * a ^ 19) * b ^ 9 * c ^ 9 * l ^ 9 * m ^ 9 * n ^ 9 := by ring
    _ ≤ a ^ 30 * b ^ 8 * c ^ 9 * l ^ 8 * m ^ 8 * n ^ 7 := by
      have hbound_a : ((1 / 6 : ℝ) ^ 70 * a ^ 19) ≤ a ^ 30 :=
        i7_pow_le_of_ge_sixth_dot h ha1 (by norm_num)
      have hbound_b : b ^ 9 ≤ b ^ 8 :=
        pow_le_pow_of_le_one hb.le hb1 (by norm_num)
      have hbound_c : c ^ 9 ≤ c ^ 9 :=
        pow_le_pow_of_le_one hc.le hc1 (by norm_num)
      have hbound_l : l ^ 9 ≤ l ^ 8 :=
        pow_le_pow_of_le_one hl.le hl1 (by norm_num)
      have hbound_m : m ^ 9 ≤ m ^ 8 :=
        pow_le_pow_of_le_one hm.le hm1 (by norm_num)
      have hbound_n : n ^ 9 ≤ n ^ 7 :=
        pow_le_pow_of_le_one hn.le hn1 (by norm_num)
      exact i7_mul_le (i7_mul_le (i7_mul_le (i7_mul_le (i7_mul_le (hbound_a) (hbound_b) (by
      positivity) (by positivity)) (hbound_c) (by positivity) (by positivity)) (hbound_l) (by
      positivity) (by positivity)) (hbound_m) (by positivity) (by positivity)) (hbound_n) (by
      positivity) (by positivity)
    _ = ((a * c * l) ^ 4 * (a * l * n) ^ 2 * (a * m * n) ^ 4) * ((a ^ 2 * b * c) ^ 4 * (a ^ 2 * c *
      l) ^ 1 * (a ^ 2 * l * n) ^ 1 * (a ^ 2 * b * m) ^ 4) := by ring
    _ ≤ (i7U a b c l m n ^ 4 * i7U a b c l m n ^ 2 * i7U a b c l m n ^ 4) * (i7F a b c l m n ^ 4 *
      i7F a b c l m n ^ 1 * i7F a b c l m n ^ 1 * i7F a b c l m n ^ 4) := by
      have hpowU4 : (a * c * l) ^ 4 ≤ i7U a b c l m n ^ 4 :=
        pow_le_pow_left₀ (by positivity) hU4 4
      have hpowU6 : (a * l * n) ^ 2 ≤ i7U a b c l m n ^ 2 :=
        pow_le_pow_left₀ (by positivity) hU6 2
      have hpowU7 : (a * m * n) ^ 4 ≤ i7U a b c l m n ^ 4 :=
        pow_le_pow_left₀ (by positivity) hU7 4
      have hpowF0 : (a ^ 2 * b * c) ^ 4 ≤ i7F a b c l m n ^ 4 :=
        pow_le_pow_left₀ (by positivity) hF0 4
      have hpowF4 : (a ^ 2 * c * l) ^ 1 ≤ i7F a b c l m n ^ 1 :=
        pow_le_pow_left₀ (by positivity) hF4 1
      have hpowF6 : (a ^ 2 * l * n) ^ 1 ≤ i7F a b c l m n ^ 1 :=
        pow_le_pow_left₀ (by positivity) hF6 1
      have hpowF2 : (a ^ 2 * b * m) ^ 4 ≤ i7F a b c l m n ^ 4 :=
        pow_le_pow_left₀ (by positivity) hF2 4
      exact i7_mul_le (i7_mul_le (i7_mul_le (hpowU4) (hpowU6) (by positivity) (by positivity))
      (hpowU7) (by positivity) (by positivity)) (i7_mul_le (i7_mul_le (i7_mul_le (hpowF0) (hpowF4)
      (by positivity) (by positivity)) (hpowF6) (by positivity) (by positivity)) (hpowF2) (by
      positivity) (by positivity)) (by positivity) (by positivity)
    _ = _ := by ring

private theorem i7_bound_b {a b c l m n : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hl : 0 < l) (hm : 0 < m) (hn : 0 < n)
    (hs : a + b + c + l + m + n = 1) (h : 1 / 6 ≤ b) :
    (1 / 6 : ℝ) ^ 70 * a ^ 10 * (a * b * c * l * m * n) ^ 9 ≤
      i7U a b c l m n ^ 10 * i7F a b c l m n ^ 10 := by
  have ha1 : a ≤ 1 := by linarith
  have hb1 : b ≤ 1 := by linarith
  have hc1 : c ≤ 1 := by linarith
  have hl1 : l ≤ 1 := by linarith
  have hm1 : m ≤ 1 := by linarith
  have hn1 : n ≤ 1 := by linarith
  have hU2 : a * b * m ≤ i7U a b c l m n := by
    have h : 0 ≤ a * b * c + a * b * l + a * b * n + a * c * l + a * c * m + a * l * n + a * m * n +
      b * c * l + b * l * m + b * l * n + c * l * m + l * m * n := by positivity
    unfold i7U
    linarith only [h]
  have hU3 : a * b * n ≤ i7U a b c l m n := by
    have h : 0 ≤ a * b * c + a * b * l + a * b * m + a * c * l + a * c * m + a * l * n + a * m * n +
      b * c * l + b * l * m + b * l * n + c * l * m + l * m * n := by positivity
    unfold i7U
    linarith only [h]
  have hU10 : b * l * n ≤ i7U a b c l m n := by
    have h : 0 ≤ a * b * c + a * b * l + a * b * m + a * b * n + a * c * l + a * c * m + a * l * n +
      a * m * n + b * c * l + b * l * m + c * l * m + l * m * n := by positivity
    unfold i7U
    linarith only [h]
  have hF8 : a * b ^ 2 * c ≤ i7F a b c l m n := by
    have h : 0 ≤ a ^ 2 * b * c + a ^ 2 * b * l + a ^ 2 * b * m + a ^ 2 * b * n + a ^ 2 * c * l + a ^
      2 * c * m + a ^ 2 * l * n + a ^ 2 * m * n + a * b ^ 2 * l + a * b ^ 2 * m + a * b ^ 2 * n + a
      * b * c ^ 2 + 2 * a * b * c * l + 2 * a * b * c * m + 2 * a * b * l * n + a * c ^ 2 * l + a *
      c ^ 2 * m + b ^ 2 * c * l + b ^ 2 * l * m + b ^ 2 * l * n + b * c ^ 2 * l + 2 * b * c * l * m
      + c ^ 2 * l * m := by positivity
    unfold i7F
    linarith only [h]
  have hF9 : a * b ^ 2 * l ≤ i7F a b c l m n := by
    have h : 0 ≤ a ^ 2 * b * c + a ^ 2 * b * l + a ^ 2 * b * m + a ^ 2 * b * n + a ^ 2 * c * l + a ^
      2 * c * m + a ^ 2 * l * n + a ^ 2 * m * n + a * b ^ 2 * c + a * b ^ 2 * m + a * b ^ 2 * n + a
      * b * c ^ 2 + 2 * a * b * c * l + 2 * a * b * c * m + 2 * a * b * l * n + a * c ^ 2 * l + a *
      c ^ 2 * m + b ^ 2 * c * l + b ^ 2 * l * m + b ^ 2 * l * n + b * c ^ 2 * l + 2 * b * c * l * m
      + c ^ 2 * l * m := by positivity
    unfold i7F
    linarith only [h]
  have hF10 : a * b ^ 2 * m ≤ i7F a b c l m n := by
    have h : 0 ≤ a ^ 2 * b * c + a ^ 2 * b * l + a ^ 2 * b * m + a ^ 2 * b * n + a ^ 2 * c * l + a ^
      2 * c * m + a ^ 2 * l * n + a ^ 2 * m * n + a * b ^ 2 * c + a * b ^ 2 * l + a * b ^ 2 * n + a
      * b * c ^ 2 + 2 * a * b * c * l + 2 * a * b * c * m + 2 * a * b * l * n + a * c ^ 2 * l + a *
      c ^ 2 * m + b ^ 2 * c * l + b ^ 2 * l * m + b ^ 2 * l * n + b * c ^ 2 * l + 2 * b * c * l * m
      + c ^ 2 * l * m := by positivity
    unfold i7F
    linarith only [h]
  have hF20 : b ^ 2 * l * n ≤ i7F a b c l m n := by
    have h : 0 ≤ a ^ 2 * b * c + a ^ 2 * b * l + a ^ 2 * b * m + a ^ 2 * b * n + a ^ 2 * c * l + a ^
      2 * c * m + a ^ 2 * l * n + a ^ 2 * m * n + a * b ^ 2 * c + a * b ^ 2 * l + a * b ^ 2 * m + a
      * b ^ 2 * n + a * b * c ^ 2 + 2 * a * b * c * l + 2 * a * b * c * m + 2 * a * b * l * n + a *
      c ^ 2 * l + a * c ^ 2 * m + b ^ 2 * c * l + b ^ 2 * l * m + b * c ^ 2 * l + 2 * b * c * l * m
      + c ^ 2 * l * m := by positivity
    unfold i7F
    linarith only [h]
  have hu : 0 ≤ i7U a b c l m n := by unfold i7U; positivity
  have hf : 0 ≤ i7F a b c l m n := by unfold i7F; positivity
  calc
    _ = a ^ 19 * ((1 / 6 : ℝ) ^ 70 * b ^ 9) * c ^ 9 * l ^ 9 * m ^ 9 * n ^ 9 := by ring
    _ ≤ a ^ 12 * b ^ 30 * c ^ 1 * l ^ 9 * m ^ 9 * n ^ 9 := by
      have hbound_a : a ^ 19 ≤ a ^ 12 :=
        pow_le_pow_of_le_one ha.le ha1 (by norm_num)
      have hbound_b : ((1 / 6 : ℝ) ^ 70 * b ^ 9) ≤ b ^ 30 :=
        i7_pow_le_of_ge_sixth h hb1 (by norm_num)
      have hbound_c : c ^ 9 ≤ c ^ 1 :=
        pow_le_pow_of_le_one hc.le hc1 (by norm_num)
      have hbound_l : l ^ 9 ≤ l ^ 9 :=
        pow_le_pow_of_le_one hl.le hl1 (by norm_num)
      have hbound_m : m ^ 9 ≤ m ^ 9 :=
        pow_le_pow_of_le_one hm.le hm1 (by norm_num)
      have hbound_n : n ^ 9 ≤ n ^ 9 :=
        pow_le_pow_of_le_one hn.le hn1 (by norm_num)
      exact i7_mul_le (i7_mul_le (i7_mul_le (i7_mul_le (i7_mul_le (hbound_a) (hbound_b) (by
      positivity) (by positivity)) (hbound_c) (by positivity) (by positivity)) (hbound_l) (by
      positivity) (by positivity)) (hbound_m) (by positivity) (by positivity)) (hbound_n) (by
      positivity) (by positivity)
    _ = ((a * b * m) ^ 5 * (a * b * n) ^ 1 * (b * l * n) ^ 4) * ((a * b ^ 2 * c) ^ 1 * (a * b ^ 2 *
      m) ^ 4 * (a * b ^ 2 * l) ^ 1 * (b ^ 2 * l * n) ^ 4) := by ring
    _ ≤ (i7U a b c l m n ^ 5 * i7U a b c l m n ^ 1 * i7U a b c l m n ^ 4) * (i7F a b c l m n ^ 1 *
      i7F a b c l m n ^ 4 * i7F a b c l m n ^ 1 * i7F a b c l m n ^ 4) := by
      have hpowU2 : (a * b * m) ^ 5 ≤ i7U a b c l m n ^ 5 :=
        pow_le_pow_left₀ (by positivity) hU2 5
      have hpowU3 : (a * b * n) ^ 1 ≤ i7U a b c l m n ^ 1 :=
        pow_le_pow_left₀ (by positivity) hU3 1
      have hpowU10 : (b * l * n) ^ 4 ≤ i7U a b c l m n ^ 4 :=
        pow_le_pow_left₀ (by positivity) hU10 4
      have hpowF8 : (a * b ^ 2 * c) ^ 1 ≤ i7F a b c l m n ^ 1 :=
        pow_le_pow_left₀ (by positivity) hF8 1
      have hpowF10 : (a * b ^ 2 * m) ^ 4 ≤ i7F a b c l m n ^ 4 :=
        pow_le_pow_left₀ (by positivity) hF10 4
      have hpowF9 : (a * b ^ 2 * l) ^ 1 ≤ i7F a b c l m n ^ 1 :=
        pow_le_pow_left₀ (by positivity) hF9 1
      have hpowF20 : (b ^ 2 * l * n) ^ 4 ≤ i7F a b c l m n ^ 4 :=
        pow_le_pow_left₀ (by positivity) hF20 4
      exact i7_mul_le (i7_mul_le (i7_mul_le (hpowU2) (hpowU3) (by positivity) (by positivity))
      (hpowU10) (by positivity) (by positivity)) (i7_mul_le (i7_mul_le (i7_mul_le (hpowF8) (hpowF10)
      (by positivity) (by positivity)) (hpowF9) (by positivity) (by positivity)) (hpowF20) (by
      positivity) (by positivity)) (by positivity) (by positivity)
    _ = _ := by ring

private theorem i7_bound_c {a b c l m n : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hl : 0 < l) (hm : 0 < m) (hn : 0 < n)
    (hs : a + b + c + l + m + n = 1) (h : 1 / 6 ≤ c) :
    (1 / 6 : ℝ) ^ 70 * a ^ 10 * (a * b * c * l * m * n) ^ 9 ≤
      i7U a b c l m n ^ 10 * i7F a b c l m n ^ 10 := by
  have ha1 : a ≤ 1 := by linarith
  have hb1 : b ≤ 1 := by linarith
  have hc1 : c ≤ 1 := by linarith
  have hl1 : l ≤ 1 := by linarith
  have hm1 : m ≤ 1 := by linarith
  have hn1 : n ≤ 1 := by linarith
  have hU4 : a * c * l ≤ i7U a b c l m n := by
    have h : 0 ≤ a * b * c + a * b * l + a * b * m + a * b * n + a * c * m + a * l * n + a * m * n +
      b * c * l + b * l * m + b * l * n + c * l * m + l * m * n := by positivity
    unfold i7U
    linarith only [h]
  have hU5 : a * c * m ≤ i7U a b c l m n := by
    have h : 0 ≤ a * b * c + a * b * l + a * b * m + a * b * n + a * c * l + a * l * n + a * m * n +
      b * c * l + b * l * m + b * l * n + c * l * m + l * m * n := by positivity
    unfold i7U
    linarith only [h]
  have hU11 : c * l * m ≤ i7U a b c l m n := by
    have h : 0 ≤ a * b * c + a * b * l + a * b * m + a * b * n + a * c * l + a * c * m + a * l * n +
      a * m * n + b * c * l + b * l * m + b * l * n + l * m * n := by positivity
    unfold i7U
    linarith only [h]
  have hF12 : a * b * c ^ 2 ≤ i7F a b c l m n := by
    have h : 0 ≤ a ^ 2 * b * c + a ^ 2 * b * l + a ^ 2 * b * m + a ^ 2 * b * n + a ^ 2 * c * l + a ^
      2 * c * m + a ^ 2 * l * n + a ^ 2 * m * n + a * b ^ 2 * c + a * b ^ 2 * l + a * b ^ 2 * m + a
      * b ^ 2 * n + 2 * a * b * c * l + 2 * a * b * c * m + 2 * a * b * l * n + a * c ^ 2 * l + a *
      c ^ 2 * m + b ^ 2 * c * l + b ^ 2 * l * m + b ^ 2 * l * n + b * c ^ 2 * l + 2 * b * c * l * m
      + c ^ 2 * l * m := by positivity
    unfold i7F
    linarith only [h]
  have hF17 : a * c ^ 2 * m ≤ i7F a b c l m n := by
    have h : 0 ≤ a ^ 2 * b * c + a ^ 2 * b * l + a ^ 2 * b * m + a ^ 2 * b * n + a ^ 2 * c * l + a ^
      2 * c * m + a ^ 2 * l * n + a ^ 2 * m * n + a * b ^ 2 * c + a * b ^ 2 * l + a * b ^ 2 * m + a
      * b ^ 2 * n + a * b * c ^ 2 + 2 * a * b * c * l + 2 * a * b * c * m + 2 * a * b * l * n + a *
      c ^ 2 * l + b ^ 2 * c * l + b ^ 2 * l * m + b ^ 2 * l * n + b * c ^ 2 * l + 2 * b * c * l * m
      + c ^ 2 * l * m := by positivity
    unfold i7F
    linarith only [h]
  have hF21 : b * c ^ 2 * l ≤ i7F a b c l m n := by
    have h : 0 ≤ a ^ 2 * b * c + a ^ 2 * b * l + a ^ 2 * b * m + a ^ 2 * b * n + a ^ 2 * c * l + a ^
      2 * c * m + a ^ 2 * l * n + a ^ 2 * m * n + a * b ^ 2 * c + a * b ^ 2 * l + a * b ^ 2 * m + a
      * b ^ 2 * n + a * b * c ^ 2 + 2 * a * b * c * l + 2 * a * b * c * m + 2 * a * b * l * n + a *
      c ^ 2 * l + a * c ^ 2 * m + b ^ 2 * c * l + b ^ 2 * l * m + b ^ 2 * l * n + 2 * b * c * l * m
      + c ^ 2 * l * m := by positivity
    unfold i7F
    linarith only [h]
  have hu : 0 ≤ i7U a b c l m n := by unfold i7U; positivity
  have hf : 0 ≤ i7F a b c l m n := by unfold i7F; positivity
  calc
    _ = a ^ 19 * b ^ 9 * ((1 / 6 : ℝ) ^ 70 * c ^ 9) * l ^ 9 * m ^ 9 * n ^ 9 := by ring
    _ ≤ a ^ 18 * b ^ 8 * c ^ 30 * l ^ 9 * m ^ 5 * n ^ 0 := by
      have hbound_a : a ^ 19 ≤ a ^ 18 :=
        pow_le_pow_of_le_one ha.le ha1 (by norm_num)
      have hbound_b : b ^ 9 ≤ b ^ 8 :=
        pow_le_pow_of_le_one hb.le hb1 (by norm_num)
      have hbound_c : ((1 / 6 : ℝ) ^ 70 * c ^ 9) ≤ c ^ 30 :=
        i7_pow_le_of_ge_sixth h hc1 (by norm_num)
      have hbound_l : l ^ 9 ≤ l ^ 9 :=
        pow_le_pow_of_le_one hl.le hl1 (by norm_num)
      have hbound_m : m ^ 9 ≤ m ^ 5 :=
        pow_le_pow_of_le_one hm.le hm1 (by norm_num)
      have hbound_n : n ^ 9 ≤ n ^ 0 :=
        pow_le_pow_of_le_one hn.le hn1 (by norm_num)
      exact i7_mul_le (i7_mul_le (i7_mul_le (i7_mul_le (i7_mul_le (hbound_a) (hbound_b) (by
      positivity) (by positivity)) (hbound_c) (by positivity) (by positivity)) (hbound_l) (by
      positivity) (by positivity)) (hbound_m) (by positivity) (by positivity)) (hbound_n) (by
      positivity) (by positivity)
    _ = ((a * c * l) ^ 7 * (a * c * m) ^ 2 * (c * l * m) ^ 1) * ((a * b * c ^ 2) ^ 7 * (a * c ^ 2 *
      m) ^ 2 * (b * c ^ 2 * l) ^ 1) := by ring
    _ ≤ (i7U a b c l m n ^ 7 * i7U a b c l m n ^ 2 * i7U a b c l m n ^ 1) * (i7F a b c l m n ^ 7 *
      i7F a b c l m n ^ 2 * i7F a b c l m n ^ 1) := by
      have hpowU4 : (a * c * l) ^ 7 ≤ i7U a b c l m n ^ 7 :=
        pow_le_pow_left₀ (by positivity) hU4 7
      have hpowU5 : (a * c * m) ^ 2 ≤ i7U a b c l m n ^ 2 :=
        pow_le_pow_left₀ (by positivity) hU5 2
      have hpowU11 : (c * l * m) ^ 1 ≤ i7U a b c l m n ^ 1 :=
        pow_le_pow_left₀ (by positivity) hU11 1
      have hpowF12 : (a * b * c ^ 2) ^ 7 ≤ i7F a b c l m n ^ 7 :=
        pow_le_pow_left₀ (by positivity) hF12 7
      have hpowF17 : (a * c ^ 2 * m) ^ 2 ≤ i7F a b c l m n ^ 2 :=
        pow_le_pow_left₀ (by positivity) hF17 2
      have hpowF21 : (b * c ^ 2 * l) ^ 1 ≤ i7F a b c l m n ^ 1 :=
        pow_le_pow_left₀ (by positivity) hF21 1
      exact i7_mul_le (i7_mul_le (i7_mul_le (hpowU4) (hpowU5) (by positivity) (by positivity))
      (hpowU11) (by positivity) (by positivity)) (i7_mul_le (i7_mul_le (hpowF12) (hpowF17) (by
      positivity) (by positivity)) (hpowF21) (by positivity) (by positivity)) (by positivity) (by
      positivity)
    _ = _ := by ring

private theorem i7_bound_l {a b c l m n : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hl : 0 < l) (hm : 0 < m) (hn : 0 < n)
    (hs : a + b + c + l + m + n = 1) (h : 1 / 6 ≤ l) :
    (1 / 6 : ℝ) ^ 70 * a ^ 10 * (a * b * c * l * m * n) ^ 9 ≤
      i7U a b c l m n ^ 10 * i7F a b c l m n ^ 10 := by
  have ha1 : a ≤ 1 := by linarith
  have hb1 : b ≤ 1 := by linarith
  have hc1 : c ≤ 1 := by linarith
  have hl1 : l ≤ 1 := by linarith
  have hm1 : m ≤ 1 := by linarith
  have hn1 : n ≤ 1 := by linarith
  have hU4 : a * c * l ≤ i7U a b c l m n := by
    have h : 0 ≤ a * b * c + a * b * l + a * b * m + a * b * n + a * c * m + a * l * n + a * m * n +
      b * c * l + b * l * m + b * l * n + c * l * m + l * m * n := by positivity
    unfold i7U
    linarith only [h]
  have hU9 : b * l * m ≤ i7U a b c l m n := by
    have h : 0 ≤ a * b * c + a * b * l + a * b * m + a * b * n + a * c * l + a * c * m + a * l * n +
      a * m * n + b * c * l + b * l * n + c * l * m + l * m * n := by positivity
    unfold i7U
    linarith only [h]
  have hU10 : b * l * n ≤ i7U a b c l m n := by
    have h : 0 ≤ a * b * c + a * b * l + a * b * m + a * b * n + a * c * l + a * c * m + a * l * n +
      a * m * n + b * c * l + b * l * m + c * l * m + l * m * n := by positivity
    unfold i7U
    linarith only [h]
  have hU12 : l * m * n ≤ i7U a b c l m n := by
    have h : 0 ≤ a * b * c + a * b * l + a * b * m + a * b * n + a * c * l + a * c * m + a * l * n +
      a * m * n + b * c * l + b * l * m + b * l * n + c * l * m := by positivity
    unfold i7U
    linarith only [h]
  have hF1 : a ^ 2 * b * l ≤ i7F a b c l m n := by
    have h : 0 ≤ a ^ 2 * b * c + a ^ 2 * b * m + a ^ 2 * b * n + a ^ 2 * c * l + a ^ 2 * c * m + a ^
      2 * l * n + a ^ 2 * m * n + a * b ^ 2 * c + a * b ^ 2 * l + a * b ^ 2 * m + a * b ^ 2 * n + a
      * b * c ^ 2 + 2 * a * b * c * l + 2 * a * b * c * m + 2 * a * b * l * n + a * c ^ 2 * l + a *
      c ^ 2 * m + b ^ 2 * c * l + b ^ 2 * l * m + b ^ 2 * l * n + b * c ^ 2 * l + 2 * b * c * l * m
      + c ^ 2 * l * m := by positivity
    unfold i7F
    linarith only [h]
  have hF6 : a ^ 2 * l * n ≤ i7F a b c l m n := by
    have h : 0 ≤ a ^ 2 * b * c + a ^ 2 * b * l + a ^ 2 * b * m + a ^ 2 * b * n + a ^ 2 * c * l + a ^
      2 * c * m + a ^ 2 * m * n + a * b ^ 2 * c + a * b ^ 2 * l + a * b ^ 2 * m + a * b ^ 2 * n + a
      * b * c ^ 2 + 2 * a * b * c * l + 2 * a * b * c * m + 2 * a * b * l * n + a * c ^ 2 * l + a *
      c ^ 2 * m + b ^ 2 * c * l + b ^ 2 * l * m + b ^ 2 * l * n + b * c ^ 2 * l + 2 * b * c * l * m
      + c ^ 2 * l * m := by positivity
    unfold i7F
    linarith only [h]
  have hF16 : a * c ^ 2 * l ≤ i7F a b c l m n := by
    have h : 0 ≤ a ^ 2 * b * c + a ^ 2 * b * l + a ^ 2 * b * m + a ^ 2 * b * n + a ^ 2 * c * l + a ^
      2 * c * m + a ^ 2 * l * n + a ^ 2 * m * n + a * b ^ 2 * c + a * b ^ 2 * l + a * b ^ 2 * m + a
      * b ^ 2 * n + a * b * c ^ 2 + 2 * a * b * c * l + 2 * a * b * c * m + 2 * a * b * l * n + a *
      c ^ 2 * m + b ^ 2 * c * l + b ^ 2 * l * m + b ^ 2 * l * n + b * c ^ 2 * l + 2 * b * c * l * m
      + c ^ 2 * l * m := by positivity
    unfold i7F
    linarith only [h]
  have hF20 : b ^ 2 * l * n ≤ i7F a b c l m n := by
    have h : 0 ≤ a ^ 2 * b * c + a ^ 2 * b * l + a ^ 2 * b * m + a ^ 2 * b * n + a ^ 2 * c * l + a ^
      2 * c * m + a ^ 2 * l * n + a ^ 2 * m * n + a * b ^ 2 * c + a * b ^ 2 * l + a * b ^ 2 * m + a
      * b ^ 2 * n + a * b * c ^ 2 + 2 * a * b * c * l + 2 * a * b * c * m + 2 * a * b * l * n + a *
      c ^ 2 * l + a * c ^ 2 * m + b ^ 2 * c * l + b ^ 2 * l * m + b * c ^ 2 * l + 2 * b * c * l * m
      + c ^ 2 * l * m := by positivity
    unfold i7F
    linarith only [h]
  have hu : 0 ≤ i7U a b c l m n := by unfold i7U; positivity
  have hf : 0 ≤ i7F a b c l m n := by unfold i7F; positivity
  calc
    _ = a ^ 19 * b ^ 9 * c ^ 9 * ((1 / 6 : ℝ) ^ 70 * l ^ 9) * m ^ 9 * n ^ 9 := by ring
    _ ≤ a ^ 15 * b ^ 9 * c ^ 9 * l ^ 20 * m ^ 8 * n ^ 9 := by
      have hbound_a : a ^ 19 ≤ a ^ 15 :=
        pow_le_pow_of_le_one ha.le ha1 (by norm_num)
      have hbound_b : b ^ 9 ≤ b ^ 9 :=
        pow_le_pow_of_le_one hb.le hb1 (by norm_num)
      have hbound_c : c ^ 9 ≤ c ^ 9 :=
        pow_le_pow_of_le_one hc.le hc1 (by norm_num)
      have hbound_l : ((1 / 6 : ℝ) ^ 70 * l ^ 9) ≤ l ^ 20 :=
        i7_pow_le_of_ge_sixth h hl1 (by norm_num)
      have hbound_m : m ^ 9 ≤ m ^ 8 :=
        pow_le_pow_of_le_one hm.le hm1 (by norm_num)
      have hbound_n : n ^ 9 ≤ n ^ 9 :=
        pow_le_pow_of_le_one hn.le hn1 (by norm_num)
      exact i7_mul_le (i7_mul_le (i7_mul_le (i7_mul_le (i7_mul_le (hbound_a) (hbound_b) (by
      positivity) (by positivity)) (hbound_c) (by positivity) (by positivity)) (hbound_l) (by
      positivity) (by positivity)) (hbound_m) (by positivity) (by positivity)) (hbound_n) (by
      positivity) (by positivity)
    _ = ((a * c * l) ^ 1 * (b * l * m) ^ 3 * (b * l * n) ^ 1 * (l * m * n) ^ 5) * ((a * c ^ 2 * l) ^
      4 * (a ^ 2 * b * l) ^ 3 * (b ^ 2 * l * n) ^ 1 * (a ^ 2 * l * n) ^ 2) := by ring
    _ ≤ (i7U a b c l m n ^ 1 * i7U a b c l m n ^ 3 * i7U a b c l m n ^ 1 * i7U a b c l m n ^ 5) *
      (i7F a b c l m n ^ 4 * i7F a b c l m n ^ 3 * i7F a b c l m n ^ 1 * i7F a b c l m n ^ 2) := by
      have hpowU4 : (a * c * l) ^ 1 ≤ i7U a b c l m n ^ 1 :=
        pow_le_pow_left₀ (by positivity) hU4 1
      have hpowU9 : (b * l * m) ^ 3 ≤ i7U a b c l m n ^ 3 :=
        pow_le_pow_left₀ (by positivity) hU9 3
      have hpowU10 : (b * l * n) ^ 1 ≤ i7U a b c l m n ^ 1 :=
        pow_le_pow_left₀ (by positivity) hU10 1
      have hpowU12 : (l * m * n) ^ 5 ≤ i7U a b c l m n ^ 5 :=
        pow_le_pow_left₀ (by positivity) hU12 5
      have hpowF16 : (a * c ^ 2 * l) ^ 4 ≤ i7F a b c l m n ^ 4 :=
        pow_le_pow_left₀ (by positivity) hF16 4
      have hpowF1 : (a ^ 2 * b * l) ^ 3 ≤ i7F a b c l m n ^ 3 :=
        pow_le_pow_left₀ (by positivity) hF1 3
      have hpowF20 : (b ^ 2 * l * n) ^ 1 ≤ i7F a b c l m n ^ 1 :=
        pow_le_pow_left₀ (by positivity) hF20 1
      have hpowF6 : (a ^ 2 * l * n) ^ 2 ≤ i7F a b c l m n ^ 2 :=
        pow_le_pow_left₀ (by positivity) hF6 2
      exact i7_mul_le (i7_mul_le (i7_mul_le (i7_mul_le (hpowU4) (hpowU9) (by positivity) (by
      positivity)) (hpowU10) (by positivity) (by positivity)) (hpowU12) (by positivity) (by
      positivity)) (i7_mul_le (i7_mul_le (i7_mul_le (hpowF16) (hpowF1) (by positivity) (by
      positivity)) (hpowF20) (by positivity) (by positivity)) (hpowF6) (by positivity) (by
      positivity)) (by positivity) (by positivity)
    _ = _ := by ring

private theorem i7_bound_m {a b c l m n : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hl : 0 < l) (hm : 0 < m) (hn : 0 < n)
    (hs : a + b + c + l + m + n = 1) (h : 1 / 6 ≤ m) :
    (1 / 6 : ℝ) ^ 70 * a ^ 10 * (a * b * c * l * m * n) ^ 9 ≤
      i7U a b c l m n ^ 10 * i7F a b c l m n ^ 10 := by
  have ha1 : a ≤ 1 := by linarith
  have hb1 : b ≤ 1 := by linarith
  have hc1 : c ≤ 1 := by linarith
  have hl1 : l ≤ 1 := by linarith
  have hm1 : m ≤ 1 := by linarith
  have hn1 : n ≤ 1 := by linarith
  have hU7 : a * m * n ≤ i7U a b c l m n := by
    have h : 0 ≤ a * b * c + a * b * l + a * b * m + a * b * n + a * c * l + a * c * m + a * l * n +
      b * c * l + b * l * m + b * l * n + c * l * m + l * m * n := by positivity
    unfold i7U
    linarith only [h]
  have hU11 : c * l * m ≤ i7U a b c l m n := by
    have h : 0 ≤ a * b * c + a * b * l + a * b * m + a * b * n + a * c * l + a * c * m + a * l * n +
      a * m * n + b * c * l + b * l * m + b * l * n + l * m * n := by positivity
    unfold i7U
    linarith only [h]
  have hU12 : l * m * n ≤ i7U a b c l m n := by
    have h : 0 ≤ a * b * c + a * b * l + a * b * m + a * b * n + a * c * l + a * c * m + a * l * n +
      a * m * n + b * c * l + b * l * m + b * l * n + c * l * m := by positivity
    unfold i7U
    linarith only [h]
  have hF2 : a ^ 2 * b * m ≤ i7F a b c l m n := by
    have h : 0 ≤ a ^ 2 * b * c + a ^ 2 * b * l + a ^ 2 * b * n + a ^ 2 * c * l + a ^ 2 * c * m + a ^
      2 * l * n + a ^ 2 * m * n + a * b ^ 2 * c + a * b ^ 2 * l + a * b ^ 2 * m + a * b ^ 2 * n + a
      * b * c ^ 2 + 2 * a * b * c * l + 2 * a * b * c * m + 2 * a * b * l * n + a * c ^ 2 * l + a *
      c ^ 2 * m + b ^ 2 * c * l + b ^ 2 * l * m + b ^ 2 * l * n + b * c ^ 2 * l + 2 * b * c * l * m
      + c ^ 2 * l * m := by positivity
    unfold i7F
    linarith only [h]
  have hF7 : a ^ 2 * m * n ≤ i7F a b c l m n := by
    have h : 0 ≤ a ^ 2 * b * c + a ^ 2 * b * l + a ^ 2 * b * m + a ^ 2 * b * n + a ^ 2 * c * l + a ^
      2 * c * m + a ^ 2 * l * n + a * b ^ 2 * c + a * b ^ 2 * l + a * b ^ 2 * m + a * b ^ 2 * n + a
      * b * c ^ 2 + 2 * a * b * c * l + 2 * a * b * c * m + 2 * a * b * l * n + a * c ^ 2 * l + a *
      c ^ 2 * m + b ^ 2 * c * l + b ^ 2 * l * m + b ^ 2 * l * n + b * c ^ 2 * l + 2 * b * c * l * m
      + c ^ 2 * l * m := by positivity
    unfold i7F
    linarith only [h]
  have hF14 : a * b * c * m ≤ i7F a b c l m n := by
    have h : 0 ≤ a ^ 2 * b * c + a ^ 2 * b * l + a ^ 2 * b * m + a ^ 2 * b * n + a ^ 2 * c * l + a ^
      2 * c * m + a ^ 2 * l * n + a ^ 2 * m * n + a * b ^ 2 * c + a * b ^ 2 * l + a * b ^ 2 * m + a
      * b ^ 2 * n + a * b * c ^ 2 + 2 * a * b * c * l + 2 * a * b * l * n + a * c ^ 2 * l + a * c ^
      2 * m + b ^ 2 * c * l + b ^ 2 * l * m + b ^ 2 * l * n + b * c ^ 2 * l + 2 * b * c * l * m + c
      ^ 2 * l * m + a * b * c * m := by positivity
    unfold i7F
    linarith only [h]
  have hF19 : b ^ 2 * l * m ≤ i7F a b c l m n := by
    have h : 0 ≤ a ^ 2 * b * c + a ^ 2 * b * l + a ^ 2 * b * m + a ^ 2 * b * n + a ^ 2 * c * l + a ^
      2 * c * m + a ^ 2 * l * n + a ^ 2 * m * n + a * b ^ 2 * c + a * b ^ 2 * l + a * b ^ 2 * m + a
      * b ^ 2 * n + a * b * c ^ 2 + 2 * a * b * c * l + 2 * a * b * c * m + 2 * a * b * l * n + a *
      c ^ 2 * l + a * c ^ 2 * m + b ^ 2 * c * l + b ^ 2 * l * n + b * c ^ 2 * l + 2 * b * c * l * m
      + c ^ 2 * l * m := by positivity
    unfold i7F
    linarith only [h]
  have hu : 0 ≤ i7U a b c l m n := by unfold i7U; positivity
  have hf : 0 ≤ i7F a b c l m n := by unfold i7F; positivity
  calc
    _ = a ^ 19 * b ^ 9 * c ^ 9 * l ^ 9 * ((1 / 6 : ℝ) ^ 70 * m ^ 9) * n ^ 9 := by ring
    _ ≤ a ^ 18 * b ^ 9 * c ^ 8 * l ^ 7 * m ^ 20 * n ^ 8 := by
      have hbound_a : a ^ 19 ≤ a ^ 18 :=
        pow_le_pow_of_le_one ha.le ha1 (by norm_num)
      have hbound_b : b ^ 9 ≤ b ^ 9 :=
        pow_le_pow_of_le_one hb.le hb1 (by norm_num)
      have hbound_c : c ^ 9 ≤ c ^ 8 :=
        pow_le_pow_of_le_one hc.le hc1 (by norm_num)
      have hbound_l : l ^ 9 ≤ l ^ 7 :=
        pow_le_pow_of_le_one hl.le hl1 (by norm_num)
      have hbound_m : ((1 / 6 : ℝ) ^ 70 * m ^ 9) ≤ m ^ 20 :=
        i7_pow_le_of_ge_sixth h hm1 (by norm_num)
      have hbound_n : n ^ 9 ≤ n ^ 8 :=
        pow_le_pow_of_le_one hn.le hn1 (by norm_num)
      exact i7_mul_le (i7_mul_le (i7_mul_le (i7_mul_le (i7_mul_le (hbound_a) (hbound_b) (by
      positivity) (by positivity)) (hbound_c) (by positivity) (by positivity)) (hbound_l) (by
      positivity) (by positivity)) (hbound_m) (by positivity) (by positivity)) (hbound_n) (by
      positivity) (by positivity)
    _ = ((a * m * n) ^ 4 * (c * l * m) ^ 4 * (l * m * n) ^ 2) * ((a ^ 2 * b * m) ^ 3 * (a ^ 2 * m *
      n) ^ 2 * (a * b * c * m) ^ 4 * (b ^ 2 * l * m) ^ 1) := by ring
    _ ≤ (i7U a b c l m n ^ 4 * i7U a b c l m n ^ 4 * i7U a b c l m n ^ 2) * (i7F a b c l m n ^ 3 *
      i7F a b c l m n ^ 2 * i7F a b c l m n ^ 4 * i7F a b c l m n ^ 1) := by
      have hpowU7 : (a * m * n) ^ 4 ≤ i7U a b c l m n ^ 4 :=
        pow_le_pow_left₀ (by positivity) hU7 4
      have hpowU11 : (c * l * m) ^ 4 ≤ i7U a b c l m n ^ 4 :=
        pow_le_pow_left₀ (by positivity) hU11 4
      have hpowU12 : (l * m * n) ^ 2 ≤ i7U a b c l m n ^ 2 :=
        pow_le_pow_left₀ (by positivity) hU12 2
      have hpowF2 : (a ^ 2 * b * m) ^ 3 ≤ i7F a b c l m n ^ 3 :=
        pow_le_pow_left₀ (by positivity) hF2 3
      have hpowF7 : (a ^ 2 * m * n) ^ 2 ≤ i7F a b c l m n ^ 2 :=
        pow_le_pow_left₀ (by positivity) hF7 2
      have hpowF14 : (a * b * c * m) ^ 4 ≤ i7F a b c l m n ^ 4 :=
        pow_le_pow_left₀ (by positivity) hF14 4
      have hpowF19 : (b ^ 2 * l * m) ^ 1 ≤ i7F a b c l m n ^ 1 :=
        pow_le_pow_left₀ (by positivity) hF19 1
      exact i7_mul_le (i7_mul_le (i7_mul_le (hpowU7) (hpowU11) (by positivity) (by positivity))
      (hpowU12) (by positivity) (by positivity)) (i7_mul_le (i7_mul_le (i7_mul_le (hpowF2) (hpowF7)
      (by positivity) (by positivity)) (hpowF14) (by positivity) (by positivity)) (hpowF19) (by
      positivity) (by positivity)) (by positivity) (by positivity)
    _ = _ := by ring

private theorem i7_bound_n {a b c l m n : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hl : 0 < l) (hm : 0 < m) (hn : 0 < n)
    (hs : a + b + c + l + m + n = 1) (h : 1 / 6 ≤ n) :
    (1 / 6 : ℝ) ^ 70 * a ^ 10 * (a * b * c * l * m * n) ^ 9 ≤
      i7U a b c l m n ^ 10 * i7F a b c l m n ^ 10 := by
  have ha1 : a ≤ 1 := by linarith
  have hb1 : b ≤ 1 := by linarith
  have hc1 : c ≤ 1 := by linarith
  have hl1 : l ≤ 1 := by linarith
  have hm1 : m ≤ 1 := by linarith
  have hn1 : n ≤ 1 := by linarith
  have hU3 : a * b * n ≤ i7U a b c l m n := by
    have h : 0 ≤ a * b * c + a * b * l + a * b * m + a * c * l + a * c * m + a * l * n + a * m * n +
      b * c * l + b * l * m + b * l * n + c * l * m + l * m * n := by positivity
    unfold i7U
    linarith only [h]
  have hU7 : a * m * n ≤ i7U a b c l m n := by
    have h : 0 ≤ a * b * c + a * b * l + a * b * m + a * b * n + a * c * l + a * c * m + a * l * n +
      b * c * l + b * l * m + b * l * n + c * l * m + l * m * n := by positivity
    unfold i7U
    linarith only [h]
  have hU12 : l * m * n ≤ i7U a b c l m n := by
    have h : 0 ≤ a * b * c + a * b * l + a * b * m + a * b * n + a * c * l + a * c * m + a * l * n +
      a * m * n + b * c * l + b * l * m + b * l * n + c * l * m := by positivity
    unfold i7U
    linarith only [h]
  have hF3 : a ^ 2 * b * n ≤ i7F a b c l m n := by
    have h : 0 ≤ a ^ 2 * b * c + a ^ 2 * b * l + a ^ 2 * b * m + a ^ 2 * c * l + a ^ 2 * c * m + a ^
      2 * l * n + a ^ 2 * m * n + a * b ^ 2 * c + a * b ^ 2 * l + a * b ^ 2 * m + a * b ^ 2 * n + a
      * b * c ^ 2 + 2 * a * b * c * l + 2 * a * b * c * m + 2 * a * b * l * n + a * c ^ 2 * l + a *
      c ^ 2 * m + b ^ 2 * c * l + b ^ 2 * l * m + b ^ 2 * l * n + b * c ^ 2 * l + 2 * b * c * l * m
      + c ^ 2 * l * m := by positivity
    unfold i7F
    linarith only [h]
  have hF11 : a * b ^ 2 * n ≤ i7F a b c l m n := by
    have h : 0 ≤ a ^ 2 * b * c + a ^ 2 * b * l + a ^ 2 * b * m + a ^ 2 * b * n + a ^ 2 * c * l + a ^
      2 * c * m + a ^ 2 * l * n + a ^ 2 * m * n + a * b ^ 2 * c + a * b ^ 2 * l + a * b ^ 2 * m + a
      * b * c ^ 2 + 2 * a * b * c * l + 2 * a * b * c * m + 2 * a * b * l * n + a * c ^ 2 * l + a *
      c ^ 2 * m + b ^ 2 * c * l + b ^ 2 * l * m + b ^ 2 * l * n + b * c ^ 2 * l + 2 * b * c * l * m
      + c ^ 2 * l * m := by positivity
    unfold i7F
    linarith only [h]
  have hF16 : a * c ^ 2 * l ≤ i7F a b c l m n := by
    have h : 0 ≤ a ^ 2 * b * c + a ^ 2 * b * l + a ^ 2 * b * m + a ^ 2 * b * n + a ^ 2 * c * l + a ^
      2 * c * m + a ^ 2 * l * n + a ^ 2 * m * n + a * b ^ 2 * c + a * b ^ 2 * l + a * b ^ 2 * m + a
      * b ^ 2 * n + a * b * c ^ 2 + 2 * a * b * c * l + 2 * a * b * c * m + 2 * a * b * l * n + a *
      c ^ 2 * m + b ^ 2 * c * l + b ^ 2 * l * m + b ^ 2 * l * n + b * c ^ 2 * l + 2 * b * c * l * m
      + c ^ 2 * l * m := by positivity
    unfold i7F
    linarith only [h]
  have hu : 0 ≤ i7U a b c l m n := by unfold i7U; positivity
  have hf : 0 ≤ i7F a b c l m n := by unfold i7F; positivity
  calc
    _ = a ^ 19 * b ^ 9 * c ^ 9 * l ^ 9 * m ^ 9 * ((1 / 6 : ℝ) ^ 70 * n ^ 9) := by ring
    _ ≤ a ^ 19 * b ^ 9 * c ^ 8 * l ^ 9 * m ^ 9 * n ^ 16 := by
      have hbound_a : a ^ 19 ≤ a ^ 19 :=
        pow_le_pow_of_le_one ha.le ha1 (by norm_num)
      have hbound_b : b ^ 9 ≤ b ^ 9 :=
        pow_le_pow_of_le_one hb.le hb1 (by norm_num)
      have hbound_c : c ^ 9 ≤ c ^ 8 :=
        pow_le_pow_of_le_one hc.le hc1 (by norm_num)
      have hbound_l : l ^ 9 ≤ l ^ 9 :=
        pow_le_pow_of_le_one hl.le hl1 (by norm_num)
      have hbound_m : m ^ 9 ≤ m ^ 9 :=
        pow_le_pow_of_le_one hm.le hm1 (by norm_num)
      have hbound_n : ((1 / 6 : ℝ) ^ 70 * n ^ 9) ≤ n ^ 16 :=
        i7_pow_le_of_ge_sixth h hn1 (by norm_num)
      exact i7_mul_le (i7_mul_le (i7_mul_le (i7_mul_le (i7_mul_le (hbound_a) (hbound_b) (by
      positivity) (by positivity)) (hbound_c) (by positivity) (by positivity)) (hbound_l) (by
      positivity) (by positivity)) (hbound_m) (by positivity) (by positivity)) (hbound_n) (by
      positivity) (by positivity)
    _ = ((a * b * n) ^ 1 * (a * m * n) ^ 4 * (l * m * n) ^ 5) * ((a ^ 2 * b * n) ^ 4 * (a * c ^ 2 *
      l) ^ 4 * (a * b ^ 2 * n) ^ 2) := by ring
    _ ≤ (i7U a b c l m n ^ 1 * i7U a b c l m n ^ 4 * i7U a b c l m n ^ 5) * (i7F a b c l m n ^ 4 *
      i7F a b c l m n ^ 4 * i7F a b c l m n ^ 2) := by
      have hpowU3 : (a * b * n) ^ 1 ≤ i7U a b c l m n ^ 1 :=
        pow_le_pow_left₀ (by positivity) hU3 1
      have hpowU7 : (a * m * n) ^ 4 ≤ i7U a b c l m n ^ 4 :=
        pow_le_pow_left₀ (by positivity) hU7 4
      have hpowU12 : (l * m * n) ^ 5 ≤ i7U a b c l m n ^ 5 :=
        pow_le_pow_left₀ (by positivity) hU12 5
      have hpowF3 : (a ^ 2 * b * n) ^ 4 ≤ i7F a b c l m n ^ 4 :=
        pow_le_pow_left₀ (by positivity) hF3 4
      have hpowF16 : (a * c ^ 2 * l) ^ 4 ≤ i7F a b c l m n ^ 4 :=
        pow_le_pow_left₀ (by positivity) hF16 4
      have hpowF11 : (a * b ^ 2 * n) ^ 2 ≤ i7F a b c l m n ^ 2 :=
        pow_le_pow_left₀ (by positivity) hF11 2
      exact i7_mul_le (i7_mul_le (i7_mul_le (hpowU3) (hpowU7) (by positivity) (by positivity))
      (hpowU12) (by positivity) (by positivity)) (i7_mul_le (i7_mul_le (hpowF3) (hpowF16) (by
      positivity) (by positivity)) (hpowF11) (by positivity) (by positivity)) (by positivity) (by
      positivity)
    _ = _ := by ring

/-- The tenth-power bound on the positive simplex. -/
theorem i7UF_lower_pow {a b c l m n : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hl : 0 < l) (hm : 0 < m) (hn : 0 < n)
    (hs : a + b + c + l + m + n = 1) :
    (1 / 6 : ℝ) ^ 70 * a ^ 10 * (a * b * c * l * m * n) ^ 9 ≤
      i7U a b c l m n ^ 10 * i7F a b c l m n ^ 10 := by
  have hmax : 1 / 6 ≤ a ∨ 1 / 6 ≤ b ∨ 1 / 6 ≤ c ∨ 1 / 6 ≤ l ∨ 1 / 6 ≤ m ∨ 1 / 6 ≤ n := by
    by_contra h
    push Not at h
    obtain ⟨ha, hb, hc, hl, hm, hn⟩ := h
    linarith
  rcases hmax with h | h | h | h | h | h
  · exact i7_bound_a ha hb hc hl hm hn hs h
  · exact i7_bound_b ha hb hc hl hm hn hs h
  · exact i7_bound_c ha hb hc hl hm hn hs h
  · exact i7_bound_l ha hb hc hl hm hn hs h
  · exact i7_bound_m ha hb hc hl hm hn hs h
  · exact i7_bound_n ha hb hc hl hm hn hs h

end QED.ThreeLoopE
