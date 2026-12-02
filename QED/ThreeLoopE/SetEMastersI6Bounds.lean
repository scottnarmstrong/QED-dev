/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI6Wire

/-!
# Polynomial bound for the dotted set (e) master

On each region where a simplex coordinate is at least one sixth, products of nine
monomials from each Symanzik polynomial control the integrand.
-/

public section

namespace QED.ThreeLoopE

private theorem i6_pow_large {x : ℝ} (hx : 1 / 6 ≤ x) (hx1 : x ≤ 1) (p q : ℕ) :
    x ^ p ≤ 6 ^ q * x ^ q := by
  calc
    x ^ p ≤ 1 := pow_le_one₀ (by linarith) hx1
    _ ≤ (6 * x) ^ q := one_le_pow₀ (by linarith)
    _ = _ := mul_pow ..

/-- A power bound for the product of the Symanzik polynomials on the open simplex. -/
theorem i6_pow_product_bound {a b c l m n : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hl : 0 < l) (hm : 0 < m) (hn : 0 < n)
    (hs : a + b + c + l + m + n = 1) :
    b ^ 9 * (a * b * c * l * m * n) ^ 8 ≤
      6 ^ (27 : ℕ) * (i6U a b c l m n * i6F a b c l m n) ^ 9 := by
  have Ulmn : l * m * n ≤ i6U a b c l m n := by
    have h : 0 ≤ c * l * m + b * m * n + b * l * n + b * l * m
      + b * c * m + b * c * l + a * m * n + a * c * m
      + a * b * n + a * b * m + a * b * c := by positivity
    unfold i6U
    linarith only [h]
  have Ublm : b * l * m ≤ i6U a b c l m n := by
    have h : 0 ≤ l * m * n + c * l * m + b * m * n + b * l * n
      + b * c * m + b * c * l + a * m * n + a * c * m
      + a * b * n + a * b * m + a * b * c := by positivity
    unfold i6U
    linarith only [h]
  have Ubcl : b * c * l ≤ i6U a b c l m n := by
    have h : 0 ≤ l * m * n + c * l * m + b * m * n + b * l * n
      + b * l * m + b * c * m + a * m * n + a * c * m
      + a * b * n + a * b * m + a * b * c := by positivity
    unfold i6U
    linarith only [h]
  have Uamn : a * m * n ≤ i6U a b c l m n := by
    have h : 0 ≤ l * m * n + c * l * m + b * m * n + b * l * n
      + b * l * m + b * c * m + b * c * l + a * c * m
      + a * b * n + a * b * m + a * b * c := by positivity
    unfold i6U
    linarith only [h]
  have Uabn : a * b * n ≤ i6U a b c l m n := by
    have h : 0 ≤ l * m * n + c * l * m + b * m * n + b * l * n
      + b * l * m + b * c * m + b * c * l + a * m * n
      + a * c * m + a * b * m + a * b * c := by positivity
    unfold i6U
    linarith only [h]
  have Uabm : a * b * m ≤ i6U a b c l m n := by
    have h : 0 ≤ l * m * n + c * l * m + b * m * n + b * l * n
      + b * l * m + b * c * m + b * c * l + a * m * n
      + a * c * m + a * b * n + a * b * c := by positivity
    unfold i6U
    linarith only [h]
  have Uabc : a * b * c ≤ i6U a b c l m n := by
    have h : 0 ≤ l * m * n + c * l * m + b * m * n + b * l * n
      + b * l * m + b * c * m + b * c * l + a * m * n
      + a * c * m + a * b * n + a * b * m := by positivity
    unfold i6U
    linarith only [h]
  have Fc2lm : c ^ 2 * l * m ≤ i6F a b c l m n := by
    have h : 0 ≤ 2 * b * c * l * m + b * c ^ 2 * m + b * c ^ 2 * l + b ^ 2 * m * n
      + b ^ 2 * l * n + b ^ 2 * l * m + b ^ 2 * c * m + b ^ 2 * c * l
      + a * c ^ 2 * m + 2 * a * b * m * n + 2 * a * b * c * m + a * b * c ^ 2
      + a * b ^ 2 * n + a * b ^ 2 * m + a * b ^ 2 * c + a ^ 2 * m * n
      + a ^ 2 * c * m + a ^ 2 * b * n + a ^ 2 * b * m + a ^ 2 * b * c := by positivity
    unfold i6F
    linarith only [h]
  have Fbclm : b * c * l * m ≤ i6F a b c l m n := by
    have h : 0 ≤ c ^ 2 * l * m + b * c * l * m + b * c ^ 2 * m + b * c ^ 2 * l
      + b ^ 2 * m * n + b ^ 2 * l * n + b ^ 2 * l * m + b ^ 2 * c * m
      + b ^ 2 * c * l + a * c ^ 2 * m + 2 * a * b * m * n + 2 * a * b * c * m
      + a * b * c ^ 2 + a * b ^ 2 * n + a * b ^ 2 * m + a * b ^ 2 * c
      + a ^ 2 * m * n + a ^ 2 * c * m + a ^ 2 * b * n + a ^ 2 * b * m
      + a ^ 2 * b * c := by positivity
    unfold i6F
    linarith only [h]
  have Fbc2m : b * c ^ 2 * m ≤ i6F a b c l m n := by
    have h : 0 ≤ c ^ 2 * l * m + 2 * b * c * l * m + b * c ^ 2 * l + b ^ 2 * m * n
      + b ^ 2 * l * n + b ^ 2 * l * m + b ^ 2 * c * m + b ^ 2 * c * l
      + a * c ^ 2 * m + 2 * a * b * m * n + 2 * a * b * c * m + a * b * c ^ 2
      + a * b ^ 2 * n + a * b ^ 2 * m + a * b ^ 2 * c + a ^ 2 * m * n
      + a ^ 2 * c * m + a ^ 2 * b * n + a ^ 2 * b * m + a ^ 2 * b * c := by positivity
    unfold i6F
    linarith only [h]
  have Fbc2l : b * c ^ 2 * l ≤ i6F a b c l m n := by
    have h : 0 ≤ c ^ 2 * l * m + 2 * b * c * l * m + b * c ^ 2 * m + b ^ 2 * m * n
      + b ^ 2 * l * n + b ^ 2 * l * m + b ^ 2 * c * m + b ^ 2 * c * l
      + a * c ^ 2 * m + 2 * a * b * m * n + 2 * a * b * c * m + a * b * c ^ 2
      + a * b ^ 2 * n + a * b ^ 2 * m + a * b ^ 2 * c + a ^ 2 * m * n
      + a ^ 2 * c * m + a ^ 2 * b * n + a ^ 2 * b * m + a ^ 2 * b * c := by positivity
    unfold i6F
    linarith only [h]
  have Fb2mn : b ^ 2 * m * n ≤ i6F a b c l m n := by
    have h : 0 ≤ c ^ 2 * l * m + 2 * b * c * l * m + b * c ^ 2 * m + b * c ^ 2 * l
      + b ^ 2 * l * n + b ^ 2 * l * m + b ^ 2 * c * m + b ^ 2 * c * l
      + a * c ^ 2 * m + 2 * a * b * m * n + 2 * a * b * c * m + a * b * c ^ 2
      + a * b ^ 2 * n + a * b ^ 2 * m + a * b ^ 2 * c + a ^ 2 * m * n
      + a ^ 2 * c * m + a ^ 2 * b * n + a ^ 2 * b * m + a ^ 2 * b * c := by positivity
    unfold i6F
    linarith only [h]
  have Fb2ln : b ^ 2 * l * n ≤ i6F a b c l m n := by
    have h : 0 ≤ c ^ 2 * l * m + 2 * b * c * l * m + b * c ^ 2 * m + b * c ^ 2 * l
      + b ^ 2 * m * n + b ^ 2 * l * m + b ^ 2 * c * m + b ^ 2 * c * l
      + a * c ^ 2 * m + 2 * a * b * m * n + 2 * a * b * c * m + a * b * c ^ 2
      + a * b ^ 2 * n + a * b ^ 2 * m + a * b ^ 2 * c + a ^ 2 * m * n
      + a ^ 2 * c * m + a ^ 2 * b * n + a ^ 2 * b * m + a ^ 2 * b * c := by positivity
    unfold i6F
    linarith only [h]
  have Fb2lm : b ^ 2 * l * m ≤ i6F a b c l m n := by
    have h : 0 ≤ c ^ 2 * l * m + 2 * b * c * l * m + b * c ^ 2 * m + b * c ^ 2 * l
      + b ^ 2 * m * n + b ^ 2 * l * n + b ^ 2 * c * m + b ^ 2 * c * l
      + a * c ^ 2 * m + 2 * a * b * m * n + 2 * a * b * c * m + a * b * c ^ 2
      + a * b ^ 2 * n + a * b ^ 2 * m + a * b ^ 2 * c + a ^ 2 * m * n
      + a ^ 2 * c * m + a ^ 2 * b * n + a ^ 2 * b * m + a ^ 2 * b * c := by positivity
    unfold i6F
    linarith only [h]
  have Fa2mn : a ^ 2 * m * n ≤ i6F a b c l m n := by
    have h : 0 ≤ c ^ 2 * l * m + 2 * b * c * l * m + b * c ^ 2 * m + b * c ^ 2 * l
      + b ^ 2 * m * n + b ^ 2 * l * n + b ^ 2 * l * m + b ^ 2 * c * m
      + b ^ 2 * c * l + a * c ^ 2 * m + 2 * a * b * m * n + 2 * a * b * c * m
      + a * b * c ^ 2 + a * b ^ 2 * n + a * b ^ 2 * m + a * b ^ 2 * c
      + a ^ 2 * c * m + a ^ 2 * b * n + a ^ 2 * b * m + a ^ 2 * b * c := by positivity
    unfold i6F
    linarith only [h]
  have Fa2bn : a ^ 2 * b * n ≤ i6F a b c l m n := by
    have h : 0 ≤ c ^ 2 * l * m + 2 * b * c * l * m + b * c ^ 2 * m + b * c ^ 2 * l
      + b ^ 2 * m * n + b ^ 2 * l * n + b ^ 2 * l * m + b ^ 2 * c * m
      + b ^ 2 * c * l + a * c ^ 2 * m + 2 * a * b * m * n + 2 * a * b * c * m
      + a * b * c ^ 2 + a * b ^ 2 * n + a * b ^ 2 * m + a * b ^ 2 * c
      + a ^ 2 * m * n + a ^ 2 * c * m + a ^ 2 * b * m + a ^ 2 * b * c := by positivity
    unfold i6F
    linarith only [h]
  have Fa2bm : a ^ 2 * b * m ≤ i6F a b c l m n := by
    have h : 0 ≤ c ^ 2 * l * m + 2 * b * c * l * m + b * c ^ 2 * m + b * c ^ 2 * l
      + b ^ 2 * m * n + b ^ 2 * l * n + b ^ 2 * l * m + b ^ 2 * c * m
      + b ^ 2 * c * l + a * c ^ 2 * m + 2 * a * b * m * n + 2 * a * b * c * m
      + a * b * c ^ 2 + a * b ^ 2 * n + a * b ^ 2 * m + a * b ^ 2 * c
      + a ^ 2 * m * n + a ^ 2 * c * m + a ^ 2 * b * n + a ^ 2 * b * c := by positivity
    unfold i6F
    linarith only [h]
  have hU0 : 0 ≤ i6U a b c l m n := by unfold i6U; positivity
  have hF0 : 0 ≤ i6F a b c l m n := by unfold i6F; positivity
  have hlarge : 1 / 6 ≤ a ∨ 1 / 6 ≤ b ∨ 1 / 6 ≤ c ∨
      1 / 6 ≤ l ∨ 1 / 6 ≤ m ∨ 1 / 6 ≤ n := by
    by_contra! h
    obtain ⟨ha', hb', hc', hl', hm', hn'⟩ := h
    linarith
  rcases hlarge with haLarge | hbLarge | hcLarge | hlLarge | hmLarge | hnLarge
  · have hlarge := i6_pow_large haLarge (by linarith : a ≤ 1) 8 27
    have hmon : a ^ 27 * b ^ 17 * c ^ 8 * m ^ 8 * n ^ 3 ≤ (i6U a b c l m n * i6F a b c l m n) ^ 9
      := by
      calc
        _ = ((a * b * c) ^ 8 * ((a * b * m) ^ 1)) *
            ((a ^ 2 * b * m) ^ 6 * ((a ^ 2 * b * n) ^ 2 * ((a ^ 2 * m * n) ^ 1))) := by ring
        _ ≤ _ := by
          rw [mul_pow (i6U a b c l m n) (i6F a b c l m n)]
          have hU := mul_le_mul (pow_le_pow_left₀ (by positivity) Uabc 8)
                  (pow_le_pow_left₀ (by positivity) Uabm 1) (by positivity) (by positivity)
          rw [← pow_add] at hU
          have hF := mul_le_mul (pow_le_pow_left₀ (by positivity) Fa2bm 6)
                  (mul_le_mul (pow_le_pow_left₀ (by positivity) Fa2bn 2)
                  (pow_le_pow_left₀ (by positivity) Fa2mn 1) (by positivity) (by positivity)) (by
                    positivity) (by positivity)
          rw [← pow_add, ← pow_add] at hF
          exact mul_le_mul hU hF (by positivity) (by positivity)
    calc
      _ = a ^ 8 * (b ^ 17 * (c ^ 8 * (l ^ 8 * (m ^ 8 * (n ^ 8))))) := by ring
      _ ≤ (6 ^ 27 * a ^ 27) * (b ^ 17 * (c ^ 8 * (l ^ 0 * (m ^ 8 * (n ^ 3))))) := by
        refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
        exact hlarge
        refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
        exact le_rfl
        refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
        exact le_rfl
        refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
        exact pow_le_pow_of_le_one (by positivity) (by linarith) (by norm_num)
        refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
        exact le_rfl
        exact pow_le_pow_of_le_one (by positivity) (by linarith) (by norm_num)
      _ = 6 ^ 27 * (a ^ 27 * b ^ 17 * c ^ 8 * m ^ 8 * n ^ 3) := by ring
      _ ≤ _ := mul_le_mul (by norm_num) hmon (by positivity) (by positivity)
  · have hlarge := i6_pow_large hbLarge (by linarith : b ≤ 1) 17 27
    have hmon : a ^ 8 * b ^ 27 * c ^ 8 * l ^ 8 * m ^ 8 * n ^ 4 ≤ (i6U a b c l m n * i6F a b c l m
      n) ^ 9 := by
      calc
        _ = ((a * b * c) ^ 8 * ((b * l * m) ^ 1)) *
            ((b ^ 2 * l * m) ^ 5 * ((b ^ 2 * l * n) ^ 2 * ((b ^ 2 * m * n) ^ 2))) := by ring
        _ ≤ _ := by
          rw [mul_pow (i6U a b c l m n) (i6F a b c l m n)]
          have hU := mul_le_mul (pow_le_pow_left₀ (by positivity) Uabc 8)
                  (pow_le_pow_left₀ (by positivity) Ublm 1) (by positivity) (by positivity)
          rw [← pow_add] at hU
          have hF := mul_le_mul (pow_le_pow_left₀ (by positivity) Fb2lm 5)
                  (mul_le_mul (pow_le_pow_left₀ (by positivity) Fb2ln 2)
                  (pow_le_pow_left₀ (by positivity) Fb2mn 2) (by positivity) (by positivity)) (by
                    positivity) (by positivity)
          rw [← pow_add, ← pow_add] at hF
          exact mul_le_mul hU hF (by positivity) (by positivity)
    calc
      _ = a ^ 8 * (b ^ 17 * (c ^ 8 * (l ^ 8 * (m ^ 8 * (n ^ 8))))) := by ring
      _ ≤ a ^ 8 * ((6 ^ 27 * b ^ 27) * (c ^ 8 * (l ^ 8 * (m ^ 8 * (n ^ 4))))) := by
        refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
        exact le_rfl
        refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
        exact hlarge
        refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
        exact le_rfl
        refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
        exact le_rfl
        refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
        exact le_rfl
        exact pow_le_pow_of_le_one (by positivity) (by linarith) (by norm_num)
      _ = 6 ^ 27 * (a ^ 8 * b ^ 27 * c ^ 8 * l ^ 8 * m ^ 8 * n ^ 4) := by ring
      _ ≤ _ := mul_le_mul (by norm_num) hmon (by positivity) (by positivity)
  · have hlarge := i6_pow_large hcLarge (by linarith : c ≤ 1) 8 27
    have hmon : a ^ 8 * b ^ 17 * c ^ 27 * l ^ 8 * m ^ 3 ≤ (i6U a b c l m n * i6F a b c l m n) ^ 9
      := by
      calc
        _ = ((a * b * c) ^ 8 * ((b * c * l) ^ 1)) *
            ((b * c ^ 2 * l) ^ 6 * ((b * c ^ 2 * m) ^ 2 * ((c ^ 2 * l * m) ^ 1))) := by ring
        _ ≤ _ := by
          rw [mul_pow (i6U a b c l m n) (i6F a b c l m n)]
          have hU := mul_le_mul (pow_le_pow_left₀ (by positivity) Uabc 8)
                  (pow_le_pow_left₀ (by positivity) Ubcl 1) (by positivity) (by positivity)
          rw [← pow_add] at hU
          have hF := mul_le_mul (pow_le_pow_left₀ (by positivity) Fbc2l 6)
                  (mul_le_mul (pow_le_pow_left₀ (by positivity) Fbc2m 2)
                  (pow_le_pow_left₀ (by positivity) Fc2lm 1) (by positivity) (by positivity)) (by
                    positivity) (by positivity)
          rw [← pow_add, ← pow_add] at hF
          exact mul_le_mul hU hF (by positivity) (by positivity)
    calc
      _ = a ^ 8 * (b ^ 17 * (c ^ 8 * (l ^ 8 * (m ^ 8 * (n ^ 8))))) := by ring
      _ ≤ a ^ 8 * (b ^ 17 * ((6 ^ 27 * c ^ 27) * (l ^ 8 * (m ^ 3 * (n ^ 0))))) := by
        refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
        exact le_rfl
        refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
        exact le_rfl
        refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
        exact hlarge
        refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
        exact le_rfl
        refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
        exact pow_le_pow_of_le_one (by positivity) (by linarith) (by norm_num)
        exact pow_le_pow_of_le_one (by positivity) (by linarith) (by norm_num)
      _ = 6 ^ 27 * (a ^ 8 * b ^ 17 * c ^ 27 * l ^ 8 * m ^ 3) := by ring
      _ ≤ _ := mul_le_mul (by norm_num) hmon (by positivity) (by positivity)
  · have hlarge := i6_pow_large hlLarge (by linarith : l ≤ 1) 8 14
    have hmon : a ^ 8 * b ^ 17 * c ^ 8 * l ^ 14 * m ^ 8 * n ^ 8 ≤ (i6U a b c l m n * i6F a b c l m
      n) ^ 9 := by
      calc
        _ = ((b * c * l) ^ 7 * ((b * l * m) ^ 1 * ((l * m * n) ^ 1))) *
            ((b ^ 2 * l * m) ^ 1 * ((b ^ 2 * l * n) ^ 3 * ((b * c * l * m) ^ 1 * ((a ^ 2 * m * n)
              ^ 4)))) := by ring
        _ ≤ _ := by
          rw [mul_pow (i6U a b c l m n) (i6F a b c l m n)]
          have hU := mul_le_mul (pow_le_pow_left₀ (by positivity) Ubcl 7)
                  (mul_le_mul (pow_le_pow_left₀ (by positivity) Ublm 1)
                  (pow_le_pow_left₀ (by positivity) Ulmn 1) (by positivity) (by positivity)) (by
                    positivity) (by positivity)
          rw [← pow_add, ← pow_add] at hU
          have hF := mul_le_mul (pow_le_pow_left₀ (by positivity) Fb2lm 1)
                  (mul_le_mul (pow_le_pow_left₀ (by positivity) Fb2ln 3)
                  (mul_le_mul (pow_le_pow_left₀ (by positivity) Fbclm 1)
                  (pow_le_pow_left₀ (by positivity) Fa2mn 4) (by positivity) (by positivity)) (by
                    positivity) (by positivity)) (by positivity) (by positivity)
          rw [← pow_add, ← pow_add, ← pow_add] at hF
          exact mul_le_mul hU hF (by positivity) (by positivity)
    calc
      _ = a ^ 8 * (b ^ 17 * (c ^ 8 * (l ^ 8 * (m ^ 8 * (n ^ 8))))) := by ring
      _ ≤ a ^ 8 * (b ^ 17 * (c ^ 8 * ((6 ^ 14 * l ^ 14) * (m ^ 8 * (n ^ 8))))) := by
        refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
        exact le_rfl
        refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
        exact le_rfl
        refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
        exact le_rfl
        refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
        exact hlarge
        refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
        exact le_rfl
        exact le_rfl
      _ = 6 ^ 14 * (a ^ 8 * b ^ 17 * c ^ 8 * l ^ 14 * m ^ 8 * n ^ 8) := by ring
      _ ≤ _ := mul_le_mul (by norm_num) hmon (by positivity) (by positivity)
  · have hlarge := i6_pow_large hmLarge (by linarith : m ≤ 1) 8 18
    have hmon : a ^ 8 * b ^ 17 * c ^ 8 * l ^ 8 * m ^ 18 * n ^ 4 ≤ (i6U a b c l m n * i6F a b c l m
      n) ^ 9 := by
      calc
        _ = ((a * b * m) ^ 7 * ((a * m * n) ^ 1 * ((l * m * n) ^ 1))) *
            ((b ^ 2 * l * m) ^ 3 * ((b ^ 2 * m * n) ^ 2 * ((c ^ 2 * l * m) ^ 4))) := by ring
        _ ≤ _ := by
          rw [mul_pow (i6U a b c l m n) (i6F a b c l m n)]
          have hU := mul_le_mul (pow_le_pow_left₀ (by positivity) Uabm 7)
                  (mul_le_mul (pow_le_pow_left₀ (by positivity) Uamn 1)
                  (pow_le_pow_left₀ (by positivity) Ulmn 1) (by positivity) (by positivity)) (by
                    positivity) (by positivity)
          rw [← pow_add, ← pow_add] at hU
          have hF := mul_le_mul (pow_le_pow_left₀ (by positivity) Fb2lm 3)
                  (mul_le_mul (pow_le_pow_left₀ (by positivity) Fb2mn 2)
                  (pow_le_pow_left₀ (by positivity) Fc2lm 4) (by positivity) (by positivity)) (by
                    positivity) (by positivity)
          rw [← pow_add, ← pow_add] at hF
          exact mul_le_mul hU hF (by positivity) (by positivity)
    calc
      _ = a ^ 8 * (b ^ 17 * (c ^ 8 * (l ^ 8 * (m ^ 8 * (n ^ 8))))) := by ring
      _ ≤ a ^ 8 * (b ^ 17 * (c ^ 8 * (l ^ 8 * ((6 ^ 18 * m ^ 18) * (n ^ 4))))) := by
        refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
        exact le_rfl
        refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
        exact le_rfl
        refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
        exact le_rfl
        refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
        exact le_rfl
        refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
        exact hlarge
        exact pow_le_pow_of_le_one (by positivity) (by linarith) (by norm_num)
      _ = 6 ^ 18 * (a ^ 8 * b ^ 17 * c ^ 8 * l ^ 8 * m ^ 18 * n ^ 4) := by ring
      _ ≤ _ := mul_le_mul (by norm_num) hmon (by positivity) (by positivity)
  · have hlarge := i6_pow_large hnLarge (by linarith : n ≤ 1) 8 14
    have hmon : a ^ 8 * b ^ 17 * c ^ 8 * l ^ 8 * m ^ 8 * n ^ 14 ≤ (i6U a b c l m n * i6F a b c l m
      n) ^ 9 := by
      calc
        _ = ((a * b * n) ^ 7 * ((a * m * n) ^ 1 * ((l * m * n) ^ 1))) *
            ((b ^ 2 * l * n) ^ 3 * ((b ^ 2 * m * n) ^ 2 * ((c ^ 2 * l * m) ^ 4))) := by ring
        _ ≤ _ := by
          rw [mul_pow (i6U a b c l m n) (i6F a b c l m n)]
          have hU := mul_le_mul (pow_le_pow_left₀ (by positivity) Uabn 7)
                  (mul_le_mul (pow_le_pow_left₀ (by positivity) Uamn 1)
                  (pow_le_pow_left₀ (by positivity) Ulmn 1) (by positivity) (by positivity)) (by
                    positivity) (by positivity)
          rw [← pow_add, ← pow_add] at hU
          have hF := mul_le_mul (pow_le_pow_left₀ (by positivity) Fb2ln 3)
                  (mul_le_mul (pow_le_pow_left₀ (by positivity) Fb2mn 2)
                  (pow_le_pow_left₀ (by positivity) Fc2lm 4) (by positivity) (by positivity)) (by
                    positivity) (by positivity)
          rw [← pow_add, ← pow_add] at hF
          exact mul_le_mul hU hF (by positivity) (by positivity)
    calc
      _ = a ^ 8 * (b ^ 17 * (c ^ 8 * (l ^ 8 * (m ^ 8 * (n ^ 8))))) := by ring
      _ ≤ a ^ 8 * (b ^ 17 * (c ^ 8 * (l ^ 8 * (m ^ 8 * ((6 ^ 14 * n ^ 14)))))) := by
        refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
        exact le_rfl
        refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
        exact le_rfl
        refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
        exact le_rfl
        refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
        exact le_rfl
        refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
        exact le_rfl
        exact hlarge
      _ = 6 ^ 14 * (a ^ 8 * b ^ 17 * c ^ 8 * l ^ 8 * m ^ 8 * n ^ 14) := by ring
      _ ≤ _ := mul_le_mul (by norm_num) hmon (by positivity) (by positivity)

end QED.ThreeLoopE
