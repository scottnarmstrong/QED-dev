/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TotalProof.LblRemInt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Numbers for the electron kernels of the light-by-light integrand

The numerators of the twelve electron kernels are polynomials in seven variables, five of which are
at most `1` in absolute value. The sum of the absolute values of the coefficients, with
`2 Q₁ Q₂ ≤ Q₁² + Q₂²` for the momenta, gives an explicit bound.

* `numerConst`: the twelve numbers;
* `abs_numer_le`: the bound of the numerators;
* `abs_kernel_le`: the bound of the weighted kernels at the electron mass `1`.
-/

@[expose] public section

open Set

namespace QED.TotalProof.Lbl

section rules

variable {x y c d S : ℝ}

private theorem bd_add (hx : |x| ≤ c) (hy : |y| ≤ d) : |x + y| ≤ c + d :=
  (abs_add_le x y).trans (add_le_add hx hy)

private theorem bd_sub (hx : |x| ≤ c) (hy : |y| ≤ d) : |x - y| ≤ c + d :=
  (abs_sub x y).trans (add_le_add hx hy)

private theorem bd_neg (hx : |x| ≤ c) : |-x| ≤ c := (abs_neg x).trans_le hx

private theorem bd_mul (hx : |x| ≤ c) (hy : |y| ≤ d) : |x * y| ≤ c * d :=
  (abs_mul x y).trans_le (mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx))

private theorem bd_pow (n : ℕ) (hx : |x| ≤ c) : |x ^ n| ≤ c ^ n :=
  (abs_pow x n).trans_le (pow_le_pow_left₀ (abs_nonneg _) hx n)

private theorem bd_one : |(1 : ℝ)| ≤ 1 := abs_one.le

private theorem bd_ofNat (n : ℕ) [n.AtLeastTwo] : |(OfNat.ofNat n : ℝ)| ≤ OfNat.ofNat n :=
  (abs_of_nonneg (Nat.ofNat_nonneg n)).le

private theorem bd_sum (hx : |x| ≤ c * S) (hy : |y| ≤ d * S) : |x + y| ≤ (c + d) * S :=
  (bd_add hx hy).trans_eq (add_mul c d S).symm

private theorem bd_term (hx : |x| ≤ c) (hy : |y| ≤ d * S) : |x * y| ≤ c * d * S :=
  (bd_mul hx hy).trans_eq (mul_assoc c d S).symm

private theorem bd_le {C : ℝ} (hx : |x| ≤ c * S) (hC : c ≤ C) (hS : 0 ≤ S) : |x| ≤ C * S :=
  hx.trans (mul_le_mul_of_nonneg_right hC hS)

end rules

/-- The five variables besides the momenta, and some differences, are at most `1`. -/
private def UnitBox (A B z w t : ℝ) : Prop :=
  |A| ≤ 1 ∧ |1 - A| ≤ 1 ∧ |A - 1| ≤ 1 ∧ |B| ≤ 1 ∧ |1 - B| ≤ 1 ∧ |B - 1| ≤ 1 ∧
    |z| ≤ 1 ∧ |w| ≤ 1 ∧ |t| ≤ 1

private theorem mono_two {Q₁ Q₂ : ℝ} (h1 : 0 < Q₁) (h2 : 0 < Q₂) :
    |Q₁ ^ 2| ≤ 1 * (Q₁ ^ 2 + Q₂ ^ 2) ^ 1 ∧ |Q₂ ^ 2| ≤ 1 * (Q₁ ^ 2 + Q₂ ^ 2) ^ 1 ∧
      |Q₁ * Q₂| ≤ 1 / 2 * (Q₁ ^ 2 + Q₂ ^ 2) ^ 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [abs_of_pos (by positivity)] <;>
    nlinarith [sq_nonneg (Q₁ - Q₂), sq_nonneg Q₁, sq_nonneg Q₂]

private theorem mono_four {Q₁ Q₂ : ℝ} (h1 : 0 < Q₁) (h2 : 0 < Q₂) :
    |Q₁ ^ 4| ≤ 1 * (Q₁ ^ 2 + Q₂ ^ 2) ^ 2 ∧ |Q₂ ^ 4| ≤ 1 * (Q₁ ^ 2 + Q₂ ^ 2) ^ 2 ∧
      |Q₁ ^ 3 * Q₂| ≤ 1 / 2 * (Q₁ ^ 2 + Q₂ ^ 2) ^ 2 ∧
      |Q₁ * Q₂ ^ 3| ≤ 1 / 2 * (Q₁ ^ 2 + Q₂ ^ 2) ^ 2 ∧
      |Q₁ ^ 2 * Q₂ ^ 2| ≤ 1 / 4 * (Q₁ ^ 2 + Q₂ ^ 2) ^ 2 := by
  have e1 := mul_nonneg (sq_nonneg Q₁) (sq_nonneg Q₂)
  have e2 := mul_nonneg (sq_nonneg Q₁) (sq_nonneg (Q₁ - Q₂))
  have e3 := mul_nonneg (sq_nonneg Q₂) (sq_nonneg (Q₁ - Q₂))
  have e4 := pow_pos h1 4
  have e5 := pow_pos h2 4
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [abs_of_pos (by positivity)] <;>
    nlinarith [sq_nonneg (Q₁ ^ 2 - Q₂ ^ 2)]

private theorem abs_num1_le {A B z w t Q₁ Q₂ : ℝ}
    (hv : UnitBox A B z w t) (h1 : 0 < Q₁) (h2 : 0 < Q₂) :
    |num1 A B z w t Q₁ Q₂| ≤ 76 * (Q₁ ^ 2 + Q₂ ^ 2) ^ 1 := by
  obtain ⟨a1, a2, a3, b1, b2, b3, z1, w1, t1⟩ := hv
  obtain ⟨q1, q2, q3⟩ := mono_two h1 h2
  unfold num1
  exact bd_le (bd_sum (bd_sum (bd_sum (bd_sum (bd_sum (bd_sum (bd_term (bd_mul a2 (bd_mul
    (bd_mul (bd_mul (bd_ofNat 4) (bd_pow 2 b1)) t1) (bd_add a1 bd_one))) q1) (bd_term (bd_mul
    a2 (bd_mul (bd_mul (bd_ofNat 4) b1) (bd_add (bd_sub (bd_sub (bd_sub (bd_add (bd_sub
    (bd_mul (bd_mul (bd_mul (bd_ofNat 2) a1) b1) (bd_pow 2 t1)) a1) (bd_mul (bd_mul (bd_ofNat
    2) b1) (bd_pow 2 t1))) (bd_mul b1 w1)) b1) (bd_mul (bd_ofNat 2) (bd_pow 2 t1))) bd_one)))
    q3)) (bd_term (bd_mul b2 (bd_mul (bd_ofNat 4) (bd_sub (bd_add (bd_mul (bd_neg (bd_pow 2
    a1)) w1) (bd_mul (bd_mul (bd_ofNat 2) b1) (bd_pow 2 t1))) b1))) q3)) (bd_term (bd_mul a2
    (bd_mul (bd_mul (bd_mul (bd_ofNat 4) t1) (bd_add a1 bd_one)) (bd_pow 2 b3))) q2)) (bd_term
    (bd_mul b2 (bd_mul (bd_mul (bd_ofNat 4) t1) b3)) q2)) (bd_term (bd_mul z1 (bd_mul (bd_mul
    (bd_mul (bd_mul (bd_ofNat 8) a1) b1) t1) (bd_sub (bd_sub (bd_pow 2 t1) w1) bd_one))) q3))
    (bd_term (bd_mul (bd_mul a2 b2) (bd_mul (bd_mul (bd_mul (bd_ofNat 8) w1) (bd_sub t1
    bd_one)) (bd_add t1 bd_one))) q3)) (by norm_num) (by positivity)

private theorem abs_num2_le {A B z w t Q₁ Q₂ : ℝ}
    (hv : UnitBox A B z w t) (h1 : 0 < Q₁) (h2 : 0 < Q₂) :
    |num2 A B z w t Q₁ Q₂| ≤ 400 * (Q₁ ^ 2 + Q₂ ^ 2) ^ 1 := by
  obtain ⟨a1, a2, a3, b1, b2, b3, z1, w1, t1⟩ := hv
  obtain ⟨q1, q2, q3⟩ := mono_two h1 h2
  unfold num2
  exact bd_le (bd_sum (bd_sum (bd_sum (bd_sum (bd_sum (bd_sum (bd_sum (bd_term (bd_mul (bd_mul
    (bd_ofNat 24) (bd_sub t1 bd_one)) (bd_add t1 bd_one)) q3) (bd_term (bd_mul (bd_mul (bd_mul
    (bd_neg (bd_ofNat 8)) t1) (bd_sub t1 bd_one)) (bd_add t1 bd_one)) q2)) (bd_term (bd_mul a2
    (bd_mul (bd_mul (bd_mul (bd_mul (bd_neg (bd_ofNat 8)) b1) (bd_sub t1 bd_one)) (bd_add t1
    bd_one)) (bd_add (bd_add (bd_mul b1 w1) b1) (bd_ofNat 2)))) q3)) (bd_term (bd_mul b2
    (bd_mul (bd_mul (bd_mul (bd_neg (bd_ofNat 8)) (bd_add b1 (bd_ofNat 3))) (bd_sub t1
    bd_one)) (bd_add t1 bd_one))) q3)) (bd_term (bd_mul a2 (bd_mul (bd_mul (bd_mul (bd_mul
    (bd_mul (bd_ofNat 8) (bd_pow 2 b1)) t1) (bd_add a1 bd_one)) (bd_sub t1 bd_one)) (bd_add t1
    bd_one))) q2)) (bd_term (bd_mul b2 (bd_mul (bd_mul (bd_mul (bd_mul (bd_ofNat 8) t1)
    (bd_add b1 bd_one)) (bd_sub t1 bd_one)) (bd_add t1 bd_one))) q2)) (bd_term (bd_mul z1
    (bd_mul (bd_mul (bd_mul (bd_mul (bd_mul (bd_ofNat 16) a1) b1) t1) (bd_sub t1 bd_one))
    (bd_add t1 bd_one))) q3)) (bd_term (bd_mul (bd_mul a2 b2) (bd_mul (bd_mul (bd_mul
    (bd_ofNat 16) w1) (bd_sub t1 bd_one)) (bd_add t1 bd_one))) q3)) (by norm_num) (by
    positivity)

private theorem abs_num3_le {A B z w t Q₁ Q₂ : ℝ}
    (hv : UnitBox A B z w t) (h1 : 0 < Q₁) (h2 : 0 < Q₂) :
    |num3 A B z w t Q₁ Q₂| ≤ 186 * (Q₁ ^ 2 + Q₂ ^ 2) ^ 1 := by
  obtain ⟨a1, a2, a3, b1, b2, b3, z1, w1, t1⟩ := hv
  obtain ⟨q1, q2, q3⟩ := mono_two h1 h2
  unfold num3
  exact bd_le (bd_sum (bd_sum (bd_sum (bd_sum (bd_sum (bd_sum (bd_sum (bd_sum (bd_sum (bd_sum
    (bd_sum (bd_sum (bd_term (bd_mul (bd_neg (bd_ofNat 6)) t1) q1) (bd_term (bd_mul (bd_neg
    (bd_ofNat 4)) (bd_add (bd_mul (bd_ofNat 2) (bd_pow 2 t1)) bd_one)) q3)) (bd_term (bd_mul
    (bd_neg (bd_ofNat 6)) t1) q2)) (bd_term (bd_mul a2 (bd_mul (bd_mul (bd_mul (bd_neg
    (bd_ofNat 4)) b1) t1) (bd_sub (bd_add (bd_mul a1 b1) b1) (bd_ofNat 2)))) q1)) (bd_term
    (bd_mul b2 (bd_mul (bd_mul (bd_neg (bd_ofNat 2)) t1) (bd_sub b1 (bd_ofNat 3)))) q1))
    (bd_term (bd_mul a2 (bd_mul (bd_neg (bd_ofNat 2)) (bd_add (bd_sub (bd_sub (bd_sub (bd_sub
    (bd_add (bd_add (bd_sub (bd_mul (bd_mul (bd_mul (bd_ofNat 4) a1) (bd_pow 2 b1)) (bd_pow 2
    t1)) (bd_mul (bd_mul (bd_ofNat 2) a1) b1)) a1) (bd_mul (bd_mul (bd_ofNat 8) (bd_pow 2 b1))
    (bd_pow 2 t1))) (bd_mul (bd_mul (bd_ofNat 2) (bd_pow 2 b1)) w1)) (bd_mul (bd_ofNat 2)
    (bd_pow 2 b1))) (bd_mul (bd_mul (bd_ofNat 8) b1) (bd_pow 2 t1))) (bd_mul (bd_ofNat 2) b1))
    bd_one))) q3)) (bd_term (bd_mul b2 (bd_mul (bd_neg (bd_ofNat 2)) (bd_sub (bd_sub (bd_sub
    (bd_add (bd_sub (bd_mul (bd_mul (bd_ofNat 4) (bd_pow 2 a1)) (bd_pow 2 t1)) (bd_mul (bd_mul
    (bd_ofNat 2) (bd_pow 2 a1)) w1)) (bd_mul (bd_mul (bd_ofNat 4) b1) (bd_pow 2 t1))) b1)
    (bd_mul (bd_ofNat 4) (bd_pow 2 t1))) (bd_ofNat 3)))) q3)) (bd_term (bd_mul a2 (bd_mul
    (bd_mul (bd_neg (bd_ofNat 2)) t1) (bd_add (bd_sub (bd_add (bd_add (bd_sub (bd_mul (bd_mul
    (bd_ofNat 2) a1) (bd_pow 2 b1)) (bd_mul (bd_mul (bd_ofNat 4) a1) b1)) (bd_mul (bd_ofNat 3)
    a1)) (bd_mul (bd_ofNat 2) (bd_pow 2 b1))) (bd_mul (bd_ofNat 8) b1)) (bd_ofNat 3)))) q2))
    (bd_term (bd_mul b2 (bd_mul (bd_mul (bd_neg (bd_ofNat 4)) t1) (bd_sub b1 (bd_ofNat 3))))
    q2)) (bd_term (bd_mul z1 (bd_mul (bd_mul (bd_mul (bd_mul (bd_neg (bd_ofNat 8)) a1) b1) t1)
    (bd_sub (bd_mul (bd_ofNat 2) (bd_pow 2 t1)) w1))) q3)) (bd_term (bd_mul (bd_mul a2 b2)
    (bd_mul (bd_mul (bd_neg (bd_ofNat 8)) t1) w1)) q1)) (bd_term (bd_mul (bd_mul a2 b2)
    (bd_mul (bd_mul (bd_neg (bd_ofNat 16)) (bd_pow 2 t1)) w1)) q3)) (bd_term (bd_mul (bd_mul
    a2 b2) (bd_mul (bd_mul (bd_neg (bd_ofNat 8)) t1) w1)) q2)) (by norm_num) (by positivity)

private theorem abs_num4_le {A B z w t Q₁ Q₂ : ℝ}
    (hv : UnitBox A B z w t) (h1 : 0 < Q₁) (h2 : 0 < Q₂) :
    |num4 A B z w t Q₁ Q₂| ≤ 298 * (Q₁ ^ 2 + Q₂ ^ 2) ^ 1 := by
  obtain ⟨a1, a2, a3, b1, b2, b3, z1, w1, t1⟩ := hv
  obtain ⟨q1, q2, q3⟩ := mono_two h1 h2
  unfold num4
  exact bd_le (bd_sum (bd_sum (bd_sum (bd_sum (bd_sum (bd_sum (bd_sum (bd_sum (bd_sum (bd_term
    (bd_mul (bd_neg (bd_ofNat 4)) (bd_sub (bd_mul (bd_ofNat 2) (bd_pow 2 t1)) (bd_ofNat 5)))
    q3) (bd_term (bd_mul (bd_mul (bd_neg (bd_ofNat 4)) t1) (bd_sub (bd_mul (bd_ofNat 2)
    (bd_pow 2 t1)) (bd_ofNat 5))) q2)) (bd_term (bd_mul a2 (bd_mul (bd_mul (bd_mul (bd_ofNat
    8) (bd_pow 2 b1)) t1) (bd_add a1 bd_one))) q1)) (bd_term (bd_mul a2 (bd_mul (bd_mul
    (bd_neg (bd_ofNat 8)) b1) (bd_add (bd_sub (bd_add (bd_add (bd_mul (bd_mul (bd_mul (bd_neg
    (bd_ofNat 2)) a1) b1) (bd_pow 2 t1)) a1) (bd_mul (bd_mul b1 (bd_pow 2 t1)) w1)) (bd_mul
    (bd_mul (bd_ofNat 3) b1) (bd_pow 2 t1))) (bd_ofNat 3)))) q3)) (bd_term (bd_mul b2 (bd_mul
    (bd_ofNat 4) (bd_sub (bd_add (bd_add (bd_add (bd_mul (bd_mul (bd_neg (bd_ofNat 2)) (bd_pow
    2 a1)) w1) (bd_mul (bd_mul (bd_ofNat 2) b1) (bd_pow 2 t1))) b1) (bd_mul (bd_ofNat 2)
    (bd_pow 2 t1))) (bd_ofNat 5)))) q3)) (bd_term (bd_mul a2 (bd_mul (bd_mul (bd_ofNat 4) t1)
    (bd_add (bd_sub (bd_add (bd_add (bd_sub (bd_mul (bd_mul (bd_mul (bd_ofNat 2) a1) (bd_pow 2
    b1)) (bd_pow 2 t1)) (bd_mul (bd_mul (bd_ofNat 4) a1) b1)) (bd_mul (bd_ofNat 3) a1))
    (bd_mul (bd_mul (bd_ofNat 2) (bd_pow 2 b1)) (bd_pow 2 t1))) (bd_mul (bd_ofNat 8) b1))
    (bd_ofNat 3)))) q2)) (bd_term (bd_mul b2 (bd_mul (bd_mul (bd_ofNat 8) t1) (bd_sub (bd_add
    (bd_mul b1 (bd_pow 2 t1)) (bd_pow 2 t1)) (bd_ofNat 4)))) q2)) (bd_term (bd_mul z1 (bd_mul
    (bd_mul (bd_mul (bd_mul (bd_neg (bd_ofNat 16)) a1) b1) t1) (bd_sub w1 bd_one))) q3))
    (bd_term (bd_mul (bd_mul a2 b2) (bd_mul (bd_ofNat 16) w1)) q3)) (bd_term (bd_mul (bd_mul
    a2 b2) (bd_mul (bd_mul (bd_ofNat 16) t1) w1)) q2)) (by norm_num) (by positivity)

private theorem abs_num5_le {A B z w t Q₁ Q₂ : ℝ}
    (hv : UnitBox A B z w t) (h1 : 0 < Q₁) (h2 : 0 < Q₂) :
    |num5 A B z w t Q₁ Q₂| ≤ 239 * (Q₁ ^ 2 + Q₂ ^ 2) ^ 2 := by
  obtain ⟨a1, a2, a3, b1, b2, b3, z1, w1, t1⟩ := hv
  obtain ⟨q1, q2, q3, q4, q5⟩ := mono_four h1 h2
  unfold num5
  exact bd_le (bd_sum (bd_sum (bd_sum (bd_sum (bd_sum (bd_sum (bd_sum (bd_sum (bd_sum (bd_sum
    (bd_sum (bd_sum (bd_sum (bd_sum (bd_sum (bd_sum (bd_sum (bd_sum (bd_term (bd_mul (bd_ofNat
    12) t1) q1) (bd_term (bd_mul (bd_ofNat 4) (bd_add (bd_mul (bd_ofNat 5) (bd_pow 2 t1))
    bd_one)) q3)) (bd_term (bd_mul (bd_mul (bd_ofNat 4) t1) (bd_add (bd_pow 2 t1) (bd_ofNat
    2))) q5)) (bd_term (bd_mul a2 (bd_mul (bd_mul (bd_mul (bd_ofNat 4) b1) t1) (bd_sub (bd_add
    (bd_mul a1 b1) b1) (bd_ofNat 4)))) q1)) (bd_term (bd_mul b2 (bd_mul (bd_mul (bd_ofNat 4)
    t1) (bd_sub b1 (bd_ofNat 3)))) q1)) (bd_term (bd_mul a2 (bd_mul (bd_ofNat 2) (bd_add
    (bd_sub (bd_sub (bd_add (bd_add (bd_sub (bd_mul (bd_mul (bd_mul (bd_ofNat 5) a1) (bd_pow 2
    b1)) (bd_pow 2 t1)) (bd_mul (bd_mul (bd_ofNat 2) a1) b1)) (bd_mul (bd_ofNat 2) a1))
    (bd_mul (bd_mul (bd_ofNat 5) (bd_pow 2 b1)) (bd_pow 2 t1))) (bd_mul (bd_mul (bd_ofNat 16)
    b1) (bd_pow 2 t1))) (bd_mul (bd_ofNat 2) b1)) (bd_ofNat 2)))) q3)) (bd_term (bd_mul b2
    (bd_mul (bd_ofNat 4) (bd_sub (bd_sub (bd_sub (bd_add (bd_sub (bd_mul (bd_mul (bd_ofNat 4)
    (bd_pow 2 a1)) (bd_pow 2 t1)) (bd_mul (bd_pow 2 a1) w1)) (bd_mul (bd_mul (bd_ofNat 3) b1)
    (bd_pow 2 t1))) b1) (bd_mul (bd_ofNat 5) (bd_pow 2 t1))) (bd_ofNat 2)))) q3)) (bd_term
    (bd_mul a2 (bd_mul (bd_mul (bd_ofNat 2) t1) (bd_add (bd_sub (bd_sub (bd_add (bd_add
    (bd_add (bd_sub (bd_add (bd_mul (bd_mul (bd_mul (bd_ofNat 2) a1) (bd_pow 2 b1)) (bd_pow 2
    t1)) (bd_mul (bd_mul (bd_ofNat 2) a1) (bd_pow 2 b1))) (bd_mul (bd_mul (bd_ofNat 5) a1)
    b1)) (bd_mul (bd_ofNat 4) a1)) (bd_mul (bd_mul (bd_ofNat 2) (bd_pow 2 b1)) (bd_pow 2 t1)))
    (bd_mul (bd_ofNat 2) (bd_pow 2 b1))) (bd_mul (bd_mul (bd_ofNat 4) b1) (bd_pow 2 t1)))
    (bd_mul (bd_ofNat 9) b1)) (bd_ofNat 4)))) q5)) (bd_term (bd_mul b2 (bd_mul (bd_mul
    (bd_ofNat 2) t1) (bd_sub (bd_sub (bd_add (bd_mul (bd_mul (bd_ofNat 2) b1) (bd_pow 2 t1))
    b1) (bd_mul (bd_ofNat 2) (bd_pow 2 t1))) (bd_ofNat 8)))) q5)) (bd_term (bd_mul a2 (bd_mul
    (bd_mul (bd_mul (bd_ofNat 2) (bd_add a1 bd_one)) b3) (bd_sub (bd_sub (bd_mul b1 (bd_pow 2
    t1)) (bd_pow 2 t1)) (bd_ofNat 2)))) q4)) (bd_term (bd_mul b2 (bd_mul (bd_ofNat 2) (bd_sub
    (bd_sub (bd_mul b1 (bd_pow 2 t1)) (bd_pow 2 t1)) (bd_ofNat 2)))) q4)) (bd_term (bd_mul a2
    (bd_mul (bd_mul (bd_mul (bd_neg (bd_ofNat 2)) t1) (bd_add a1 bd_one)) b3)) q2)) (bd_term
    (bd_mul b2 (bd_mul (bd_neg (bd_ofNat 2)) t1)) q2)) (bd_term (bd_mul z1 (bd_mul (bd_mul
    (bd_mul (bd_mul (bd_ofNat 2) a1) b1) t1) (bd_sub (bd_mul (bd_ofNat 16) (bd_pow 2 t1))
    (bd_mul (bd_ofNat 5) w1)))) q3)) (bd_term (bd_mul z1 (bd_mul (bd_mul (bd_mul (bd_mul
    (bd_ofNat 4) a1) b1) (bd_add (bd_pow 2 t1) bd_one)) (bd_sub (bd_mul (bd_ofNat 2) (bd_pow 2
    t1)) w1))) q5)) (bd_term (bd_mul z1 (bd_mul (bd_mul (bd_mul (bd_mul (bd_neg (bd_ofNat 2))
    a1) b1) t1) w1)) q4)) (bd_term (bd_mul (bd_mul a2 b2) (bd_mul (bd_mul (bd_ofNat 16) t1)
    w1)) q1)) (bd_term (bd_mul (bd_mul a2 b2) (bd_mul (bd_mul (bd_ofNat 32) (bd_pow 2 t1))
    w1)) q3)) (bd_term (bd_mul (bd_mul a2 b2) (bd_mul (bd_mul (bd_mul (bd_ofNat 8) t1) w1)
    (bd_add (bd_pow 2 t1) bd_one))) q5)) (by norm_num) (by positivity)

private theorem abs_num6_le {A B z w t Q₁ Q₂ : ℝ}
    (hv : UnitBox A B z w t) (h1 : 0 < Q₁) (h2 : 0 < Q₂) :
    |num6 A B z w t Q₁ Q₂| ≤ 1066 * (Q₁ ^ 2 + Q₂ ^ 2) ^ 2 := by
  obtain ⟨a1, a2, a3, b1, b2, b3, z1, w1, t1⟩ := hv
  obtain ⟨q1, q2, q3, q4, q5⟩ := mono_four h1 h2
  unfold num6
  exact bd_le (bd_sum (bd_sum (bd_sum (bd_sum (bd_sum (bd_sum (bd_sum (bd_sum (bd_sum (bd_sum
    (bd_sum (bd_sum (bd_sum (bd_sum (bd_sum (bd_sum (bd_sum (bd_sum (bd_sum (bd_sum (bd_sum
    (bd_term (bd_mul (bd_mul (bd_mul (bd_ofNat 12) t1) (bd_sub t1 bd_one)) (bd_add t1 bd_one))
    q1) (bd_term (bd_mul (bd_ofNat 4) (bd_sub (bd_sub (bd_mul (bd_ofNat 2) (bd_pow 4 t1))
    (bd_pow 2 t1)) (bd_ofNat 4))) q3)) (bd_term (bd_mul (bd_mul (bd_mul (bd_ofNat 12) t1)
    (bd_sub t1 (bd_ofNat 2))) (bd_add t1 (bd_ofNat 2))) q5)) (bd_term (bd_mul (bd_ofNat 4)
    (bd_sub (bd_sub (bd_mul (bd_ofNat 2) (bd_pow 4 t1)) (bd_mul (bd_ofNat 5) (bd_pow 2 t1)))
    (bd_ofNat 6))) q4)) (bd_term (bd_mul (bd_mul (bd_ofNat 4) t1) (bd_sub (bd_mul (bd_ofNat 2)
    (bd_pow 2 t1)) (bd_ofNat 5))) q2)) (bd_term (bd_mul a2 (bd_mul (bd_mul (bd_mul (bd_mul
    (bd_mul (bd_neg (bd_ofNat 2)) (bd_pow 2 b1)) t1) (bd_add a1 bd_one)) (bd_sub (bd_mul
    (bd_ofNat 2) t1) bd_one)) (bd_add (bd_mul (bd_ofNat 2) t1) bd_one))) q1)) (bd_term (bd_mul
    b2 (bd_mul (bd_mul (bd_mul (bd_mul (bd_neg (bd_ofNat 12)) t1) (bd_add b1 bd_one)) (bd_sub
    t1 bd_one)) (bd_add t1 bd_one))) q1)) (bd_term (bd_mul a2 (bd_mul (bd_mul (bd_neg
    (bd_ofNat 2)) b1) (bd_sub (bd_sub (bd_add (bd_add (bd_add (bd_sub (bd_add (bd_mul (bd_mul
    (bd_mul (bd_ofNat 4) a1) b1) (bd_pow 4 t1)) (bd_mul (bd_mul (bd_mul (bd_ofNat 11) a1) b1)
    (bd_pow 2 t1))) (bd_mul (bd_mul (bd_ofNat 4) a1) (bd_pow 2 t1))) a1) (bd_mul (bd_mul
    (bd_ofNat 4) b1) (bd_pow 4 t1))) (bd_mul (bd_mul (bd_ofNat 11) b1) (bd_pow 2 t1))) (bd_mul
    (bd_ofNat 8) (bd_pow 2 t1))) (bd_ofNat 3)))) q3)) (bd_term (bd_mul b2 (bd_mul (bd_neg
    (bd_ofNat 2)) (bd_sub (bd_sub (bd_add (bd_sub (bd_add (bd_add (bd_add (bd_mul (bd_mul
    (bd_mul (bd_neg (bd_ofNat 4)) (bd_pow 2 a1)) (bd_pow 2 t1)) w1) (bd_mul (bd_pow 2 a1) w1))
    (bd_mul (bd_mul (bd_ofNat 4) b1) (bd_pow 4 t1))) (bd_mul (bd_mul (bd_ofNat 6) b1) (bd_pow
    2 t1))) (bd_mul (bd_ofNat 5) b1)) (bd_mul (bd_ofNat 4) (bd_pow 4 t1))) (bd_mul (bd_ofNat
    2) (bd_pow 2 t1))) (bd_ofNat 8)))) q3)) (bd_term (bd_mul a2 (bd_mul (bd_mul (bd_neg
    (bd_ofNat 2)) t1) (bd_add (bd_sub (bd_sub (bd_add (bd_add (bd_add (bd_sub (bd_sub (bd_add
    (bd_mul (bd_mul (bd_mul (bd_ofNat 18) a1) (bd_pow 2 b1)) (bd_pow 2 t1)) (bd_mul (bd_mul
    (bd_ofNat 9) a1) (bd_pow 2 b1))) (bd_mul (bd_mul (bd_mul (bd_ofNat 4) a1) b1) (bd_pow 2
    t1))) (bd_mul (bd_mul (bd_ofNat 11) a1) b1)) (bd_mul (bd_ofNat 5) a1)) (bd_mul (bd_mul
    (bd_ofNat 18) (bd_pow 2 b1)) (bd_pow 2 t1))) (bd_mul (bd_ofNat 9) (bd_pow 2 b1))) (bd_mul
    (bd_mul (bd_ofNat 8) b1) (bd_pow 2 t1))) (bd_mul (bd_ofNat 31) b1)) (bd_ofNat 5)))) q5))
    (bd_term (bd_mul b2 (bd_mul (bd_mul (bd_neg (bd_ofNat 2)) t1) (bd_sub (bd_add (bd_add
    (bd_mul (bd_mul (bd_ofNat 14) b1) (bd_pow 2 t1)) (bd_mul (bd_ofNat 2) b1)) (bd_mul
    (bd_ofNat 6) (bd_pow 2 t1))) (bd_ofNat 29)))) q5)) (bd_term (bd_mul a2 (bd_mul (bd_neg
    (bd_ofNat 2)) (bd_add (bd_add (bd_sub (bd_sub (bd_sub (bd_sub (bd_add (bd_sub (bd_add
    (bd_add (bd_add (bd_sub (bd_sub (bd_add (bd_mul (bd_mul (bd_mul (bd_ofNat 4) a1) (bd_pow 2
    b1)) (bd_pow 4 t1)) (bd_mul (bd_mul (bd_mul (bd_ofNat 17) a1) (bd_pow 2 b1)) (bd_pow 2
    t1))) (bd_mul (bd_mul (bd_mul (bd_ofNat 18) a1) b1) (bd_pow 2 t1))) (bd_mul (bd_mul
    (bd_ofNat 9) a1) b1)) (bd_mul (bd_mul (bd_ofNat 11) a1) (bd_pow 2 t1))) (bd_mul (bd_ofNat
    5) a1)) (bd_mul (bd_mul (bd_ofNat 4) (bd_pow 2 b1)) (bd_pow 4 t1))) (bd_mul (bd_mul
    (bd_mul (bd_ofNat 4) (bd_pow 2 b1)) (bd_pow 2 t1)) w1)) (bd_mul (bd_mul (bd_ofNat 21)
    (bd_pow 2 b1)) (bd_pow 2 t1))) (bd_mul (bd_mul (bd_ofNat 2) (bd_pow 2 b1)) w1)) (bd_mul
    (bd_ofNat 2) (bd_pow 2 b1))) (bd_mul (bd_mul (bd_ofNat 34) b1) (bd_pow 2 t1))) (bd_mul
    (bd_ofNat 17) b1)) (bd_mul (bd_ofNat 11) (bd_pow 2 t1))) (bd_ofNat 5)))) q4)) (bd_term
    (bd_mul b2 (bd_mul (bd_neg (bd_ofNat 2)) (bd_sub (bd_sub (bd_add (bd_add (bd_mul (bd_mul
    (bd_ofNat 4) b1) (bd_pow 4 t1)) (bd_mul (bd_mul (bd_ofNat 13) b1) (bd_pow 2 t1))) (bd_mul
    (bd_ofNat 4) (bd_pow 4 t1))) (bd_mul (bd_ofNat 21) (bd_pow 2 t1))) (bd_ofNat 17)))) q4))
    (bd_term (bd_mul a2 (bd_mul (bd_mul (bd_neg (bd_ofNat 2)) t1) (bd_add (bd_add (bd_sub
    (bd_sub (bd_add (bd_add (bd_add (bd_add (bd_sub (bd_sub (bd_add (bd_mul (bd_mul (bd_mul
    (bd_ofNat 4) a1) (bd_pow 2 b1)) (bd_pow 2 t1)) (bd_mul (bd_mul (bd_ofNat 2) a1) (bd_pow 2
    b1))) (bd_mul (bd_mul (bd_mul (bd_ofNat 4) a1) b1) (bd_pow 2 t1))) (bd_mul (bd_mul
    (bd_ofNat 17) a1) b1)) (bd_mul (bd_mul (bd_ofNat 4) a1) (bd_pow 2 t1))) (bd_mul (bd_ofNat
    13) a1)) (bd_mul (bd_mul (bd_ofNat 4) (bd_pow 2 b1)) (bd_pow 2 t1))) (bd_mul (bd_ofNat 2)
    (bd_pow 2 b1))) (bd_mul (bd_mul (bd_ofNat 4) b1) (bd_pow 2 t1))) (bd_mul (bd_ofNat 25)
    b1)) (bd_mul (bd_ofNat 4) (bd_pow 2 t1))) (bd_ofNat 13)))) q2)) (bd_term (bd_mul b2
    (bd_mul (bd_mul (bd_neg (bd_ofNat 2)) t1) (bd_sub (bd_add (bd_mul (bd_mul (bd_ofNat 4) b1)
    (bd_pow 2 t1)) (bd_mul (bd_ofNat 2) b1)) (bd_ofNat 23)))) q2)) (bd_term (bd_mul z1 (bd_mul
    (bd_mul (bd_mul (bd_mul (bd_ofNat 2) a1) b1) t1) (bd_sub (bd_add (bd_sub (bd_mul (bd_mul
    (bd_ofNat 4) (bd_pow 2 t1)) w1) (bd_mul (bd_ofNat 4) (bd_pow 2 t1))) (bd_mul (bd_ofNat 11)
    w1)) (bd_ofNat 4)))) q3)) (bd_term (bd_mul z1 (bd_mul (bd_mul (bd_mul (bd_neg (bd_ofNat
    2)) a1) b1) (bd_sub (bd_add (bd_sub (bd_mul (bd_ofNat 4) (bd_pow 4 t1)) (bd_mul (bd_mul
    (bd_ofNat 18) (bd_pow 2 t1)) w1)) (bd_mul (bd_ofNat 20) (bd_pow 2 t1))) (bd_mul (bd_ofNat
    9) w1)))) q5)) (bd_term (bd_mul z1 (bd_mul (bd_mul (bd_mul (bd_mul (bd_ofNat 2) a1) b1)
    t1) (bd_sub (bd_add (bd_sub (bd_mul (bd_mul (bd_ofNat 4) (bd_pow 2 t1)) w1) (bd_mul
    (bd_ofNat 16) (bd_pow 2 t1))) (bd_mul (bd_ofNat 17) w1)) (bd_ofNat 8)))) q4)) (bd_term
    (bd_mul (bd_mul a2 b2) (bd_mul (bd_mul (bd_neg (bd_ofNat 8)) w1) (bd_add (bd_pow 2 t1)
    bd_one))) q3)) (bd_term (bd_mul (bd_mul a2 b2) (bd_mul (bd_mul (bd_mul (bd_neg (bd_ofNat
    8)) t1) w1) (bd_add (bd_pow 2 t1) (bd_ofNat 5)))) q5)) (bd_term (bd_mul (bd_mul a2 b2)
    (bd_mul (bd_mul (bd_neg (bd_ofNat 16)) w1) (bd_add (bd_mul (bd_ofNat 2) (bd_pow 2 t1))
    bd_one))) q4)) (bd_term (bd_mul (bd_mul a2 b2) (bd_mul (bd_mul (bd_neg (bd_ofNat 16)) t1)
    w1)) q2)) (by norm_num) (by positivity)

private theorem abs_num7_le {A B z w t Q₁ Q₂ : ℝ}
    (hv : UnitBox A B z w t) (h1 : 0 < Q₁) (h2 : 0 < Q₂) :
    |num7 A B z w t Q₁ Q₂| ≤ 346 * (Q₁ ^ 2 + Q₂ ^ 2) ^ 2 := by
  obtain ⟨a1, a2, a3, b1, b2, b3, z1, w1, t1⟩ := hv
  obtain ⟨q1, q2, q3, q4, q5⟩ := mono_four h1 h2
  unfold num7
  exact bd_le (bd_sum (bd_sum (bd_sum (bd_sum (bd_sum (bd_sum (bd_sum (bd_sum (bd_sum (bd_sum
    (bd_sum (bd_sum (bd_sum (bd_sum (bd_sum (bd_sum (bd_sum (bd_term (bd_mul (bd_mul (bd_mul
    (bd_ofNat 12) t1) (bd_sub t1 bd_one)) (bd_add t1 bd_one)) q1) (bd_term (bd_mul (bd_ofNat
    4) (bd_sub (bd_sub (bd_mul (bd_ofNat 2) (bd_pow 4 t1)) (bd_mul (bd_ofNat 4) (bd_pow 2
    t1))) bd_one)) q3)) (bd_term (bd_mul (bd_mul (bd_neg (bd_ofNat 4)) t1) (bd_add (bd_pow 2
    t1) (bd_ofNat 2))) q5)) (bd_term (bd_mul a2 (bd_mul (bd_mul (bd_mul (bd_mul (bd_mul
    (bd_neg (bd_ofNat 2)) (bd_pow 2 b1)) t1) (bd_add a1 bd_one)) (bd_sub (bd_mul (bd_ofNat 2)
    t1) bd_one)) (bd_add (bd_mul (bd_ofNat 2) t1) bd_one))) q1)) (bd_term (bd_mul b2 (bd_mul
    (bd_mul (bd_mul (bd_mul (bd_neg (bd_ofNat 12)) t1) (bd_add b1 bd_one)) (bd_sub t1 bd_one))
    (bd_add t1 bd_one))) q1)) (bd_term (bd_mul a2 (bd_mul (bd_mul (bd_neg (bd_ofNat 2)) b1)
    (bd_sub (bd_sub (bd_add (bd_add (bd_add (bd_sub (bd_add (bd_mul (bd_mul (bd_mul (bd_ofNat
    4) a1) b1) (bd_pow 4 t1)) (bd_mul (bd_mul (bd_mul (bd_ofNat 3) a1) b1) (bd_pow 2 t1)))
    (bd_mul (bd_mul (bd_ofNat 4) a1) (bd_pow 2 t1))) a1) (bd_mul (bd_mul (bd_ofNat 4) b1)
    (bd_pow 4 t1))) (bd_mul (bd_mul (bd_ofNat 3) b1) (bd_pow 2 t1))) (bd_mul (bd_ofNat 8)
    (bd_pow 2 t1))) (bd_ofNat 3)))) q3)) (bd_term (bd_mul b2 (bd_mul (bd_neg (bd_ofNat 2))
    (bd_sub (bd_sub (bd_add (bd_add (bd_add (bd_add (bd_mul (bd_mul (bd_mul (bd_neg (bd_ofNat
    4)) (bd_pow 2 a1)) (bd_pow 2 t1)) w1) (bd_mul (bd_pow 2 a1) w1)) (bd_mul (bd_mul (bd_ofNat
    4) b1) (bd_pow 4 t1))) b1) (bd_mul (bd_ofNat 4) (bd_pow 4 t1))) (bd_mul (bd_ofNat 8)
    (bd_pow 2 t1))) (bd_ofNat 2)))) q3)) (bd_term (bd_mul a2 (bd_mul (bd_mul (bd_neg (bd_ofNat
    2)) t1) (bd_add (bd_sub (bd_sub (bd_sub (bd_add (bd_add (bd_sub (bd_sub (bd_sub (bd_mul
    (bd_mul (bd_mul (bd_ofNat 6) a1) (bd_pow 2 b1)) (bd_pow 2 t1)) (bd_mul a1 (bd_pow 2 b1)))
    (bd_mul (bd_mul (bd_mul (bd_ofNat 4) a1) b1) (bd_pow 2 t1))) (bd_mul (bd_mul (bd_ofNat 3)
    a1) b1)) (bd_mul (bd_ofNat 5) a1)) (bd_mul (bd_mul (bd_ofNat 6) (bd_pow 2 b1)) (bd_pow 2
    t1))) (bd_pow 2 b1)) (bd_mul (bd_mul (bd_ofNat 8) b1) (bd_pow 2 t1))) (bd_mul (bd_ofNat 7)
    b1)) (bd_ofNat 5)))) q5)) (bd_term (bd_mul b2 (bd_mul (bd_mul (bd_neg (bd_ofNat 2)) t1)
    (bd_sub (bd_sub (bd_sub (bd_mul (bd_mul (bd_ofNat 6) b1) (bd_pow 2 t1)) (bd_mul (bd_ofNat
    2) b1)) (bd_mul (bd_ofNat 2) (bd_pow 2 t1))) (bd_ofNat 9)))) q5)) (bd_term (bd_mul a2
    (bd_mul (bd_mul (bd_mul (bd_neg (bd_ofNat 2)) (bd_add a1 bd_one)) b3) (bd_add (bd_sub
    (bd_mul b1 (bd_pow 2 t1)) (bd_mul (bd_ofNat 5) (bd_pow 2 t1))) bd_one))) q4)) (bd_term
    (bd_mul b2 (bd_mul (bd_neg (bd_ofNat 2)) (bd_add (bd_sub (bd_mul b1 (bd_pow 2 t1)) (bd_mul
    (bd_ofNat 5) (bd_pow 2 t1))) bd_one))) q4)) (bd_term (bd_mul a2 (bd_mul (bd_mul (bd_mul
    (bd_ofNat 2) t1) (bd_add a1 bd_one)) b3)) q2)) (bd_term (bd_mul b2 (bd_mul (bd_ofNat 2)
    t1)) q2)) (bd_term (bd_mul z1 (bd_mul (bd_mul (bd_mul (bd_mul (bd_ofNat 2) a1) b1) t1)
    (bd_sub (bd_add (bd_sub (bd_mul (bd_mul (bd_ofNat 4) (bd_pow 2 t1)) w1) (bd_mul (bd_ofNat
    4) (bd_pow 2 t1))) (bd_mul (bd_ofNat 3) w1)) (bd_ofNat 4)))) q3)) (bd_term (bd_mul z1
    (bd_mul (bd_mul (bd_mul (bd_neg (bd_ofNat 2)) a1) b1) (bd_add (bd_add (bd_sub (bd_mul
    (bd_ofNat 4) (bd_pow 4 t1)) (bd_mul (bd_mul (bd_ofNat 6) (bd_pow 2 t1)) w1)) (bd_mul
    (bd_ofNat 4) (bd_pow 2 t1))) w1))) q5)) (bd_term (bd_mul z1 (bd_mul (bd_mul (bd_mul
    (bd_mul (bd_ofNat 2) a1) b1) t1) w1)) q4)) (bd_term (bd_mul (bd_mul a2 b2) (bd_mul (bd_mul
    (bd_neg (bd_ofNat 8)) w1) (bd_add (bd_pow 2 t1) bd_one))) q3)) (bd_term (bd_mul (bd_mul a2
    b2) (bd_mul (bd_mul (bd_mul (bd_neg (bd_ofNat 8)) t1) w1) (bd_add (bd_pow 2 t1) bd_one)))
    q5)) (by norm_num) (by positivity)

private theorem abs_num8_le {A B z w t Q₁ Q₂ : ℝ}
    (hv : UnitBox A B z w t) (h1 : 0 < Q₁) (h2 : 0 < Q₂) :
    |num8 A B z w t Q₁ Q₂| ≤ 293 * (Q₁ ^ 2 + Q₂ ^ 2) ^ 2 := by
  obtain ⟨a1, a2, a3, b1, b2, b3, z1, w1, t1⟩ := hv
  obtain ⟨q1, q2, q3, q4, q5⟩ := mono_four h1 h2
  unfold num8
  exact bd_le (bd_sum (bd_sum (bd_sum (bd_sum (bd_sum (bd_sum (bd_sum (bd_sum (bd_sum (bd_sum
    (bd_sum (bd_sum (bd_sum (bd_term (bd_mul (bd_mul (bd_ofNat 4) t1) (bd_sub (bd_mul
    (bd_ofNat 2) (bd_pow 2 t1)) (bd_ofNat 5))) q1) (bd_term (bd_mul (bd_ofNat 4) (bd_sub
    (bd_sub (bd_mul (bd_ofNat 2) (bd_pow 4 t1)) (bd_mul (bd_ofNat 4) (bd_pow 2 t1))) bd_one))
    q3)) (bd_term (bd_mul a2 (bd_mul (bd_mul (bd_mul (bd_neg (bd_ofNat 4)) b1) t1) (bd_sub
    (bd_add (bd_add (bd_add (bd_mul (bd_mul (bd_mul (bd_ofNat 2) a1) b1) (bd_pow 2 t1))
    (bd_mul a1 b1)) (bd_mul (bd_mul (bd_ofNat 2) b1) (bd_pow 2 t1))) b1) (bd_ofNat 4)))) q1))
    (bd_term (bd_mul b2 (bd_mul (bd_mul (bd_neg (bd_ofNat 4)) t1) (bd_sub (bd_add (bd_sub
    (bd_mul (bd_mul (bd_ofNat 2) b1) (bd_pow 2 t1)) b1) (bd_mul (bd_ofNat 2) (bd_pow 2 t1)))
    (bd_ofNat 5)))) q1)) (bd_term (bd_mul a2 (bd_mul (bd_neg (bd_ofNat 4)) (bd_add (bd_sub
    (bd_sub (bd_add (bd_add (bd_add (bd_sub (bd_sub (bd_add (bd_mul (bd_mul (bd_mul (bd_ofNat
    2) a1) (bd_pow 2 b1)) (bd_pow 4 t1)) (bd_mul (bd_mul (bd_mul (bd_ofNat 4) a1) (bd_pow 2
    b1)) (bd_pow 2 t1))) (bd_mul (bd_mul (bd_mul (bd_ofNat 2) a1) b1) (bd_pow 2 t1))) (bd_mul
    a1 b1)) a1) (bd_mul (bd_mul (bd_ofNat 2) (bd_pow 2 b1)) (bd_pow 4 t1))) (bd_mul (bd_mul
    (bd_ofNat 4) (bd_pow 2 b1)) (bd_pow 2 t1))) (bd_mul (bd_mul (bd_ofNat 6) b1) (bd_pow 2
    t1))) b1) bd_one))) q3)) (bd_term (bd_mul b2 (bd_mul (bd_neg (bd_ofNat 4)) (bd_sub (bd_sub
    (bd_add (bd_sub (bd_add (bd_add (bd_sub (bd_add (bd_mul (bd_mul (bd_mul (bd_neg (bd_ofNat
    2)) (bd_pow 2 a1)) (bd_pow 2 t1)) w1) (bd_mul (bd_mul (bd_ofNat 4) (bd_pow 2 a1)) (bd_pow
    2 t1))) (bd_mul (bd_pow 2 a1) w1)) (bd_mul (bd_mul (bd_ofNat 2) b1) (bd_pow 4 t1)))
    (bd_mul (bd_mul (bd_ofNat 2) b1) (bd_pow 2 t1))) b1) (bd_mul (bd_ofNat 2) (bd_pow 4 t1)))
    (bd_mul (bd_ofNat 4) (bd_pow 2 t1))) (bd_ofNat 2)))) q3)) (bd_term (bd_mul a2 (bd_mul
    (bd_mul (bd_mul (bd_mul (bd_neg (bd_ofNat 4)) t1) (bd_add a1 bd_one)) b3) (bd_sub (bd_add
    (bd_mul (bd_mul (bd_ofNat 2) b1) (bd_pow 2 t1)) b1) (bd_ofNat 3)))) q5)) (bd_term (bd_mul
    b2 (bd_mul (bd_mul (bd_neg (bd_ofNat 4)) t1) (bd_sub (bd_add (bd_mul (bd_mul (bd_ofNat 2)
    b1) (bd_pow 2 t1)) b1) (bd_ofNat 3)))) q5)) (bd_term (bd_mul a2 (bd_mul (bd_mul (bd_mul
    (bd_ofNat 4) (bd_add a1 bd_one)) b3) (bd_add (bd_mul (bd_ofNat 2) (bd_pow 2 t1)) bd_one)))
    q4)) (bd_term (bd_mul b2 (bd_mul (bd_ofNat 4) (bd_add (bd_mul (bd_ofNat 2) (bd_pow 2 t1))
    bd_one))) q4)) (bd_term (bd_mul z1 (bd_mul (bd_mul (bd_mul (bd_mul (bd_ofNat 8) a1) b1)
    t1) (bd_add (bd_sub (bd_mul (bd_pow 2 t1) w1) (bd_mul (bd_ofNat 2) (bd_pow 2 t1))) (bd_mul
    (bd_ofNat 2) w1)))) q3)) (bd_term (bd_mul z1 (bd_mul (bd_mul (bd_mul (bd_mul (bd_ofNat 4)
    a1) b1) w1) (bd_add (bd_mul (bd_ofNat 2) (bd_pow 2 t1)) bd_one))) q5)) (bd_term (bd_mul
    (bd_mul a2 b2) (bd_mul (bd_mul (bd_neg (bd_ofNat 16)) t1) w1)) q1)) (bd_term (bd_mul
    (bd_mul a2 b2) (bd_mul (bd_mul (bd_neg (bd_ofNat 16)) (bd_pow 2 t1)) w1)) q3)) (by
    norm_num) (by positivity)

private theorem abs_num9_le {A B z w t Q₁ Q₂ : ℝ}
    (hv : UnitBox A B z w t) (h1 : 0 < Q₁) (h2 : 0 < Q₂) :
    |num9 A B z w t Q₁ Q₂| ≤ 148 * (Q₁ ^ 2 + Q₂ ^ 2) ^ 1 := by
  obtain ⟨a1, a2, a3, b1, b2, b3, z1, w1, t1⟩ := hv
  obtain ⟨q1, q2, q3⟩ := mono_two h1 h2
  unfold num9
  exact bd_le (bd_sum (bd_sum (bd_sum (bd_sum (bd_sum (bd_sum (bd_sum (bd_sum (bd_sum (bd_sum
    (bd_sum (bd_sum (bd_term (bd_mul (bd_ofNat 6) t1) q1) (bd_term (bd_mul (bd_ofNat 4)
    (bd_add (bd_pow 2 t1) (bd_ofNat 2))) q3)) (bd_term (bd_mul (bd_ofNat 6) t1) q2)) (bd_term
    (bd_mul a2 (bd_mul (bd_mul (bd_mul (bd_ofNat 2) b1) t1) (bd_sub (bd_add (bd_mul a1 b1) b1)
    (bd_ofNat 4)))) q1)) (bd_term (bd_mul b2 (bd_mul (bd_mul (bd_ofNat 2) t1) (bd_sub b1
    (bd_ofNat 3)))) q1)) (bd_term (bd_mul a2 (bd_mul (bd_ofNat 2) (bd_add (bd_sub (bd_sub
    (bd_sub (bd_sub (bd_add (bd_add (bd_sub (bd_mul (bd_mul (bd_mul (bd_ofNat 2) a1) (bd_pow 2
    b1)) (bd_pow 2 t1)) (bd_mul a1 b1)) a1) (bd_mul (bd_mul (bd_ofNat 6) (bd_pow 2 b1))
    (bd_pow 2 t1))) (bd_mul (bd_pow 2 b1) w1)) (bd_pow 2 b1)) (bd_mul (bd_mul (bd_ofNat 4) b1)
    (bd_pow 2 t1))) (bd_mul (bd_ofNat 5) b1)) bd_one))) q3)) (bd_term (bd_mul b2 (bd_mul
    (bd_ofNat 2) (bd_sub (bd_sub (bd_add (bd_sub (bd_mul (bd_mul (bd_ofNat 4) (bd_pow 2 a1))
    (bd_pow 2 t1)) (bd_mul (bd_pow 2 a1) w1)) (bd_mul (bd_mul (bd_ofNat 2) b1) (bd_pow 2 t1)))
    (bd_mul (bd_ofNat 2) (bd_pow 2 t1))) (bd_ofNat 5)))) q3)) (bd_term (bd_mul a2 (bd_mul
    (bd_mul (bd_ofNat 2) t1) (bd_add (bd_sub (bd_add (bd_add (bd_sub (bd_mul a1 (bd_pow 2 b1))
    (bd_mul (bd_mul (bd_ofNat 2) a1) b1)) (bd_mul (bd_ofNat 2) a1)) (bd_pow 2 b1)) (bd_mul
    (bd_ofNat 6) b1)) (bd_ofNat 2)))) q2)) (bd_term (bd_mul b2 (bd_mul (bd_mul (bd_ofNat 2)
    t1) (bd_sub b1 (bd_ofNat 5)))) q2)) (bd_term (bd_mul z1 (bd_mul (bd_mul (bd_mul (bd_mul
    (bd_ofNat 4) a1) b1) t1) (bd_add (bd_sub (bd_mul (bd_ofNat 2) (bd_pow 2 t1)) w1) (bd_ofNat
    2)))) q3)) (bd_term (bd_mul (bd_mul a2 b2) (bd_mul (bd_mul (bd_ofNat 8) t1) w1)) q1))
    (bd_term (bd_mul (bd_mul a2 b2) (bd_mul (bd_mul (bd_ofNat 8) w1) (bd_add (bd_pow 2 t1)
    bd_one))) q3)) (bd_term (bd_mul (bd_mul a2 b2) (bd_mul (bd_mul (bd_ofNat 8) t1) w1)) q2))
    (by norm_num) (by positivity)

private theorem abs_num10_le {A B z w t Q₁ Q₂ : ℝ}
    (hv : UnitBox A B z w t) (h1 : 0 < Q₁) (h2 : 0 < Q₂) :
    |num10 A B z w t Q₁ Q₂| ≤ 172 * (Q₁ ^ 2 + Q₂ ^ 2) ^ 2 := by
  obtain ⟨a1, a2, a3, b1, b2, b3, z1, w1, t1⟩ := hv
  obtain ⟨q1, q2, q3, q4, q5⟩ := mono_four h1 h2
  unfold num10
  exact bd_le (bd_sum (bd_sum (bd_sum (bd_sum (bd_sum (bd_sum (bd_sum (bd_sum (bd_sum (bd_sum
    (bd_sum (bd_sum (bd_sum (bd_sum (bd_sum (bd_sum (bd_sum (bd_term (bd_mul (bd_mul (bd_neg
    (bd_ofNat 4)) (bd_sub t1 bd_one)) (bd_add t1 bd_one)) q3) (bd_term (bd_mul (bd_mul (bd_mul
    (bd_neg (bd_ofNat 4)) t1) (bd_sub t1 bd_one)) (bd_add t1 bd_one)) q5)) (bd_term (bd_mul
    (bd_mul (bd_neg (bd_ofNat 4)) (bd_sub t1 bd_one)) (bd_add t1 bd_one)) q4)) (bd_term
    (bd_mul a2 (bd_mul (bd_mul (bd_mul (bd_neg (bd_ofNat 2)) (bd_pow 2 b1)) t1) (bd_add a1
    bd_one))) q1)) (bd_term (bd_mul a2 (bd_mul (bd_mul (bd_neg (bd_ofNat 2)) b1) (bd_add
    (bd_sub (bd_add (bd_sub (bd_mul (bd_mul (bd_mul (bd_ofNat 3) a1) b1) (bd_pow 2 t1)) a1)
    (bd_mul (bd_mul (bd_ofNat 3) b1) (bd_pow 2 t1))) (bd_mul (bd_ofNat 4) (bd_pow 2 t1)))
    (bd_ofNat 3)))) q3)) (bd_term (bd_mul b2 (bd_mul (bd_neg (bd_ofNat 2)) (bd_add (bd_sub
    (bd_sub (bd_add (bd_mul (bd_neg (bd_pow 2 a1)) w1) (bd_mul (bd_mul (bd_ofNat 2) b1)
    (bd_pow 2 t1))) b1) (bd_mul (bd_ofNat 2) (bd_pow 2 t1))) (bd_ofNat 2)))) q3)) (bd_term
    (bd_mul a2 (bd_mul (bd_mul (bd_neg (bd_ofNat 2)) t1) (bd_add (bd_add (bd_sub (bd_add
    (bd_add (bd_add (bd_sub (bd_add (bd_mul (bd_mul (bd_mul (bd_ofNat 2) a1) (bd_pow 2 b1))
    (bd_pow 2 t1)) (bd_mul (bd_mul (bd_ofNat 2) a1) (bd_pow 2 b1))) (bd_mul (bd_mul (bd_ofNat
    3) a1) b1)) a1) (bd_mul (bd_mul (bd_ofNat 2) (bd_pow 2 b1)) (bd_pow 2 t1))) (bd_mul
    (bd_ofNat 2) (bd_pow 2 b1))) (bd_mul (bd_mul (bd_ofNat 4) b1) (bd_pow 2 t1))) b1)
    bd_one))) q5)) (bd_term (bd_mul b2 (bd_mul (bd_mul (bd_neg (bd_ofNat 2)) t1) (bd_add
    (bd_sub (bd_mul (bd_mul (bd_ofNat 2) b1) (bd_pow 2 t1)) (bd_mul (bd_ofNat 2) (bd_pow 2
    t1))) bd_one))) q5)) (bd_term (bd_mul a2 (bd_mul (bd_neg (bd_ofNat 2)) (bd_add (bd_add
    (bd_add (bd_sub (bd_sub (bd_sub (bd_add (bd_add (bd_add (bd_sub (bd_sub (bd_mul (bd_mul
    (bd_mul (bd_ofNat 3) a1) (bd_pow 2 b1)) (bd_pow 2 t1)) (bd_mul (bd_mul (bd_mul (bd_ofNat
    2) a1) b1) (bd_pow 2 t1))) (bd_mul (bd_mul (bd_ofNat 2) a1) b1)) (bd_mul a1 (bd_pow 2
    t1))) a1) (bd_mul (bd_mul (bd_ofNat 3) (bd_pow 2 b1)) (bd_pow 2 t1))) (bd_mul (bd_pow 2
    b1) w1)) (bd_pow 2 b1)) (bd_mul (bd_mul (bd_ofNat 6) b1) (bd_pow 2 t1))) (bd_mul (bd_ofNat
    2) b1)) (bd_pow 2 t1)) bd_one))) q4)) (bd_term (bd_mul b2 (bd_mul (bd_mul (bd_neg
    (bd_ofNat 2)) b3) (bd_sub (bd_mul (bd_ofNat 3) (bd_pow 2 t1)) bd_one))) q4)) (bd_term
    (bd_mul a2 (bd_mul (bd_mul (bd_mul (bd_mul (bd_neg (bd_ofNat 2)) t1) (bd_add a1 bd_one))
    (bd_sub b1 (bd_ofNat 2))) b3)) q2)) (bd_term (bd_mul b2 (bd_mul (bd_mul (bd_neg (bd_ofNat
    2)) t1) (bd_sub b1 (bd_ofNat 2)))) q2)) (bd_term (bd_mul z1 (bd_mul (bd_mul (bd_mul
    (bd_mul (bd_neg (bd_ofNat 2)) a1) b1) t1) (bd_sub (bd_sub (bd_mul (bd_ofNat 4) (bd_pow 2
    t1)) (bd_mul (bd_ofNat 3) w1)) (bd_ofNat 4)))) q3)) (bd_term (bd_mul z1 (bd_mul (bd_mul
    (bd_mul (bd_neg (bd_ofNat 4)) a1) b1) (bd_sub (bd_sub (bd_sub (bd_mul (bd_ofNat 2) (bd_pow
    4 t1)) (bd_mul (bd_pow 2 t1) w1)) (bd_mul (bd_ofNat 2) (bd_pow 2 t1))) w1))) q5)) (bd_term
    (bd_mul z1 (bd_mul (bd_mul (bd_mul (bd_mul (bd_neg (bd_ofNat 2)) a1) b1) t1) (bd_sub
    (bd_sub (bd_mul (bd_ofNat 4) (bd_pow 2 t1)) (bd_mul (bd_ofNat 3) w1)) (bd_ofNat 4)))) q4))
    (bd_term (bd_mul (bd_mul a2 b2) (bd_mul (bd_mul (bd_mul (bd_neg (bd_ofNat 8)) w1) (bd_sub
    t1 bd_one)) (bd_add t1 bd_one))) q3)) (bd_term (bd_mul (bd_mul a2 b2) (bd_mul (bd_mul
    (bd_mul (bd_mul (bd_neg (bd_ofNat 8)) t1) w1) (bd_sub t1 bd_one)) (bd_add t1 bd_one)))
    q5)) (bd_term (bd_mul (bd_mul a2 b2) (bd_mul (bd_mul (bd_mul (bd_neg (bd_ofNat 8)) w1)
    (bd_sub t1 bd_one)) (bd_add t1 bd_one))) q4)) (by norm_num) (by positivity)

private theorem abs_num11_le {A B z w t Q₁ Q₂ : ℝ}
    (hv : UnitBox A B z w t) (h1 : 0 < Q₁) (h2 : 0 < Q₂) :
    |num11 A B z w t Q₁ Q₂| ≤ 928 * (Q₁ ^ 2 + Q₂ ^ 2) ^ 2 := by
  obtain ⟨a1, a2, a3, b1, b2, b3, z1, w1, t1⟩ := hv
  obtain ⟨q1, q2, q3, q4, q5⟩ := mono_four h1 h2
  unfold num11
  exact bd_le (bd_sum (bd_sum (bd_sum (bd_sum (bd_sum (bd_sum (bd_sum (bd_sum (bd_sum (bd_sum
    (bd_sum (bd_sum (bd_sum (bd_sum (bd_sum (bd_sum (bd_sum (bd_sum (bd_sum (bd_sum (bd_term
    (bd_mul (bd_mul (bd_mul (bd_ofNat 8) t1) (bd_sub t1 (bd_ofNat 2))) (bd_add t1 (bd_ofNat
    2))) q1) (bd_term (bd_mul (bd_ofNat 4) (bd_sub (bd_sub (bd_mul (bd_ofNat 2) (bd_pow 4 t1))
    (bd_mul (bd_ofNat 12) (bd_pow 2 t1))) (bd_ofNat 5))) q3)) (bd_term (bd_mul (bd_neg
    (bd_ofNat 48)) t1) q5)) (bd_term (bd_mul (bd_ofNat 4) (bd_sub (bd_sub (bd_mul (bd_ofNat 2)
    (bd_pow 4 t1)) (bd_mul (bd_ofNat 2) (bd_pow 2 t1))) (bd_ofNat 3))) q4)) (bd_term (bd_mul
    a2 (bd_mul (bd_mul (bd_mul (bd_neg (bd_ofNat 8)) b1) t1) (bd_sub (bd_add (bd_add (bd_add
    (bd_mul (bd_mul a1 b1) (bd_pow 2 t1)) (bd_mul a1 b1)) (bd_mul b1 (bd_pow 2 t1))) b1)
    (bd_ofNat 4)))) q1)) (bd_term (bd_mul b2 (bd_mul (bd_mul (bd_neg (bd_ofNat 8)) t1) (bd_sub
    (bd_add (bd_mul b1 (bd_pow 2 t1)) (bd_pow 2 t1)) (bd_ofNat 4)))) q1)) (bd_term (bd_mul a2
    (bd_mul (bd_neg (bd_ofNat 4)) (bd_add (bd_sub (bd_sub (bd_add (bd_add (bd_add (bd_sub
    (bd_sub (bd_add (bd_mul (bd_mul (bd_mul (bd_ofNat 2) a1) (bd_pow 2 b1)) (bd_pow 4 t1))
    (bd_mul (bd_mul (bd_mul (bd_ofNat 9) a1) (bd_pow 2 b1)) (bd_pow 2 t1))) (bd_mul (bd_mul
    (bd_mul (bd_ofNat 2) a1) b1) (bd_pow 2 t1))) (bd_mul (bd_mul (bd_ofNat 2) a1) b1)) (bd_mul
    (bd_ofNat 2) a1)) (bd_mul (bd_mul (bd_ofNat 2) (bd_pow 2 b1)) (bd_pow 4 t1))) (bd_mul
    (bd_mul (bd_ofNat 9) (bd_pow 2 b1)) (bd_pow 2 t1))) (bd_mul (bd_mul (bd_ofNat 18) b1)
    (bd_pow 2 t1))) (bd_mul (bd_ofNat 6) b1)) (bd_ofNat 2)))) q3)) (bd_term (bd_mul b2 (bd_mul
    (bd_neg (bd_ofNat 4)) (bd_sub (bd_sub (bd_add (bd_sub (bd_add (bd_add (bd_sub (bd_add
    (bd_mul (bd_mul (bd_mul (bd_neg (bd_ofNat 2)) (bd_pow 2 a1)) (bd_pow 2 t1)) w1) (bd_mul
    (bd_mul (bd_ofNat 8) (bd_pow 2 a1)) (bd_pow 2 t1))) (bd_mul (bd_mul (bd_ofNat 2) (bd_pow 2
    a1)) w1)) (bd_mul (bd_mul (bd_ofNat 2) b1) (bd_pow 4 t1))) (bd_mul (bd_mul (bd_ofNat 6)
    b1) (bd_pow 2 t1))) b1) (bd_mul (bd_ofNat 2) (bd_pow 4 t1))) (bd_mul (bd_ofNat 12) (bd_pow
    2 t1))) (bd_ofNat 7)))) q3)) (bd_term (bd_mul a2 (bd_mul (bd_mul (bd_neg (bd_ofNat 2)) t1)
    (bd_add (bd_sub (bd_sub (bd_add (bd_add (bd_add (bd_sub (bd_sub (bd_add (bd_mul (bd_mul
    (bd_mul (bd_ofNat 16) a1) (bd_pow 2 b1)) (bd_pow 2 t1)) (bd_mul (bd_mul (bd_ofNat 5) a1)
    (bd_pow 2 b1))) (bd_mul (bd_mul (bd_mul (bd_ofNat 4) a1) b1) (bd_pow 2 t1))) (bd_mul
    (bd_mul (bd_ofNat 18) a1) b1)) (bd_mul (bd_ofNat 14) a1)) (bd_mul (bd_mul (bd_ofNat 16)
    (bd_pow 2 b1)) (bd_pow 2 t1))) (bd_mul (bd_ofNat 5) (bd_pow 2 b1))) (bd_mul (bd_mul
    (bd_ofNat 12) b1) (bd_pow 2 t1))) (bd_mul (bd_ofNat 42) b1)) (bd_ofNat 14)))) q5))
    (bd_term (bd_mul b2 (bd_mul (bd_mul (bd_neg (bd_ofNat 4)) t1) (bd_sub (bd_add (bd_mul
    (bd_mul (bd_ofNat 6) b1) (bd_pow 2 t1)) (bd_mul (bd_ofNat 2) b1)) (bd_ofNat 19)))) q5))
    (bd_term (bd_mul a2 (bd_mul (bd_neg (bd_ofNat 2)) (bd_add (bd_add (bd_sub (bd_sub (bd_sub
    (bd_sub (bd_add (bd_add (bd_add (bd_add (bd_sub (bd_sub (bd_add (bd_mul (bd_mul (bd_mul
    (bd_ofNat 4) a1) (bd_pow 2 b1)) (bd_pow 4 t1)) (bd_mul (bd_mul (bd_mul (bd_ofNat 4) a1)
    (bd_pow 2 b1)) (bd_pow 2 t1))) (bd_mul (bd_mul (bd_mul (bd_ofNat 16) a1) b1) (bd_pow 2
    t1))) (bd_mul (bd_mul (bd_ofNat 5) a1) b1)) (bd_mul (bd_mul (bd_ofNat 12) a1) (bd_pow 2
    t1))) (bd_mul (bd_ofNat 4) a1)) (bd_mul (bd_mul (bd_ofNat 4) (bd_pow 2 b1)) (bd_pow 4
    t1))) (bd_mul (bd_mul (bd_ofNat 4) (bd_pow 2 b1)) (bd_pow 2 t1))) (bd_mul (bd_pow 2 b1)
    w1)) (bd_pow 2 b1)) (bd_mul (bd_mul (bd_ofNat 20) b1) (bd_pow 2 t1))) (bd_mul (bd_ofNat 9)
    b1)) (bd_mul (bd_ofNat 12) (bd_pow 2 t1))) (bd_ofNat 4)))) q4)) (bd_term (bd_mul b2
    (bd_mul (bd_neg (bd_ofNat 2)) (bd_sub (bd_sub (bd_add (bd_sub (bd_add (bd_mul (bd_mul
    (bd_ofNat 4) b1) (bd_pow 4 t1)) (bd_mul (bd_mul (bd_ofNat 4) b1) (bd_pow 2 t1))) b1)
    (bd_mul (bd_ofNat 4) (bd_pow 4 t1))) (bd_mul (bd_ofNat 16) (bd_pow 2 t1))) (bd_ofNat
    10)))) q4)) (bd_term (bd_mul a2 (bd_mul (bd_mul (bd_mul (bd_mul (bd_ofNat 2) t1) (bd_add
    a1 bd_one)) b3) (bd_add (bd_add (bd_neg b1) (bd_mul (bd_ofNat 4) (bd_pow 2 t1))) (bd_ofNat
    3)))) q2)) (bd_term (bd_mul b2 (bd_mul (bd_mul (bd_ofNat 2) t1) (bd_add (bd_add (bd_neg
    b1) (bd_mul (bd_ofNat 4) (bd_pow 2 t1))) (bd_ofNat 3)))) q2)) (bd_term (bd_mul z1 (bd_mul
    (bd_mul (bd_mul (bd_mul (bd_ofNat 4) a1) b1) t1) (bd_sub (bd_add (bd_sub (bd_mul (bd_mul
    (bd_ofNat 2) (bd_pow 2 t1)) w1) (bd_mul (bd_ofNat 16) (bd_pow 2 t1))) (bd_mul (bd_ofNat 9)
    w1)) (bd_ofNat 4)))) q3)) (bd_term (bd_mul z1 (bd_mul (bd_mul (bd_mul (bd_neg (bd_ofNat
    2)) a1) b1) (bd_sub (bd_add (bd_sub (bd_mul (bd_ofNat 8) (bd_pow 4 t1)) (bd_mul (bd_mul
    (bd_ofNat 16) (bd_pow 2 t1)) w1)) (bd_mul (bd_ofNat 24) (bd_pow 2 t1))) (bd_mul (bd_ofNat
    5) w1)))) q5)) (bd_term (bd_mul z1 (bd_mul (bd_mul (bd_mul (bd_mul (bd_mul (bd_ofNat 8)
    a1) b1) t1) (bd_add (bd_pow 2 t1) bd_one)) (bd_sub w1 bd_one))) q4)) (bd_term (bd_mul
    (bd_mul a2 b2) (bd_mul (bd_mul (bd_neg (bd_ofNat 32)) t1) w1)) q1)) (bd_term (bd_mul
    (bd_mul a2 b2) (bd_mul (bd_mul (bd_neg (bd_ofNat 16)) w1) (bd_add (bd_mul (bd_ofNat 4)
    (bd_pow 2 t1)) bd_one))) q3)) (bd_term (bd_mul (bd_mul a2 b2) (bd_mul (bd_mul (bd_mul
    (bd_neg (bd_ofNat 16)) t1) w1) (bd_add (bd_pow 2 t1) (bd_ofNat 3)))) q5)) (bd_term (bd_mul
    (bd_mul a2 b2) (bd_mul (bd_mul (bd_neg (bd_ofNat 8)) w1) (bd_add (bd_pow 2 t1) bd_one)))
    q4)) (by norm_num) (by positivity)

private theorem abs_num12_le {A B z w t Q₁ Q₂ : ℝ}
    (hv : UnitBox A B z w t) (h1 : 0 < Q₁) (h2 : 0 < Q₂) :
    |num12 A B z w t Q₁ Q₂| ≤ 128 * (Q₁ ^ 2 + Q₂ ^ 2) ^ 2 := by
  obtain ⟨a1, a2, a3, b1, b2, b3, z1, w1, t1⟩ := hv
  obtain ⟨q1, q2, q3, q4, q5⟩ := mono_four h1 h2
  unfold num12
  exact bd_le (bd_sum (bd_sum (bd_sum (bd_sum (bd_sum (bd_sum (bd_sum (bd_sum (bd_sum (bd_sum
    (bd_sum (bd_sum (bd_sum (bd_sum (bd_term (bd_mul (bd_neg (bd_ofNat 2)) (bd_add (bd_mul
    (bd_ofNat 2) (bd_pow 4 t1)) bd_one)) q3) (bd_term (bd_mul (bd_ofNat 2) (bd_add (bd_mul
    (bd_ofNat 2) (bd_pow 4 t1)) bd_one)) q4)) (bd_term (bd_mul a2 (bd_mul (bd_mul (bd_neg
    (bd_pow 2 b1)) t1) (bd_add a1 bd_one))) q1)) (bd_term (bd_mul a2 (bd_mul b1 (bd_add
    (bd_add (bd_sub (bd_add (bd_add (bd_sub (bd_mul (bd_mul (bd_mul (bd_ofNat 4) a1) b1)
    (bd_pow 4 t1)) (bd_mul (bd_mul (bd_mul (bd_ofNat 6) a1) b1) (bd_pow 2 t1))) a1) (bd_mul
    (bd_mul (bd_ofNat 4) b1) (bd_pow 4 t1))) (bd_mul (bd_mul (bd_ofNat 6) b1) (bd_pow 2 t1)))
    (bd_mul (bd_ofNat 4) (bd_pow 2 t1))) (bd_ofNat 5)))) q3)) (bd_term (bd_mul b2 (bd_add
    (bd_add (bd_sub (bd_sub (bd_add (bd_mul (bd_pow 2 a1) w1) (bd_mul (bd_mul (bd_ofNat 4) b1)
    (bd_pow 4 t1))) (bd_mul (bd_mul (bd_ofNat 4) b1) (bd_pow 2 t1))) (bd_mul (bd_ofNat 3) b1))
    (bd_mul (bd_ofNat 4) (bd_pow 4 t1))) (bd_ofNat 2))) q3)) (bd_term (bd_mul a2 (bd_mul
    (bd_mul (bd_neg t1) (bd_add a1 bd_one)) (bd_add (bd_sub (bd_mul (bd_mul (bd_ofNat 4) b1)
    (bd_pow 2 t1)) (bd_mul (bd_ofNat 6) b1)) (bd_ofNat 3)))) q5)) (bd_term (bd_mul b2 (bd_mul
    t1 (bd_add (bd_sub (bd_mul (bd_mul (bd_ofNat 4) b1) (bd_pow 2 t1)) (bd_mul (bd_ofNat 3)
    b1)) (bd_ofNat 3)))) q5)) (bd_term (bd_mul a2 (bd_add (bd_sub (bd_sub (bd_sub (bd_sub
    (bd_sub (bd_add (bd_sub (bd_add (bd_sub (bd_add (bd_mul (bd_mul (bd_mul (bd_neg (bd_ofNat
    4)) a1) (bd_pow 2 b1)) (bd_pow 4 t1)) (bd_mul (bd_mul (bd_mul (bd_ofNat 6) a1) (bd_pow 2
    b1)) (bd_pow 2 t1))) (bd_mul (bd_mul (bd_ofNat 2) a1) (bd_pow 2 t1))) (bd_mul (bd_ofNat 3)
    a1)) (bd_mul (bd_mul (bd_ofNat 4) (bd_pow 2 b1)) (bd_pow 4 t1))) (bd_mul (bd_mul (bd_ofNat
    6) (bd_pow 2 b1)) (bd_pow 2 t1))) (bd_mul (bd_pow 2 b1) w1)) (bd_pow 2 b1)) (bd_mul
    (bd_mul (bd_ofNat 4) b1) (bd_pow 2 t1))) (bd_mul (bd_ofNat 4) b1)) (bd_mul (bd_ofNat 2)
    (bd_pow 2 t1))) (bd_ofNat 3))) q4)) (bd_term (bd_mul b2 (bd_sub (bd_add (bd_sub (bd_sub
    (bd_add (bd_mul (bd_mul (bd_neg (bd_ofNat 4)) b1) (bd_pow 4 t1)) (bd_mul (bd_mul (bd_ofNat
    6) b1) (bd_pow 2 t1))) b1) (bd_mul (bd_ofNat 4) (bd_pow 4 t1))) (bd_mul (bd_ofNat 2)
    (bd_pow 2 t1))) (bd_ofNat 5))) q4)) (bd_term (bd_mul a2 (bd_mul (bd_mul (bd_mul t1 (bd_add
    a1 bd_one)) b3) (bd_sub (bd_add b1 (bd_mul (bd_ofNat 4) (bd_pow 2 t1))) (bd_ofNat 5))))
    q2)) (bd_term (bd_mul b2 (bd_mul t1 (bd_sub (bd_add b1 (bd_mul (bd_ofNat 4) (bd_pow 2
    t1))) (bd_ofNat 5)))) q2)) (bd_term (bd_mul z1 (bd_mul (bd_mul (bd_mul (bd_mul (bd_neg
    (bd_ofNat 2)) a1) b1) t1) (bd_add (bd_sub (bd_add (bd_mul (bd_mul (bd_ofNat 2) (bd_pow 2
    t1)) w1) (bd_mul (bd_ofNat 2) (bd_pow 2 t1))) (bd_mul (bd_ofNat 3) w1)) (bd_ofNat 2))))
    q3)) (bd_term (bd_mul z1 (bd_mul (bd_mul (bd_mul (bd_mul (bd_ofNat 2) a1) b1) t1) (bd_add
    (bd_sub (bd_add (bd_mul (bd_mul (bd_ofNat 2) (bd_pow 2 t1)) w1) (bd_mul (bd_ofNat 2)
    (bd_pow 2 t1))) (bd_mul (bd_ofNat 3) w1)) (bd_ofNat 2)))) q4)) (bd_term (bd_mul (bd_mul a2
    b2) (bd_mul (bd_mul (bd_neg (bd_ofNat 4)) w1) (bd_add (bd_pow 2 t1) bd_one))) q3))
    (bd_term (bd_mul (bd_mul a2 b2) (bd_mul (bd_mul (bd_ofNat 4) w1) (bd_add (bd_pow 2 t1)
    bd_one))) q4)) (by norm_num) (by positivity)

/-- The twelve numbers that bound the numerators. -/
def numerConst : Fin 12 → ℝ := ![76, 400, 186, 298, 239, 1066, 346, 293, 148, 172, 928, 128]

theorem numerConst_nonneg (i : Fin 12) : 0 ≤ numerConst i := by
  fin_cases i <;> norm_num [numerConst]

/-- **The explicit bound of the numerators**, uniform in the mass. -/
theorem abs_numer_le (i : Fin 12) {A B z w t Q₁ Q₂ : ℝ}
    (hA : A ∈ Icc (0 : ℝ) 1) (hB : B ∈ Icc (0 : ℝ) 1) (hz : z ∈ Icc (0 : ℝ) 1)
    (hw : w ∈ Icc (-1 : ℝ) 1) (ht : t ∈ Icc (-1 : ℝ) 1) (h1 : 0 < Q₁) (h2 : 0 < Q₂) :
    |numer A B z w t Q₁ Q₂ i| ≤ numerConst i * (Q₁ ^ 2 + Q₂ ^ 2) ^ halfDeg i := by
  obtain ⟨A0, A1⟩ := hA
  obtain ⟨B0, B1⟩ := hB
  obtain ⟨z0, z1⟩ := hz
  have hv : UnitBox A B z w t := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, abs_le.2 hw, abs_le.2 ht⟩ <;>
      exact abs_le.2 ⟨by linarith, by linarith⟩
  fin_cases i
  · exact abs_num1_le hv h1 h2
  · exact abs_num2_le hv h1 h2
  · exact abs_num3_le hv h1 h2
  · exact abs_num4_le hv h1 h2
  · exact abs_num5_le hv h1 h2
  · exact abs_num6_le hv h1 h2
  · exact abs_num7_le hv h1 h2
  · exact abs_num8_le hv h1 h2
  · exact abs_num9_le hv h1 h2
  · exact abs_num10_le hv h1 h2
  · exact abs_num11_le hv h1 h2
  · exact abs_num12_le hv h1 h2

/-- **The explicit bound of the weighted kernels** at the electron mass `1`. -/
theorem abs_kernel_le (i : Fin 12) {Q₁ Q₂ t : ℝ} (h1 : 0 < Q₁) (h2 : 0 < Q₂) (h3 : -1 < t)
    (h4 : t < 1) :
    |weight Q₁ Q₂ t * kernel Q₁ Q₂ t 1 i| ≤
      2 * numerConst i * ((√(1 - t ^ 2))⁻¹ * momentumWeight Q₁ Q₂ i) := by
  have hm : (0 : ℝ) < 1 := one_pos
  have ht := sq_lt_one_of_mem h3 h4
  have hz := angleZ_pos h1 h2 hm
  have hN := abs_numer_le i (A := shrink Q₁ 1) (B := shrink Q₂ 1) (z := angleZ Q₁ Q₂ 1)
    (w := angleRem Q₁ Q₂ t 1) (t := t)
    ⟨(shrink_pos _ _).le, (shrink_lt_one h1 hm).le⟩ ⟨(shrink_pos _ _).le, (shrink_lt_one h2 hm).le⟩
    ⟨hz.le, (angleZ_lt_one h1 h2 hm).le⟩ (abs_le.1 (abs_angleRem_le h1 h2 hm ht)) ⟨h3.le, h4.le⟩
    h1 h2
  have e : weight Q₁ Q₂ t * kernel Q₁ Q₂ t 1 i =
      √(1 - t ^ 2) * (Q₁ ^ 3 * Q₂ ^ 3 * kernel Q₁ Q₂ t 1 i) := by unfold weight; ring
  rw [e, kernel_eq_numer h1 h2 hm ht, one_pow, one_mul, abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  exact weighted_numer_le h1 h2 ht (numerConst_nonneg i) i hN

end QED.TotalProof.Lbl

end
