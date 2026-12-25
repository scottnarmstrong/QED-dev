/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TotalProof.LblRemParts

/-!
# Tools for the numerators of the light-by-light kernels

* `abs_lin_unit`, `abs_quad_unit`, `abs_lin_w`, `abs_t_mul`: a convex combination of numbers of
  absolute value at most `C` has absolute value at most `C`; this bounds a polynomial on the unit
  box by its Bernstein coefficients;
* `RestData` and its lemmas: the monomials in `Q₁, Q₂` with a factor `1 - A`, `1 - B`, `z` or
  `(1 - A) (1 - B)` are bounded by the terms on the right side of `PartCoef`;
* the tactics `nm` (numbers) and `cub` (cubic polynomials on `[-1, 1]`).
-/

public section

open Set

namespace QED.TotalProof.Lbl

/-- `|c| ≤ C` for numerals. -/
macro "nm" : tactic => `(tactic| (rw [abs_le]; constructor <;> norm_num))

/-- `|a t³ + b t| ≤ C` for `-1 ≤ t ≤ 1`. -/
macro "cub" t:term:max h:term:max : tactic => `(tactic| (
  have h1 := sub_nonneg.2 (Set.mem_Icc.1 $h).1
  have h2 := sub_nonneg.2 (Set.mem_Icc.1 $h).2
  rw [abs_le]
  constructor <;>
  nlinarith [mul_nonneg h1 h2, mul_nonneg h1 (sq_nonneg ($t - 0.6)),
    mul_nonneg h2 (sq_nonneg ($t + 0.6)), mul_nonneg h1 (sq_nonneg ($t - 0.75)),
    mul_nonneg h2 (sq_nonneg ($t + 0.75)), mul_nonneg h1 (sq_nonneg ($t - 0.9)),
    mul_nonneg h2 (sq_nonneg ($t + 0.9)), mul_nonneg h1 (sq_nonneg ($t - 1)),
    mul_nonneg h2 (sq_nonneg ($t + 1))]))

/-! ### Convex combinations -/

theorem sq_mem_unit {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) : t ^ 2 ∈ Icc (0 : ℝ) 1 :=
  ⟨sq_nonneg t, by nlinarith [ht.1, ht.2]⟩

theorem abs_lin_unit {x a b C : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (ha : |a| ≤ C) (hb : |b| ≤ C) :
    |a * (1 - x) + b * x| ≤ C := by
  have h1 := sub_nonneg.2 hx.2
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg h1, abs_of_nonneg hx.1]
  nlinarith [mul_le_mul_of_nonneg_right ha h1, mul_le_mul_of_nonneg_right hb hx.1]

theorem abs_quad_unit {x a b c C : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (ha : |a| ≤ C) (hb : |b| ≤ C)
    (hc : |c| ≤ C) : |a * (1 - x) ^ 2 + b * (2 * x * (1 - x)) + c * x ^ 2| ≤ C := by
  have h := abs_lin_unit hx (abs_lin_unit hx ha hb) (abs_lin_unit hx hb hc)
  convert! h using 2
  ring

theorem abs_lin_w {w a b C : ℝ} (hw : w ∈ Icc (-1 : ℝ) 1) (ha : |a| ≤ C) (hb : |b| ≤ C) :
    |a * ((1 - w) / 2) + b * ((1 + w) / 2)| ≤ C := by
  have h := abs_lin_unit (x := (1 + w) / 2) ⟨by linarith [hw.1], by linarith [hw.2]⟩ ha hb
  convert! h using 3
  ring

theorem abs_t_mul {t q C : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) (hq : |q| ≤ C) : |t * q| ≤ C := by
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg q) (abs_le.2 ht)).trans hq

/-! ### Sums of terms -/

theorem term_le {f q m C Y : ℝ} (hq : |q| ≤ C) (hY : |f * m| ≤ Y) : |f * q * m| ≤ C * Y := by
  rw [show f * q * m = q * (f * m) by ring, abs_mul]
  exact mul_le_mul hq hY (abs_nonneg _) ((abs_nonneg _).trans hq)

theorem abs_add_le_of_le {a b x y : ℝ} (ha : |a| ≤ x) (hb : |b| ≤ y) : |a + b| ≤ x + y :=
  (abs_add_le a b).trans (add_le_add ha hb)

/-! ### The monomials -/

/-- The hypotheses of `PartCoef` on `A`, `B`, `z` and the momenta. -/
structure RestData (A B z Q₁ Q₂ : ℝ) : Prop where
  hA : A ∈ Icc (0 : ℝ) 1
  hB : B ∈ Icc (0 : ℝ) 1
  hz : 0 ≤ z
  hzz : z ^ 2 = (1 - A) * (1 - B)
  h1 : 0 < Q₁
  h2 : 0 < Q₂

namespace RestData

variable {A B z Q₁ Q₂ : ℝ}

private theorem two {x Y : ℝ} (h : 0 ≤ x ∧ x ≤ Y) : |x| ≤ max Q₁ Q₂ ^ 0 * Y := by
  rw [abs_of_nonneg h.1, pow_zero, one_mul]
  exact h.2

private theorem four {x Y m y : ℝ} (h : 0 ≤ x ∧ x ≤ Y) (hm : 0 ≤ m ∧ m ≤ max Q₁ Q₂ ^ 2)
    (e : y = x * m) : |y| ≤ max Q₁ Q₂ ^ 2 * Y := by
  rw [e, abs_of_nonneg (mul_nonneg h.1 hm.1), mul_comm]
  exact mul_le_mul hm.2 h.2 h.1 (sq_nonneg _)

variable (R : RestData A B z Q₁ Q₂)

include R

private theorem al : 0 ≤ 1 - A := sub_nonneg.2 R.hA.2

private theorem be : 0 ≤ 1 - B := sub_nonneg.2 R.hB.2

private theorem q11 : 0 ≤ Q₁ ^ 2 ∧ Q₁ ^ 2 ≤ max Q₁ Q₂ ^ 2 :=
  ⟨sq_nonneg _, pow_le_pow_left₀ R.h1.le (le_max_left _ _) 2⟩

private theorem q22 : 0 ≤ Q₂ ^ 2 ∧ Q₂ ^ 2 ≤ max Q₁ Q₂ ^ 2 :=
  ⟨sq_nonneg _, pow_le_pow_left₀ R.h2.le (le_max_right _ _) 2⟩

private theorem q12 : 0 ≤ Q₁ * Q₂ ∧ Q₁ * Q₂ ≤ max Q₁ Q₂ ^ 2 := by
  refine ⟨(mul_pos R.h1 R.h2).le, ?_⟩
  rw [sq]
  exact mul_le_mul (le_max_left _ _) (le_max_right _ _) R.h2.le (R.h1.le.trans (le_max_left _ _))

private theorem a1 : 0 ≤ (1 - A) * (Q₁ * Q₂) ∧ (1 - A) * (Q₁ * Q₂) ≤ (1 - A) * (Q₁ * Q₂) :=
  ⟨mul_nonneg R.al R.q12.1, le_rfl⟩

private theorem a2 : 0 ≤ (1 - A) * Q₁ ^ 2 ∧ (1 - A) * Q₁ ^ 2 ≤ (1 - A) * Q₁ ^ 2 :=
  ⟨mul_nonneg R.al R.q11.1, le_rfl⟩

private theorem b1 : 0 ≤ (1 - B) * (Q₁ * Q₂) ∧ (1 - B) * (Q₁ * Q₂) ≤ (1 - B) * (Q₁ * Q₂) :=
  ⟨mul_nonneg R.be R.q12.1, le_rfl⟩

private theorem b2 : 0 ≤ (1 - B) * Q₂ ^ 2 ∧ (1 - B) * Q₂ ^ 2 ≤ (1 - B) * Q₂ ^ 2 :=
  ⟨mul_nonneg R.be R.q22.1, le_rfl⟩

private theorem z1 : 0 ≤ z * (Q₁ * Q₂) ∧
    z * (Q₁ * Q₂) ≤ ((1 - A) * Q₁ ^ 2 + (1 - B) * Q₂ ^ 2) / 2 := by
  refine ⟨mul_nonneg R.hz R.q12.1, abs_le_of_sq_le_sq' ?_ ?_ |>.2⟩
  · have e : (z * (Q₁ * Q₂)) ^ 2 = ((1 - A) * Q₁ ^ 2) * ((1 - B) * Q₂ ^ 2) := by
      rw [mul_pow, R.hzz]; ring
    rw [e]
    nlinarith [sq_nonneg ((1 - A) * Q₁ ^ 2 - (1 - B) * Q₂ ^ 2)]
  · linarith [R.a2.1, R.b2.1]

private theorem c1 : 0 ≤ (1 - A) * (1 - B) * (Q₁ * Q₂) ∧
    (1 - A) * (1 - B) * (Q₁ * Q₂) ≤ ((1 - A) * Q₁ ^ 2 + (1 - B) * Q₂ ^ 2) / 2 := by
  refine ⟨mul_nonneg (mul_nonneg R.al R.be) R.q12.1, le_trans ?_ R.z1.2⟩
  refine mul_le_mul_of_nonneg_right ?_ R.q12.1
  have h : z ^ 2 ≤ 1 := by
    rw [R.hzz]
    nlinarith [R.hA.1, R.hB.1, R.al, R.be, mul_nonneg R.hA.1 R.be]
  rw [← R.hzz]
  nlinarith [R.hz, (sq_le_one_iff₀ R.hz).1 h]

private theorem ca : 0 ≤ (1 - A) * (1 - B) * Q₁ ^ 2 ∧
    (1 - A) * (1 - B) * Q₁ ^ 2 ≤ (1 - A) * Q₁ ^ 2 :=
  ⟨mul_nonneg (mul_nonneg R.al R.be) R.q11.1, mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right R.al (by linarith [R.hB.1])) R.q11.1⟩

private theorem cb : 0 ≤ (1 - A) * (1 - B) * Q₂ ^ 2 ∧
    (1 - A) * (1 - B) * Q₂ ^ 2 ≤ (1 - B) * Q₂ ^ 2 :=
  ⟨mul_nonneg (mul_nonneg R.al R.be) R.q22.1, mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_left R.be (by linarith [R.hA.1])) R.q22.1⟩

theorem alpha_one_11 : |(1 - A) * (Q₁ * Q₂)| ≤
    max Q₁ Q₂ ^ 0 * ((1 - A) * (Q₁ * Q₂)) :=
  two R.a1

theorem alpha_one_13 : |(1 - A) * (Q₁ * Q₂ ^ 3)| ≤
    max Q₁ Q₂ ^ 2 * ((1 - A) * (Q₁ * Q₂)) :=
  four R.a1 R.q22 (by ring)

theorem alpha_two_20 : |(1 - A) * Q₁ ^ 2| ≤
    max Q₁ Q₂ ^ 0 * ((1 - A) * Q₁ ^ 2) :=
  two R.a2

theorem alpha_two_22 : |(1 - A) * (Q₁ ^ 2 * Q₂ ^ 2)| ≤
    max Q₁ Q₂ ^ 2 * ((1 - A) * Q₁ ^ 2) :=
  four R.a2 R.q22 (by ring)

theorem alpha_two_31 : |(1 - A) * (Q₁ ^ 3 * Q₂)| ≤
    max Q₁ Q₂ ^ 2 * ((1 - A) * Q₁ ^ 2) :=
  four R.a2 R.q12 (by ring)

theorem alpha_two_40 : |(1 - A) * Q₁ ^ 4| ≤
    max Q₁ Q₂ ^ 2 * ((1 - A) * Q₁ ^ 2) :=
  four R.a2 R.q11 (by ring)

theorem beta_one_11 : |(1 - B) * (Q₁ * Q₂)| ≤
    max Q₁ Q₂ ^ 0 * ((1 - B) * (Q₁ * Q₂)) :=
  two R.b1

theorem beta_one_31 : |(1 - B) * (Q₁ ^ 3 * Q₂)| ≤
    max Q₁ Q₂ ^ 2 * ((1 - B) * (Q₁ * Q₂)) :=
  four R.b1 R.q11 (by ring)

theorem beta_two_02 : |(1 - B) * Q₂ ^ 2| ≤
    max Q₁ Q₂ ^ 0 * ((1 - B) * Q₂ ^ 2) :=
  two R.b2

theorem beta_two_04 : |(1 - B) * Q₂ ^ 4| ≤
    max Q₁ Q₂ ^ 2 * ((1 - B) * Q₂ ^ 2) :=
  four R.b2 R.q22 (by ring)

theorem beta_two_13 : |(1 - B) * (Q₁ * Q₂ ^ 3)| ≤
    max Q₁ Q₂ ^ 2 * ((1 - B) * Q₂ ^ 2) :=
  four R.b2 R.q12 (by ring)

theorem beta_two_22 : |(1 - B) * (Q₁ ^ 2 * Q₂ ^ 2)| ≤
    max Q₁ Q₂ ^ 2 * ((1 - B) * Q₂ ^ 2) :=
  four R.b2 R.q11 (by ring)

theorem z_term_11 : |z * (Q₁ * Q₂)| ≤
    max Q₁ Q₂ ^ 0 * (((1 - A) * Q₁ ^ 2 + (1 - B) * Q₂ ^ 2) / 2) :=
  two R.z1

theorem z_term_13 : |z * (Q₁ * Q₂ ^ 3)| ≤
    max Q₁ Q₂ ^ 2 * (((1 - A) * Q₁ ^ 2 + (1 - B) * Q₂ ^ 2) / 2) :=
  four R.z1 R.q22 (by ring)

theorem z_term_22 : |z * (Q₁ ^ 2 * Q₂ ^ 2)| ≤
    max Q₁ Q₂ ^ 2 * (((1 - A) * Q₁ ^ 2 + (1 - B) * Q₂ ^ 2) / 2) :=
  four R.z1 R.q12 (by ring)

theorem z_term_31 : |z * (Q₁ ^ 3 * Q₂)| ≤
    max Q₁ Q₂ ^ 2 * (((1 - A) * Q₁ ^ 2 + (1 - B) * Q₂ ^ 2) / 2) :=
  four R.z1 R.q11 (by ring)

theorem ab_term_11 : |(1 - A) * (1 - B) * (Q₁ * Q₂)| ≤
    max Q₁ Q₂ ^ 0 * (((1 - A) * Q₁ ^ 2 + (1 - B) * Q₂ ^ 2) / 2) :=
  two R.c1

theorem ab_term_13 : |(1 - A) * (1 - B) * (Q₁ * Q₂ ^ 3)| ≤
    max Q₁ Q₂ ^ 2 * (((1 - A) * Q₁ ^ 2 + (1 - B) * Q₂ ^ 2) / 2) :=
  four R.c1 R.q22 (by ring)

theorem ab_term_22 : |(1 - A) * (1 - B) * (Q₁ ^ 2 * Q₂ ^ 2)| ≤
    max Q₁ Q₂ ^ 2 * (((1 - A) * Q₁ ^ 2 + (1 - B) * Q₂ ^ 2) / 2) :=
  four R.c1 R.q12 (by ring)

theorem ab_term_31 : |(1 - A) * (1 - B) * (Q₁ ^ 3 * Q₂)| ≤
    max Q₁ Q₂ ^ 2 * (((1 - A) * Q₁ ^ 2 + (1 - B) * Q₂ ^ 2) / 2) :=
  four R.c1 R.q11 (by ring)

theorem ab_alpha_20 : |(1 - A) * (1 - B) * Q₁ ^ 2| ≤
    max Q₁ Q₂ ^ 0 * ((1 - A) * Q₁ ^ 2) :=
  two R.ca

theorem ab_alpha_40 : |(1 - A) * (1 - B) * Q₁ ^ 4| ≤
    max Q₁ Q₂ ^ 2 * ((1 - A) * Q₁ ^ 2) :=
  four R.ca R.q11 (by ring)

theorem ab_beta_02 : |(1 - A) * (1 - B) * Q₂ ^ 2| ≤
    max Q₁ Q₂ ^ 0 * ((1 - B) * Q₂ ^ 2) :=
  two R.cb

theorem ab_beta_04 : |(1 - A) * (1 - B) * Q₂ ^ 4| ≤
    max Q₁ Q₂ ^ 2 * ((1 - B) * Q₂ ^ 2) :=
  four R.cb R.q22 (by ring)

end RestData

end QED.TotalProof.Lbl

end
