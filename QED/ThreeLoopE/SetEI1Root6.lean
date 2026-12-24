/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1Chart

/-!
# The quadratic kernel of the terms with `r_6`

The gap between the letter `1` and the last letter of `a_6` contains one polynomial that is
quadratic in `u`, `lk6Q`. Its roots are `lk6N` and `-lk6P`, rational in `h, D, k` and
`m = √(k (D + k))`. In the charts `m = g (g + 1)`. The parameter `m` enters only through
`m ^ 2 = k * (D + k)`.

* `lk6P_pos`, `lk6N_pos`: the signs of the roots;
* `lk6_pair`: the sum of the two kernels is rational in `h, D, k`;
* `lk6_gap`: the relation for the gap between the letter `1` and the last letter `lk6L` of `a_6`.
-/

@[expose] public section

open Real QED.Polylog

namespace QED.ThreeLoopE

/-- The constant term of the quadratic polynomial, with the opposite sign. -/
noncomputable def lk6C (h D k : ℝ) : ℝ :=
  (h + D) * k ^ 3 + (h + D) ^ 2 * k ^ 2 + (h + D) ^ 2 * (D + k) * k +
    (h + D) ^ 2 * (D + k) ^ 2 + h * k ^ 3

/-- The quadratic polynomial. -/
noncomputable def lk6Q (h D k y : ℝ) : ℝ :=
  k * (D + k) * lkQ h D k * y ^ 2 + 2 * k * (D + k) * h * (h + D) * y - lk6C h D k

/-- Minus the negative root. -/
noncomputable def lk6P (h D k m : ℝ) : ℝ :=
  ((h + (D + k)) * ((h + D) * (D + k) + h * k) + h * (h + D) * m) / (m * lkQ h D k)

/-- The positive root. -/
noncomputable def lk6N (h D k m : ℝ) : ℝ :=
  ((h + (D + k)) * ((h + D) * (D + k) + h * k) - h * (h + D) * m) / (m * lkQ h D k)

variable {h D k m y : ℝ}

theorem lk6P_pos (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hk : 0 < k) (hm : 0 < m) :
    0 < lk6P h D k m := by
  have := lkQ_pos hh hH hG
  unfold lk6P; positivity

theorem lk6N_pos (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hk : 0 < k) (hm : 0 < m)
    (hm2 : m ^ 2 = k * (D + k)) : 0 < lk6N h D k m := by
  have hQ := lkQ_pos hh hH hG
  refine div_pos (sub_pos.2 ?_) (by positivity)
  rcases le_or_gt m (D + k) with h1 | h1
  · calc h * (h + D) * m ≤ h * (h + D) * (D + k) := by gcongr
      _ < (h + (D + k)) * ((h + D) * (D + k) + h * k) := by
        have : 0 < h * (h * k) + (D + k) * ((h + D) * (D + k) + h * k) := by positivity
        linarith
  · have h2 : D + k < k := by
      by_contra h2
      have : k * (D + k) ≤ (D + k) * (D + k) := by gcongr; exact not_lt.1 h2
      nlinarith
    have h3 : m < k := by
      by_contra h3
      have : k * k ≤ m * m := by gcongr <;> exact not_lt.1 h3
      nlinarith
    calc h * (h + D) * m ≤ h * h * k := by gcongr; linarith
      _ < (h + (D + k)) * ((h + D) * (D + k) + h * k) := by
        have : 0 < h * ((h + D) * (D + k)) + (D + k) * ((h + D) * (D + k) + h * k) := by positivity
        linarith

theorem lk6Q_eq (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hm : 0 < m)
    (hm2 : m ^ 2 = k * (D + k)) :
    lk6Q h D k y = k * (D + k) * lkQ h D k * ((y + lk6P h D k m) * (y + -lk6N h D k m)) := by
  have hQ := lkQ_pos hh hH hG
  have hc : lkQ h D k * lk6C h D k =
      ((h + (D + k)) * ((h + D) * (D + k) + h * k)) ^ 2 - k * (D + k) * (h * (h + D)) ^ 2 := by
    simp only [lkQ, lk6C]; ring
  obtain ⟨b, hb⟩ : ∃ b, b = (h + (D + k)) * ((h + D) * (D + k) + h * k) := ⟨_, rfl⟩
  rw [← hb] at hc
  rw [lk6Q, lk6P, lk6N, ← hb]
  obtain ⟨q, hq⟩ : ∃ q, q = lkQ h D k := ⟨_, rfl⟩
  rw [← hq] at hc hQ ⊢
  refine mul_left_cancel₀ hQ.ne' ?_
  rw [mul_sub, hc, ← hm2]
  field_simp
  linear_combination -(2 * q * y * h * (h + D)) * hm2

/-- **The two kernels of the quadratic polynomial.** -/
theorem lk6_pair (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hk : 0 < k) (hm : 0 < m)
    (hm2 : m ^ 2 = k * (D + k)) (hy : 0 < y) (hyN : y ≠ lk6N h D k m) :
    lk6Q h D k y ≠ 0 ∧ (y + lk6P h D k m)⁻¹ =
      (2 * k * (D + k) * lkQ h D k * y + 2 * k * (D + k) * h * (h + D)) / lk6Q h D k y -
        (y + -lk6N h D k m)⁻¹ := by
  have hQ := lkQ_pos hh hH hG
  have h1 : y + lk6P h D k m ≠ 0 := (add_pos hy (lk6P_pos hh hH hG hk hm)).ne'
  have h2 : y + -lk6N h D k m ≠ 0 := fun e => hyN (by linarith)
  have hs : lkQ h D k * (lk6P h D k m + -lk6N h D k m) = 2 * h * (h + D) := by
    rw [lk6P, lk6N]; field_simp; ring
  rw [lk6Q_eq hh hH hG hm hm2]
  refine ⟨by positivity, ?_⟩
  generalize lk6P h D k m = p at *
  generalize -lk6N h D k m = n at *
  have e : 2 * k * (D + k) * lkQ h D k * y + 2 * k * (D + k) * h * (h + D) =
      k * (D + k) * lkQ h D k * ((y + p) + (y + n)) := by linear_combination -(k * (D + k)) * hs
  rw [e]
  field_simp
  ring

/-- The last letter of `a_6`. -/
noncomputable def lk6L (h D k : ℝ) : RatLetter :=
  ⟨0, 0, [(h + (D + k)) ^ 2 * ((h + D) * (D + k) + h * k),
      (h + (D + k)) ^ 2 * ((h + D) * (D + k) + h * k)],
    [h * (h + D) * (k ^ 2 + (h + D) * k + (h + D) * (D + k)),
      (h + D) * (D + k) ^ 3 + h * (D + k) * k ^ 2 + 4 * h * (h + D) * (D + k) * k +
        h * (h + D) * (D + k) ^ 2 + h * (h + D) ^ 2 * (D + k) + h ^ 2 * k ^ 2 + h ^ 2 * (h + D) * k,
      (D + k) * k * lkQ h D k]⟩

/-- **The gap between `1` and the last letter of `a_6`.** -/
theorem lk6_gap (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hk : 0 < k) (hm : 0 < m)
    (hm2 : m ^ 2 = k * (D + k)) (hy : 0 < y) (hyN : y ≠ lk6N h D k m) :
    ((y + lk6P h D k m)⁻¹ + (y + -lk6N h D k m)⁻¹ - (y + h * (h + D) / lkQ h D k)⁻¹ -
      (y + (k ^ 2 + (h + D) * k + (h + D) * (D + k)) / ((D + k) * k))⁻¹) *
        (1 - (lk6L h D k).val y) = -(lk6L h D k).val' y := by
  obtain ⟨hq, e⟩ := lk6_pair hh hH hG hk hm hm2 hy hyN
  have hQ := lkQ_pos hh hH hG
  have e1 : (y + h * (h + D) / lkQ h D k)⁻¹ = lkQ h D k / (h * (h + D) + y * lkQ h D k) := by
    field_simp; ring
  have e2 : (y + (k ^ 2 + (h + D) * k + (h + D) * (D + k)) / ((D + k) * k))⁻¹ =
      (D + k) * k / (k ^ 2 + (h + D) * k + (h + D) * (D + k) + y * ((D + k) * k)) := by
    field_simp; ring
  have m1 : 0 < h * (h + D) + y * lkQ h D k := by positivity
  have m2 : 0 < k ^ 2 + (h + D) * k + (h + D) * (D + k) + y * ((D + k) * k) := by positivity
  have hd : (lk6L h D k).den y = (h * (h + D) + y * lkQ h D k) *
      (k ^ 2 + (h + D) * k + (h + D) * (D + k) + y * ((D + k) * k)) := by
    sl_unfold [lk6L]; simp only [lkQ]; ring
  have hd' : (lk6L h D k).den' y = lkQ h D k *
      (k ^ 2 + (h + D) * k + (h + D) * (D + k) + y * ((D + k) * k)) +
        (h * (h + D) + y * lkQ h D k) * ((D + k) * k) := by
    sl_unfold [lk6L]; simp only [lkQ]; ring
  have hn : (lk6L h D k).num y = (lk6L h D k).num' y * (1 + y) := by
    sl_unfold [lk6L]; ring
  have hqe : lk6Q h D k y = (h * (h + D) + y * lkQ h D k) *
      (k ^ 2 + (h + D) * k + (h + D) * (D + k) + y * ((D + k) * k)) -
        (lk6L h D k).num' y * (1 + y) := by
    sl_unfold [lk6L]; simp only [lk6Q, lk6C, lkQ]; ring
  have hqd : 2 * k * (D + k) * lkQ h D k * y + 2 * k * (D + k) * h * (h + D) = lkQ h D k *
      (k ^ 2 + (h + D) * k + (h + D) * (D + k) + y * ((D + k) * k)) +
        (h * (h + D) + y * lkQ h D k) * ((D + k) * k) - (lk6L h D k).num' y := by
    sl_unfold [lk6L]; simp only [lkQ]; ring
  rw [e, e1, e2, sub_add_cancel, RatLetter.val, RatLetter.val', hn, hd, hd', hqd]
  generalize lk6Q h D k y = q at *
  generalize (lk6L h D k).num' y = a at *
  generalize h * (h + D) + y * lkQ h D k = M at *
  generalize k ^ 2 + (h + D) * k + (h + D) * (D + k) + y * ((D + k) * k) = N at *
  field_simp
  subst hqe; ring

end QED.ThreeLoopE
