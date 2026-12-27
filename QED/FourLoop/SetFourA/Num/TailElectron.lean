/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TotalProof.LblRemVars
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The electron variables at real lengths, electron mass one

* `abs_angleRem_le_quotient`: the angle remainder is at most `A B / (1 - z)`.
* `shrink_sub_le`: the change of `A` between two nearly equal lengths above `1`.
* `short_angleRem_le`: the product `(1 - A) (1 - B) ω` is of the order of the short length.
* `degenerate_variables`: for lengths at most `δ` the variables are near to `A = B = ω = 0`,
  `z = 1`.
-/

@[expose] public section

open QED.TotalProof.Lbl

namespace QED.FourLoop.SetFourA.Num.Tail

theorem abs_angleRem_le_quotient {Q₁ Q₂ t : ℝ} (h1 : 0 < Q₁) (h2 : 0 < Q₂) (ht : t ^ 2 < 1) :
    |angleRem Q₁ Q₂ t 1| ≤ shrink Q₁ 1 * shrink Q₂ 1 / (1 - angleZ Q₁ Q₂ 1) := by
  have z0 := angleZ_pos h1 h2 one_pos
  have z1 := angleZ_lt_one h1 h2 one_pos
  have a0 := shrink_pos Q₁ 1
  have b0 := shrink_pos Q₂ 1
  have hs : 0 < √(1 - t ^ 2) := Real.sqrt_pos.2 (by linarith)
  have e : Real.arctan (angleZ Q₁ Q₂ 1 * √(1 - t ^ 2) / (1 - angleZ Q₁ Q₂ 1 * t)) /
      √(1 - t ^ 2) = Q₁ * Q₂ * angleTerm Q₁ Q₂ t 1 := by
    unfold angleTerm
    field_simp
  have key := abs_angle_sub_le ht z0.le z1
  rw [e] at key
  unfold angleRem
  rw [abs_div, abs_mul, abs_of_pos (mul_pos a0 b0), abs_of_pos (pow_pos z0 3),
    div_le_iff₀ (pow_pos z0 3)]
  calc _ ≤ angleZ Q₁ Q₂ 1 ^ 3 / (1 - angleZ Q₁ Q₂ 1) * (shrink Q₁ 1 * shrink Q₂ 1) := by gcongr
    _ = _ := by ring

theorem shrink_le_self {Q : ℝ} (hQ : 0 < Q) : shrink Q 1 ≤ Q := by
  have h := sq_mul_shrink_sq (m := 1) hQ
  have h₀ := shrink_pos Q 1
  refine abs_le_of_sq_le_sq' ?_ hQ.le |>.2
  nlinarith [sq_nonneg Q]

theorem shrink_sub_le {M h r : ℝ} (hM : 1 ≤ M) (hr : 0 ≤ r) (hr₁ : r ≤ 1) (hh : M ≤ h)
    (hh' : h ≤ (1 + r) * M) : |shrink h 1 - shrink M 1| ≤ 3 * r := by
  have M₀ : 0 < M := by linarith
  have h₀ : 0 < h := by linarith
  have e₁ := sq_mul_shrink_sq (m := 1) M₀
  have e₂ := sq_mul_shrink_sq (m := 1) h₀
  have a₁ := one_sub_shrink_le M₀ one_pos
  have a₂ := one_sub_shrink_le h₀ one_pos
  have p₁ := shrink_lt_one M₀ one_pos
  have p₂ := shrink_lt_one h₀ one_pos
  have q₂ := shrink_pos h 1
  set B₁ := shrink M 1
  set B₂ := shrink h 1
  rw [one_pow] at *
  have hM₂ : 1 ≤ M ^ 2 := one_le_pow₀ hM
  have hMh : M ^ 2 ≤ h ^ 2 := by gcongr
  rw [le_div_iff₀ (by positivity)] at a₁ a₂
  have b₁ : 1 - B₁ ≤ 1 / 2 := by nlinarith
  have b₂ : 1 - B₂ ≤ 1 / 2 := by nlinarith
  have c₁ : (1 - B₁) * M ^ 2 ≤ 1 := by nlinarith
  have d : h ^ 2 - M ^ 2 ≤ 3 * r * M ^ 2 := by
    have : h ^ 2 ≤ ((1 + r) * M) ^ 2 := by gcongr
    nlinarith [mul_nonneg hr (sub_nonneg.mpr hr₁), sq_nonneg M]
  have key : (B₂ - B₁) * (B₁ + B₂ * (1 - B₁)) = (h ^ 2 - M ^ 2) * ((1 - B₁) * (1 - B₂)) := by
    linear_combination (1 - B₁) * e₂ - (1 - B₂) * e₁
  have n₁ : 0 ≤ (1 - B₁) * (1 - B₂) := mul_nonneg (by linarith) (by linarith)
  have low : 1 / 2 ≤ B₁ + B₂ * (1 - B₁) := by nlinarith [mul_nonneg q₂.le (sub_nonneg.mpr p₁.le)]
  have up : (h ^ 2 - M ^ 2) * ((1 - B₁) * (1 - B₂)) ≤ 3 * r * (1 / 2) := by
    calc _ ≤ 3 * r * M ^ 2 * ((1 - B₁) * (1 - B₂)) := by gcongr
      _ = 3 * r * (((1 - B₁) * M ^ 2) * (1 - B₂)) := by ring
      _ ≤ 3 * r * (1 * (1 / 2)) := by
        have : 0 ≤ 1 - B₂ := by linarith
        gcongr
      _ = _ := by ring
  have pos : 0 ≤ B₂ - B₁ := by
    by_contra hn
    have : (B₂ - B₁) * (B₁ + B₂ * (1 - B₁)) < 0 := mul_neg_of_neg_of_pos (by linarith) (by linarith)
    have : 0 ≤ (h ^ 2 - M ^ 2) * ((1 - B₁) * (1 - B₂)) := mul_nonneg (by linarith) n₁
    linarith
  rw [abs_of_nonneg pos]
  nlinarith [mul_nonneg pos (sub_nonneg.mpr low)]

/-- One of the lengths is `h ≥ 1`, and the product of the lengths is at most `r h²`. -/
theorem short_angleRem_le {Q₁ Q₂ t h r : ℝ} (h1 : 0 < Q₁) (h2 : 0 < Q₂) (ht : t ^ 2 < 1)
    (hh : 1 ≤ h) (hr : 0 ≤ r) (hQ : h = Q₁ ∨ h = Q₂) (hp : Q₁ * Q₂ ≤ r * h ^ 2) :
    |(1 - shrink Q₁ 1) * (1 - shrink Q₂ 1) * angleRem Q₁ Q₂ t 1| ≤ 4 * r := by
  have z0 := angleZ_pos h1 h2 one_pos
  have z1 := angleZ_lt_one h1 h2 one_pos
  have ez := angleZ_eq h1 h2 one_pos
  have bound := abs_angleRem_le_quotient h1 h2 ht
  have a₁ := one_sub_shrink_le h1 one_pos
  have a₂ := one_sub_shrink_le h2 one_pos
  have p₁ := shrink_lt_one h1 one_pos
  have p₂ := shrink_lt_one h2 one_pos
  have q₁ := shrink_pos Q₁ 1
  have q₂ := shrink_pos Q₂ 1
  have hsq := angleZ_sq h1 h2 one_pos
  rw [← hsq, abs_mul, abs_of_nonneg (sq_nonneg _)]
  set z := angleZ Q₁ Q₂ 1
  have small : z ^ 2 * (1 + h ^ 2) ≤ 1 := by
    have h₀ : 0 < 1 + h ^ 2 := by positivity
    rw [← le_div_iff₀ h₀, hsq]
    rcases hQ with rfl | rfl
    · refine (mul_le_of_le_one_right (by linarith) (by linarith)).trans ?_
      simpa using a₁
    · refine (mul_le_of_le_one_left (by linarith) (by linarith)).trans ?_
      simpa using a₂
  have AB : shrink Q₁ 1 * shrink Q₂ 1 = z * (Q₁ * Q₂) := by
    rw [ez]; field_simp
  have hh₂ : 1 ≤ h ^ 2 := one_le_pow₀ hh
  have z2 : z ≤ 4 / 5 := by nlinarith
  have hz : 0 < 1 - z := by linarith
  calc _ ≤ z ^ 2 * (z * (Q₁ * Q₂) / (1 - z)) := by rw [← AB]; gcongr
    _ ≤ z ^ 2 * (z * (r * h ^ 2) / (1 - z)) := by gcongr
    _ = r * (z ^ 2 * h ^ 2) * (z / (1 - z)) := by ring
    _ ≤ r * 1 * 4 := by
      have : z / (1 - z) ≤ 4 := by rw [div_le_iff₀ hz]; linarith
      have : z ^ 2 * h ^ 2 ≤ 1 := by nlinarith [sq_nonneg z]
      gcongr
    _ = _ := by ring

/-- The variables near the point where both lengths are zero. -/
theorem degenerate_variables {Q₁ Q₂ t δ : ℝ} (h1 : 0 < Q₁) (h2 : 0 < Q₂) (ht : t ^ 2 < 1)
    (d₁ : Q₁ ≤ δ) (d₂ : Q₂ ≤ δ) : |1 - shrink Q₁ 1 - 1| ≤ δ ∧ |1 - shrink Q₂ 1 - 1| ≤ δ ∧
      |angleZ Q₁ Q₂ 1 - 1| ≤ δ ∧ |angleRem Q₁ Q₂ t 1 - 0| ≤ δ := by
  have z0 := angleZ_pos h1 h2 one_pos
  have z1 := angleZ_lt_one h1 h2 one_pos
  have p₁ := shrink_lt_one h1 one_pos
  have p₂ := shrink_lt_one h2 one_pos
  have q₁ := shrink_pos Q₁ 1
  have q₂ := shrink_pos Q₂ 1
  have s₁ := (shrink_le_self h1).trans d₁
  have s₂ := (shrink_le_self h2).trans d₂
  have hsq := angleZ_sq h1 h2 one_pos
  have hle := angleZ_le h1 h2 one_pos
  have bound := abs_angleRem_le_quotient h1 h2 ht
  set z := angleZ Q₁ Q₂ 1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [abs_le]; constructor <;> linarith
  · rw [abs_le]; constructor <;> linarith
  · rw [abs_le]
    refine ⟨?_, by linarith⟩
    rcases le_total 1 δ with hδ | hδ
    · linarith
    · have : (1 - δ) ^ 2 ≤ z ^ 2 := by
        rw [hsq, sq]
        exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
      linarith [abs_le_of_sq_le_sq' this z0.le |>.2]
  · rw [sub_zero]
    refine bound.trans ?_
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg q₁.le (sub_nonneg.mpr s₂), mul_nonneg q₂.le (sub_nonneg.mpr s₁)]

end QED.FourLoop.SetFourA.Num.Tail

end
