/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneC.Interfaces

/-!
# Group I(c): the two Pauli-Villars weights

The weights `c₁`, `c₂` are large when the two heavy masses are close to each other. The conditions
`1 + c₁ + c₂ = 0` and `1 + c₁ x + c₂ y = 0` give `c₂ (y - x) = x - 1`, so `c₁ φ x + c₂ φ y` is
bounded when `φ y - φ x` is at most of the order of `(y - x) / x` (`copies_le`).
-/

@[expose] public section

open Filter Topology Set QED.WickModel QED.OrderNine

namespace QED.FourLoop.DressedLoop

noncomputable section

variable {X : Params} {x y c d A n : ℝ} {φ : ℝ → ℝ}

theorem copies_gap (hc : 1 + c + d = 0) (hm : 1 + c * x + d * y = 0) : d * (y - x) = x - 1 := by
  linear_combination hm - x * hc

/-- The bound of the two weights together, for ordered masses. -/
theorem copies_ordered (hx : 1 ≤ x) (hxy : x ≤ y) (hc : 1 + c + d = 0)
    (hm : 1 + c * x + d * y = 0) (h1 : |φ x| ≤ A) (h2 : |φ y| ≤ A)
    (h3 : y ≤ 2 * x → |φ y - φ x| ≤ A * ((y - x) / x)) : |c * φ x + d * φ y| ≤ 3 * A := by
  have hx0 : 0 < x := by linarith
  have hA : 0 ≤ A := (abs_nonneg _).trans h1
  have hg : |d| * (y - x) = x - 1 := by
    rw [← abs_of_nonneg (sub_nonneg.mpr hxy), ← abs_mul, copies_gap hc hm,
      abs_of_nonneg (by linarith)]
  have key : |d * (φ y - φ x)| ≤ 2 * A := by
    rw [abs_mul]
    rcases le_total y (2 * x) with h | h
    · refine (mul_le_mul_of_nonneg_left (h3 h) (abs_nonneg d)).trans ?_
      rw [show |d| * (A * ((y - x) / x)) = A * ((|d| * (y - x)) / x) by ring, hg]
      have : (x - 1) / x ≤ 1 := (div_le_one hx0).mpr (by linarith)
      nlinarith
    · have hd : |d| ≤ 1 := by nlinarith [abs_nonneg d]
      have ht : |φ y - φ x| ≤ 2 * A := (abs_sub _ _).trans (by linarith)
      nlinarith [abs_nonneg d, abs_nonneg (φ y - φ x)]
  rw [show c * φ x + d * φ y = -φ x + d * (φ y - φ x) by linear_combination φ x * hc]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg]
  linarith

/-- The smaller of the two squared masses of the Pauli-Villars copies, in units of the electron
mass. -/
def lightest (X : Params) : ℝ := min (X.M₁ ^ 2 / X.m ^ 2) (X.M₂ ^ 2 / X.m ^ 2)

/-- The squared mass ratios and the weights of the copies. -/
theorem copies_facts (hX : Regulated X) :
    1 ≤ X.M₁ ^ 2 / X.m ^ 2 ∧ 1 ≤ X.M₂ ^ 2 / X.m ^ 2 ∧
      1 + X.c₁ * (X.M₁ ^ 2 / X.m ^ 2) + X.c₂ * (X.M₂ ^ 2 / X.m ^ 2) = 0 := by
  have hm := hX.hm
  have h {M : ℝ} (hM : X.m < M) : 1 ≤ M ^ 2 / X.m ^ 2 := by
    rw [one_le_div (by positivity)]
    exact pow_le_pow_left₀ hm.le hM.le 2
  refine ⟨h hX.h₁, h hX.h₂, ?_⟩
  have := hX.hb
  field_simp
  linarith

theorem one_le_lightest (hX : Regulated X) : 1 ≤ lightest X :=
  le_min (copies_facts hX).1 (copies_facts hX).2.1

/-- **The bound of the two weights together**, in either order of the masses. -/
theorem copies_le (hX : Regulated X) (h1 : ∀ p, lightest X ≤ p → |φ p| ≤ A)
    (h2 : ∀ p q, lightest X ≤ p → p ≤ q → q ≤ 2 * p → |φ q - φ p| ≤ A * ((q - p) / p)) :
    |X.c₁ * φ (X.M₁ ^ 2 / X.m ^ 2) + X.c₂ * φ (X.M₂ ^ 2 / X.m ^ 2)| ≤ 3 * A := by
  obtain ⟨hx, hy, hm⟩ := copies_facts hX
  have hc := hX.ha
  have hlx : lightest X ≤ X.M₁ ^ 2 / X.m ^ 2 := min_le_left _ _
  have hly : lightest X ≤ X.M₂ ^ 2 / X.m ^ 2 := min_le_right _ _
  rcases le_total (X.M₁ ^ 2 / X.m ^ 2) (X.M₂ ^ 2 / X.m ^ 2) with h | h
  · exact copies_ordered hx h hc hm (h1 _ hlx) (h1 _ hly) (h2 _ _ hlx h)
  · rw [add_comm]
    exact copies_ordered hy h (by linarith) (by linarith) (h1 _ hly) (h1 _ hlx) (h2 _ _ hly h)

/-- Both squared masses tend to infinity. -/
theorem lightest_atTop : Tendsto lightest fermionRemoval atTop := by
  have h : Tendsto (fun X : Params => min (X.M₁ / X.m) (X.M₂ / X.m)) fermionRemoval atTop :=
    tendsto_comap.mono_left inf_le_left
  refine tendsto_atTop_mono' _ ?_ h
  filter_upwards [h.eventually_ge_atTop 1] with X hX
  have h1 := hX.trans (min_le_left _ _)
  have h2 := hX.trans (min_le_right _ _)
  refine min_le_min ?_ ?_ <;> rw [← div_pow] <;> nlinarith

theorem regulated_eventually : ∀ᶠ X in fermionRemoval, Regulated X :=
  mem_inf_of_right (mem_principal_self _)

end

end QED.FourLoop.DressedLoop

end
