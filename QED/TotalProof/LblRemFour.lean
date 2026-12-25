/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TotalProof.LblMaster

/-!
# The twelve electron kernels are combinations of four functions

With `a = root Q₁ m`, `b = root Q₂ m` and `X = angleTerm Q₁ Q₂ t m`, every kernel of `LblMaster`
is a combination of `X`, `fourA = (a - 1 - 2 Q₂² X) / m²`, `fourB = (b - 1 - 2 Q₁² X) / m²` and
`four0 = 1 - Q₁² Q₂² X / m²`. The coefficients `coefX`, `coefA`,
`coefB`, `coef0` do not contain `m`.
The main result is `kernel_eq_four`.
-/

@[expose] public section

namespace QED.TotalProof.Lbl

/-- The function `(a - 1 - 2 Q₂² X) / m²`. -/
noncomputable def fourA (Q₁ Q₂ t m : ℝ) : ℝ :=
  (root Q₁ m - 1 - 2 * Q₂ ^ 2 * angleTerm Q₁ Q₂ t m) / m ^ 2

/-- The function `(b - 1 - 2 Q₁² X) / m²`. -/
noncomputable def fourB (Q₁ Q₂ t m : ℝ) : ℝ :=
  (root Q₂ m - 1 - 2 * Q₁ ^ 2 * angleTerm Q₁ Q₂ t m) / m ^ 2

/-- The function `1 - Q₁² Q₂² X / m²`. -/
noncomputable def four0 (Q₁ Q₂ t m : ℝ) : ℝ :=
  1 - Q₁ ^ 2 * Q₂ ^ 2 * angleTerm Q₁ Q₂ t m / m ^ 2

/-- The coefficients of the angle term in the twelve kernels. -/
noncomputable def coefX (Q₁ Q₂ t : ℝ) : Fin 12 → ℝ :=
  ![(8 * (t - 1) * (t + 1)) / (Q₁ ^ 2 + 2 * Q₁ * Q₂ * t + Q₂ ^ 2),
    (16 * (t - 1) * (t + 1)) / (Q₁ ^ 2 + 2 * Q₁ * Q₂ * t + Q₂ ^ 2),
    (-8 * t) / (Q₁ * Q₂),
    (16 * (Q₁ + Q₂ * t)) / (Q₁ * (Q₁ ^ 2 + 2 * Q₁ * Q₂ * t + Q₂ ^ 2)),
    (8 * Q₁ * t * (2 * Q₁ ^ 2 + 4 * Q₁ * Q₂ * t + Q₂ ^ 2 * t ^ 2 + Q₂ ^ 2)) / (Q₂ * (Q₁
      ^ 2 + 2 * Q₁ * Q₂ * t + Q₂ ^ 2)),
    (-8 * (Q₁ + Q₂ * t) * (Q₁ ^ 2 * t ^ 2 + Q₁ ^ 2 + 4 * Q₁ * Q₂ * t + 2 * Q₂ ^ 2)) /
      (Q₁ * (Q₁ ^ 2 + 2 * Q₁ * Q₂ * t + Q₂ ^ 2)),
    (-8 * Q₁ * (Q₁ + Q₂ * t) * (t ^ 2 + 1)) / (Q₁ ^ 2 + 2 * Q₁ * Q₂ * t + Q₂ ^ 2),
    (-16 * Q₁ ^ 2 * t * (Q₁ + Q₂ * t)) / (Q₂ * (Q₁ ^ 2 + 2 * Q₁ * Q₂ * t + Q₂ ^ 2)),
    (8 * (Q₁ + Q₂ * t) * (Q₁ * t + Q₂)) / (Q₁ * Q₂),
    (-8 * (t - 1) * (t + 1) * (Q₁ ^ 2 + Q₁ * Q₂ * t + Q₂ ^ 2)) / ((Q₁ ^ 2 + 2 * Q₁ * Q₂
      * t + Q₂ ^ 2)),
    (-8 * (2 * Q₁ * t + Q₂) * (2 * Q₁ ^ 2 + 4 * Q₁ * Q₂ * t + Q₂ ^ 2 * t ^ 2 + Q₂ ^ 2))
      / (Q₂ * (Q₁ ^ 2 + 2 * Q₁ * Q₂ * t + Q₂ ^ 2)),
    (-4 * (Q₁ - Q₂) * (Q₁ + Q₂) * (t ^ 2 + 1)) / (Q₁ ^ 2 + 2 * Q₁ * Q₂ * t + Q₂ ^ 2)]

/-- The coefficients of `fourA` in the twelve kernels. -/
noncomputable def coefA (Q₁ Q₂ t : ℝ) : Fin 12 → ℝ :=
  ![(2 * (Q₁ * t + Q₂)) / (Q₂ * (Q₁ ^ 2 + 2 * Q₁ * Q₂ * t + Q₂ ^ 2)),
    (4 * (t - 1) * (t + 1)) / (Q₁ ^ 2 + 2 * Q₁ * Q₂ * t + Q₂ ^ 2),
    (-Q₁ ^ 2 - 3 * Q₁ * Q₂ * t - 2 * Q₂ ^ 2) / (Q₂ ^ 2 * (Q₁ ^ 2 + 2 * Q₁ * Q₂ * t + Q₂
      ^ 2)),
    (2 * t * (3 * Q₁ + 2 * Q₂ * t)) / (Q₂ * (Q₁ ^ 2 + 2 * Q₁ * Q₂ * t + Q₂ ^ 2)),
    (Q₁ * (2 * Q₁ ^ 3 + 4 * Q₁ ^ 2 * Q₂ * t + Q₁ * Q₂ ^ 2 * t ^ 2 + 2 * Q₁ * Q₂ ^ 2 + Q₂
      ^ 3 * t)) / (Q₂ ^ 2 * (Q₁ ^ 2 + 2 * Q₁ * Q₂ * t + Q₂ ^ 2)),
    (-(Q₁ * t + Q₂) * (5 * Q₁ ^ 2 + 11 * Q₁ * Q₂ * t + 4 * Q₂ ^ 2 * t ^ 2 + 2 * Q₂ ^ 2))
      / (Q₂ * (Q₁ ^ 2 + 2 * Q₁ * Q₂ * t + Q₂ ^ 2)),
    (-Q₁ * (5 * Q₁ ^ 2 * t + 5 * Q₁ * Q₂ * t ^ 2 - Q₁ * Q₂ + Q₂ ^ 2 * t)) / (Q₂ * (Q₁ ^
      2 + 2 * Q₁ * Q₂ * t + Q₂ ^ 2)),
    (-2 * Q₁ ^ 2 * (Q₁ ^ 2 + 3 * Q₁ * Q₂ * t + 2 * Q₂ ^ 2 * t ^ 2 + Q₂ ^ 2)) / (Q₂ ^ 2 *
      (Q₁ ^ 2 + 2 * Q₁ * Q₂ * t + Q₂ ^ 2)),
    (Q₁ ^ 2 + 2 * Q₁ * Q₂ * t + Q₂ ^ 2) / (Q₂ ^ 2),
    (-(Q₁ * t + Q₂) * (Q₁ ^ 2 + Q₁ * Q₂ * t + Q₂ ^ 2)) / (Q₂ * (Q₁ ^ 2 + 2 * Q₁ * Q₂ * t
      + Q₂ ^ 2)),
    (-4 * Q₁ ^ 4 - 14 * Q₁ ^ 3 * Q₂ * t - 12 * Q₁ ^ 2 * Q₂ ^ 2 * t ^ 2 - 4 * Q₁ ^ 2 * Q₂
      ^ 2 - 4 * Q₁ * Q₂ ^ 3 * t ^ 3 - 3 * Q₁ * Q₂ ^ 3 * t - Q₂ ^ 4) / (Q₂ ^ 2 * (Q₁
      ^ 2 + 2 * Q₁ * Q₂ * t + Q₂ ^ 2)),
    (-3 * Q₁ ^ 3 * t - 2 * Q₁ ^ 2 * Q₂ * t ^ 2 + 3 * Q₁ ^ 2 * Q₂ - 4 * Q₁ * Q₂ ^ 2 * t ^
      3 + 5 * Q₁ * Q₂ ^ 2 * t + Q₂ ^ 3) / (2 * Q₂ * (Q₁ ^ 2 + 2 * Q₁ * Q₂ * t + Q₂ ^
      2))]

/-- The coefficients of `fourB` in the twelve kernels. -/
noncomputable def coefB (Q₁ Q₂ t : ℝ) : Fin 12 → ℝ :=
  ![(2 * (Q₁ + Q₂ * t)) / (Q₁ * (Q₁ ^ 2 + 2 * Q₁ * Q₂ * t + Q₂ ^ 2)),
    0,
    (-2 * Q₁ ^ 2 - 3 * Q₁ * Q₂ * t - Q₂ ^ 2) / (Q₁ ^ 2 * (Q₁ ^ 2 + 2 * Q₁ * Q₂ * t + Q₂
      ^ 2)),
    (2 * (2 * Q₁ ^ 2 + 2 * Q₁ * Q₂ * t + Q₂ ^ 2)) / (Q₁ ^ 2 * (Q₁ ^ 2 + 2 * Q₁ * Q₂ * t
      + Q₂ ^ 2)),
    ((Q₁ + Q₂ * t) * (2 * Q₁ + 3 * Q₂ * t)) / (Q₁ ^ 2 + 2 * Q₁ * Q₂ * t + Q₂ ^ 2),
    (-4 * Q₁ ^ 4 * t ^ 2 + Q₁ ^ 4 - 6 * Q₁ ^ 3 * Q₂ * t ^ 3 - 6 * Q₁ ^ 3 * Q₂ * t - 13 *
      Q₁ ^ 2 * Q₂ ^ 2 * t ^ 2 - 4 * Q₁ ^ 2 * Q₂ ^ 2 - 10 * Q₁ * Q₂ ^ 3 * t - 2 * Q₂
      ^ 4) / (Q₁ ^ 2 * (Q₁ ^ 2 + 2 * Q₁ * Q₂ * t + Q₂ ^ 2)),
    (-4 * Q₁ ^ 2 * t ^ 2 + Q₁ ^ 2 - 6 * Q₁ * Q₂ * t ^ 3 + 2 * Q₁ * Q₂ * t - 3 * Q₂ ^ 2 *
      t ^ 2) / (Q₁ ^ 2 + 2 * Q₁ * Q₂ * t + Q₂ ^ 2),
    (-2 * Q₁ * (2 * Q₁ * t ^ 2 + Q₁ + 2 * Q₂ * t ^ 3 + 2 * Q₂ * t)) / ((Q₁ ^ 2 + 2 * Q₁
      * Q₂ * t + Q₂ ^ 2)),
    (Q₁ ^ 2 + 2 * Q₁ * Q₂ * t + Q₂ ^ 2) / (Q₁ ^ 2),
    (-(Q₁ + Q₂ * t) * (Q₁ ^ 2 + Q₁ * Q₂ * t + Q₂ ^ 2)) / (Q₁ * (Q₁ ^ 2 + 2 * Q₁ * Q₂ * t
      + Q₂ ^ 2)),
    (-(Q₁ + Q₂ * t) * (4 * Q₁ ^ 2 * t ^ 2 + 4 * Q₁ ^ 2 + 10 * Q₁ * Q₂ * t + 3 * Q₂ ^ 2))
      / (Q₁ * (Q₁ ^ 2 + 2 * Q₁ * Q₂ * t + Q₂ ^ 2)),
    (-Q₁ ^ 3 + 4 * Q₁ ^ 2 * Q₂ * t ^ 3 - 5 * Q₁ ^ 2 * Q₂ * t + 2 * Q₁ * Q₂ ^ 2 * t ^ 2 -
      3 * Q₁ * Q₂ ^ 2 + 3 * Q₂ ^ 3 * t) / (2 * Q₁ * (Q₁ ^ 2 + 2 * Q₁ * Q₂ * t + Q₂ ^
      2))]

/-- The coefficients of `four0` in the twelve kernels. -/
noncomputable def coef0 (Q₁ Q₂ t : ℝ) : Fin 12 → ℝ :=
  ![0,
    0,
    (2) / (Q₁ ^ 2 * Q₂ ^ 2),
    (-4 * (Q₁ * t + Q₂)) / (Q₁ ^ 2 * Q₂ * (Q₁ ^ 2 + 2 * Q₁ * Q₂ * t + Q₂ ^ 2)),
    (-4 * (Q₁ + Q₂ * t) ^ 2) / (Q₂ ^ 2 * (Q₁ ^ 2 + 2 * Q₁ * Q₂ * t + Q₂ ^ 2)),
    (4 * (Q₁ * t + Q₂) ^ 3) / (Q₁ ^ 2 * Q₂ * (Q₁ ^ 2 + 2 * Q₁ * Q₂ * t + Q₂ ^ 2)),
    (4 * t ^ 2 * (Q₁ * t + Q₂)) / (Q₂ * (Q₁ ^ 2 + 2 * Q₁ * Q₂ * t + Q₂ ^ 2)),
    (4 * Q₁ * (Q₁ + Q₂ * t)) / (Q₂ ^ 2 * (Q₁ ^ 2 + 2 * Q₁ * Q₂ * t + Q₂ ^ 2)),
    (-2 * (Q₁ ^ 2 + 2 * Q₁ * Q₂ * t + Q₂ ^ 2)) / (Q₁ ^ 2 * Q₂ ^ 2),
    0,
    (4 * (Q₁ + Q₂ * t) * (2 * Q₁ ^ 2 + 3 * Q₁ * Q₂ * t + Q₂ ^ 2)) / (Q₁ * Q₂ ^ 2 * (Q₁ ^
      2 + 2 * Q₁ * Q₂ * t + Q₂ ^ 2)),
    (2 * t * (Q₁ - Q₂) * (Q₁ + Q₂)) / (Q₁ * Q₂ * (Q₁ ^ 2 + 2 * Q₁ * Q₂ * t + Q₂ ^ 2))]

theorem root_sq {Q m : ℝ} : root Q m ^ 2 = 1 + 4 * m ^ 2 / Q ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem ker1_eq_four {Q₁ Q₂ t e a b X : ℝ} (h1 : Q₁ ≠ 0) (h2 : Q₂ ≠ 0) (he : e ≠ 0)
    (hS : Q₁ ^ 2 + 2 * Q₁ * Q₂ * t + Q₂ ^ 2 ≠ 0) (ha : a ^ 2 = 1 + 4 * e / Q₁ ^ 2)
    (hb : b ^ 2 = 1 + 4 * e / Q₂ ^ 2) :
    ker1 Q₁ Q₂ t e a b X =
      (8 * (t - 1) * (t + 1)) / (Q₁ ^ 2 + 2 * Q₁ * Q₂ * t + Q₂ ^ 2) * X +
      (2 * (Q₁ * t + Q₂)) / (Q₂ * (Q₁ ^ 2 + 2 * Q₁ * Q₂ * t + Q₂ ^ 2)) * ((a - 1 - 2 * Q₂
        ^ 2 * X) / e) +
      (2 * (Q₁ + Q₂ * t)) / (Q₁ * (Q₁ ^ 2 + 2 * Q₁ * Q₂ * t + Q₂ ^ 2)) * ((b - 1 - 2 * Q₁
        ^ 2 * X) / e) +
      0 * (1 - Q₁ ^ 2 * Q₂ ^ 2 * X / e) := by
  unfold ker1
  obtain ⟨S, hSd⟩ : ∃ S, S = Q₁ ^ 2 + 2 * Q₁ * Q₂ * t + Q₂ ^ 2 := ⟨_, rfl⟩
  rw [← hSd] at hS ⊢
  linear_combination (norm := (field_simp; subst hSd; ring))
    (Q₁ * t) / (2 * Q₂ * e * S) * ha +
    (Q₂ * t) / (2 * Q₁ * e * S) * hb

theorem ker2_eq_four {Q₁ Q₂ t e a b X : ℝ} (h1 : Q₁ ≠ 0) (h2 : Q₂ ≠ 0) (he : e ≠ 0)
    (hS : Q₁ ^ 2 + 2 * Q₁ * Q₂ * t + Q₂ ^ 2 ≠ 0) (ha : a ^ 2 = 1 + 4 * e / Q₁ ^ 2)
    (_hb : b ^ 2 = 1 + 4 * e / Q₂ ^ 2) :
    ker2 Q₁ Q₂ t e a b X =
      (16 * (t - 1) * (t + 1)) / (Q₁ ^ 2 + 2 * Q₁ * Q₂ * t + Q₂ ^ 2) * X +
      (4 * (t - 1) * (t + 1)) / (Q₁ ^ 2 + 2 * Q₁ * Q₂ * t + Q₂ ^ 2) * ((a - 1 - 2 * Q₂ ^
        2 * X) / e) +
      0 * ((b - 1 - 2 * Q₁ ^ 2 * X) / e) +
      0 * (1 - Q₁ ^ 2 * Q₂ ^ 2 * X / e) := by
  unfold ker2
  obtain ⟨S, hSd⟩ : ∃ S, S = Q₁ ^ 2 + 2 * Q₁ * Q₂ * t + Q₂ ^ 2 := ⟨_, rfl⟩
  rw [← hSd] at hS ⊢
  linear_combination (norm := (field_simp; subst hSd; ring))
    (Q₁ * t) / (Q₂ * e * S) * ha

theorem ker3_eq_four {Q₁ Q₂ t e a b X : ℝ} (h1 : Q₁ ≠ 0) (h2 : Q₂ ≠ 0) (he : e ≠ 0)
    (hS : Q₁ ^ 2 + 2 * Q₁ * Q₂ * t + Q₂ ^ 2 ≠ 0) (ha : a ^ 2 = 1 + 4 * e / Q₁ ^ 2)
    (hb : b ^ 2 = 1 + 4 * e / Q₂ ^ 2) :
    ker3 Q₁ Q₂ t e a b X =
      (-8 * t) / (Q₁ * Q₂) * X +
      (-Q₁ ^ 2 - 3 * Q₁ * Q₂ * t - 2 * Q₂ ^ 2) / (Q₂ ^ 2 * (Q₁ ^ 2 + 2 * Q₁ * Q₂ * t + Q₂
        ^ 2)) * ((a - 1 - 2 * Q₂ ^ 2 * X) / e) +
      (-2 * Q₁ ^ 2 - 3 * Q₁ * Q₂ * t - Q₂ ^ 2) / (Q₁ ^ 2 * (Q₁ ^ 2 + 2 * Q₁ * Q₂ * t + Q₂
        ^ 2)) * ((b - 1 - 2 * Q₁ ^ 2 * X) / e) +
      (2) / (Q₁ ^ 2 * Q₂ ^ 2) * (1 - Q₁ ^ 2 * Q₂ ^ 2 * X / e) := by
  unfold ker3
  obtain ⟨S, hSd⟩ : ∃ S, S = Q₁ ^ 2 + 2 * Q₁ * Q₂ * t + Q₂ ^ 2 := ⟨_, rfl⟩
  rw [← hSd] at hS ⊢
  linear_combination (norm := (field_simp; subst hSd; ring))
    (-Q₁ * t) / (2 * Q₂ * e * S) * ha +
    (-Q₂ * t) / (2 * Q₁ * e * S) * hb

theorem ker4_eq_four {Q₁ Q₂ t e a b X : ℝ} (h1 : Q₁ ≠ 0) (h2 : Q₂ ≠ 0) (he : e ≠ 0)
    (hS : Q₁ ^ 2 + 2 * Q₁ * Q₂ * t + Q₂ ^ 2 ≠ 0) (ha : a ^ 2 = 1 + 4 * e / Q₁ ^ 2)
    (hb : b ^ 2 = 1 + 4 * e / Q₂ ^ 2) :
    ker4 Q₁ Q₂ t e a b X =
      (16 * (Q₁ + Q₂ * t)) / (Q₁ * (Q₁ ^ 2 + 2 * Q₁ * Q₂ * t + Q₂ ^ 2)) * X +
      (2 * t * (3 * Q₁ + 2 * Q₂ * t)) / (Q₂ * (Q₁ ^ 2 + 2 * Q₁ * Q₂ * t + Q₂ ^ 2)) * ((a -
        1 - 2 * Q₂ ^ 2 * X) / e) +
      (2 * (2 * Q₁ ^ 2 + 2 * Q₁ * Q₂ * t + Q₂ ^ 2)) / (Q₁ ^ 2 * (Q₁ ^ 2 + 2 * Q₁ * Q₂ * t
        + Q₂ ^ 2)) * ((b - 1 - 2 * Q₁ ^ 2 * X) / e) +
      (-4 * (Q₁ * t + Q₂)) / (Q₁ ^ 2 * Q₂ * (Q₁ ^ 2 + 2 * Q₁ * Q₂ * t + Q₂ ^ 2)) * (1 - Q₁
        ^ 2 * Q₂ ^ 2 * X / e) := by
  unfold ker4
  obtain ⟨S, hSd⟩ : ∃ S, S = Q₁ ^ 2 + 2 * Q₁ * Q₂ * t + Q₂ ^ 2 := ⟨_, rfl⟩
  rw [← hSd] at hS ⊢
  linear_combination (norm := (field_simp; subst hSd; ring))
    (-Q₁ * t) / (Q₂ * e * S) * ha +
    (-Q₂ * t) / (Q₁ * e * S) * hb

theorem ker5_eq_four {Q₁ Q₂ t e a b X : ℝ} (h1 : Q₁ ≠ 0) (h2 : Q₂ ≠ 0) (he : e ≠ 0)
    (hS : Q₁ ^ 2 + 2 * Q₁ * Q₂ * t + Q₂ ^ 2 ≠ 0) (ha : a ^ 2 = 1 + 4 * e / Q₁ ^ 2)
    (hb : b ^ 2 = 1 + 4 * e / Q₂ ^ 2) :
    ker5 Q₁ Q₂ t e a b X =
      (8 * Q₁ * t * (2 * Q₁ ^ 2 + 4 * Q₁ * Q₂ * t + Q₂ ^ 2 * t ^ 2 + Q₂ ^ 2)) / (Q₂ * (Q₁
        ^ 2 + 2 * Q₁ * Q₂ * t + Q₂ ^ 2)) * X +
      (Q₁ * (2 * Q₁ ^ 3 + 4 * Q₁ ^ 2 * Q₂ * t + Q₁ * Q₂ ^ 2 * t ^ 2 + 2 * Q₁ * Q₂ ^ 2 + Q₂
        ^ 3 * t)) / (Q₂ ^ 2 * (Q₁ ^ 2 + 2 * Q₁ * Q₂ * t + Q₂ ^ 2)) * ((a - 1 - 2 *
        Q₂ ^ 2 * X) / e) +
      ((Q₁ + Q₂ * t) * (2 * Q₁ + 3 * Q₂ * t)) / (Q₁ ^ 2 + 2 * Q₁ * Q₂ * t + Q₂ ^ 2) *
        ((b - 1 - 2 * Q₁ ^ 2 * X) / e) +
      (-4 * (Q₁ + Q₂ * t) ^ 2) / (Q₂ ^ 2 * (Q₁ ^ 2 + 2 * Q₁ * Q₂ * t + Q₂ ^ 2)) * (1 - Q₁
        ^ 2 * Q₂ ^ 2 * X / e) := by
  unfold ker5
  obtain ⟨S, hSd⟩ : ∃ S, S = Q₁ ^ 2 + 2 * Q₁ * Q₂ * t + Q₂ ^ 2 := ⟨_, rfl⟩
  rw [← hSd] at hS ⊢
  linear_combination (norm := (field_simp; subst hSd; ring))
    (Q₁ ^ 2 * t * (2 * Q₁ + Q₂ * t)) / (2 * Q₂ * e * S) * ha +
    (-Q₂ ^ 2 * t ^ 2) / (2 * e * S) * hb

theorem ker6_eq_four {Q₁ Q₂ t e a b X : ℝ} (h1 : Q₁ ≠ 0) (h2 : Q₂ ≠ 0) (he : e ≠ 0)
    (hS : Q₁ ^ 2 + 2 * Q₁ * Q₂ * t + Q₂ ^ 2 ≠ 0) (ha : a ^ 2 = 1 + 4 * e / Q₁ ^ 2)
    (hb : b ^ 2 = 1 + 4 * e / Q₂ ^ 2) :
    ker6 Q₁ Q₂ t e a b X =
      (-8 * (Q₁ + Q₂ * t) * (Q₁ ^ 2 * t ^ 2 + Q₁ ^ 2 + 4 * Q₁ * Q₂ * t + 2 * Q₂ ^ 2)) /
        (Q₁ * (Q₁ ^ 2 + 2 * Q₁ * Q₂ * t + Q₂ ^ 2)) * X +
      (-(Q₁ * t + Q₂) * (5 * Q₁ ^ 2 + 11 * Q₁ * Q₂ * t + 4 * Q₂ ^ 2 * t ^ 2 + 2 * Q₂ ^ 2))
        / (Q₂ * (Q₁ ^ 2 + 2 * Q₁ * Q₂ * t + Q₂ ^ 2)) * ((a - 1 - 2 * Q₂ ^ 2 * X) /
        e) +
      (-4 * Q₁ ^ 4 * t ^ 2 + Q₁ ^ 4 - 6 * Q₁ ^ 3 * Q₂ * t ^ 3 - 6 * Q₁ ^ 3 * Q₂ * t - 13 *
        Q₁ ^ 2 * Q₂ ^ 2 * t ^ 2 - 4 * Q₁ ^ 2 * Q₂ ^ 2 - 10 * Q₁ * Q₂ ^ 3 * t - 2 *
        Q₂ ^ 4) / (Q₁ ^ 2 * (Q₁ ^ 2 + 2 * Q₁ * Q₂ * t + Q₂ ^ 2)) * ((b - 1 - 2 * Q₁
        ^ 2 * X) / e) +
      (4 * (Q₁ * t + Q₂) ^ 3) / (Q₁ ^ 2 * Q₂ * (Q₁ ^ 2 + 2 * Q₁ * Q₂ * t + Q₂ ^ 2)) * (1 -
        Q₁ ^ 2 * Q₂ ^ 2 * X / e) := by
  unfold ker6
  obtain ⟨S, hSd⟩ : ∃ S, S = Q₁ ^ 2 + 2 * Q₁ * Q₂ * t + Q₂ ^ 2 := ⟨_, rfl⟩
  rw [← hSd] at hS ⊢
  linear_combination (norm := (field_simp; subst hSd; ring))
    (Q₁ ^ 2 * t * (Q₁ + Q₂ * t)) / (2 * Q₂ * e * S) * ha +
    (Q₂ * t * (2 * Q₁ ^ 2 * t ^ 2 + Q₁ ^ 2 + 5 * Q₁ * Q₂ * t + 2 * Q₂ ^ 2)) / (2 * Q₁ *
      e * S) * hb

theorem ker7_eq_four {Q₁ Q₂ t e a b X : ℝ} (h1 : Q₁ ≠ 0) (h2 : Q₂ ≠ 0) (he : e ≠ 0)
    (hS : Q₁ ^ 2 + 2 * Q₁ * Q₂ * t + Q₂ ^ 2 ≠ 0) (ha : a ^ 2 = 1 + 4 * e / Q₁ ^ 2)
    (hb : b ^ 2 = 1 + 4 * e / Q₂ ^ 2) :
    ker7 Q₁ Q₂ t e a b X =
      (-8 * Q₁ * (Q₁ + Q₂ * t) * (t ^ 2 + 1)) / (Q₁ ^ 2 + 2 * Q₁ * Q₂ * t + Q₂ ^ 2) * X +
      (-Q₁ * (5 * Q₁ ^ 2 * t + 5 * Q₁ * Q₂ * t ^ 2 - Q₁ * Q₂ + Q₂ ^ 2 * t)) / (Q₂ * (Q₁ ^
        2 + 2 * Q₁ * Q₂ * t + Q₂ ^ 2)) * ((a - 1 - 2 * Q₂ ^ 2 * X) / e) +
      (-4 * Q₁ ^ 2 * t ^ 2 + Q₁ ^ 2 - 6 * Q₁ * Q₂ * t ^ 3 + 2 * Q₁ * Q₂ * t - 3 * Q₂ ^ 2 *
        t ^ 2) / (Q₁ ^ 2 + 2 * Q₁ * Q₂ * t + Q₂ ^ 2) * ((b - 1 - 2 * Q₁ ^ 2 * X) /
        e) +
      (4 * t ^ 2 * (Q₁ * t + Q₂)) / (Q₂ * (Q₁ ^ 2 + 2 * Q₁ * Q₂ * t + Q₂ ^ 2)) * (1 - Q₁ ^
        2 * Q₂ ^ 2 * X / e) := by
  unfold ker7
  obtain ⟨S, hSd⟩ : ∃ S, S = Q₁ ^ 2 + 2 * Q₁ * Q₂ * t + Q₂ ^ 2 := ⟨_, rfl⟩
  rw [← hSd] at hS ⊢
  linear_combination (norm := (field_simp; subst hSd; ring))
    (-Q₁ ^ 2 * t * (-Q₁ + Q₂ * t)) / (2 * Q₂ * e * S) * ha +
    (Q₂ * t * (2 * Q₁ * t ^ 2 + Q₁ + Q₂ * t)) / (2 * e * S) * hb

theorem ker8_eq_four {Q₁ Q₂ t e a b X : ℝ} (h1 : Q₁ ≠ 0) (h2 : Q₂ ≠ 0) (he : e ≠ 0)
    (hS : Q₁ ^ 2 + 2 * Q₁ * Q₂ * t + Q₂ ^ 2 ≠ 0) (_ha : a ^ 2 = 1 + 4 * e / Q₁ ^ 2)
    (_hb : b ^ 2 = 1 + 4 * e / Q₂ ^ 2) :
    ker8 Q₁ Q₂ t e a b X =
      (-16 * Q₁ ^ 2 * t * (Q₁ + Q₂ * t)) / (Q₂ * (Q₁ ^ 2 + 2 * Q₁ * Q₂ * t + Q₂ ^ 2)) * X +
      (-2 * Q₁ ^ 2 * (Q₁ ^ 2 + 3 * Q₁ * Q₂ * t + 2 * Q₂ ^ 2 * t ^ 2 + Q₂ ^ 2)) / (Q₂ ^ 2 *
        (Q₁ ^ 2 + 2 * Q₁ * Q₂ * t + Q₂ ^ 2)) * ((a - 1 - 2 * Q₂ ^ 2 * X) / e) +
      (-2 * Q₁ * (2 * Q₁ * t ^ 2 + Q₁ + 2 * Q₂ * t ^ 3 + 2 * Q₂ * t)) / ((Q₁ ^ 2 + 2 * Q₁
        * Q₂ * t + Q₂ ^ 2)) * ((b - 1 - 2 * Q₁ ^ 2 * X) / e) +
      (4 * Q₁ * (Q₁ + Q₂ * t)) / (Q₂ ^ 2 * (Q₁ ^ 2 + 2 * Q₁ * Q₂ * t + Q₂ ^ 2)) * (1 - Q₁
        ^ 2 * Q₂ ^ 2 * X / e) := by
  unfold ker8
  obtain ⟨S, hSd⟩ : ∃ S, S = Q₁ ^ 2 + 2 * Q₁ * Q₂ * t + Q₂ ^ 2 := ⟨_, rfl⟩
  rw [← hSd] at hS ⊢
  field_simp
  subst hSd
  ring

theorem ker9_eq_four {Q₁ Q₂ t e a b X : ℝ} (h1 : Q₁ ≠ 0) (h2 : Q₂ ≠ 0) (he : e ≠ 0)
    (hS : Q₁ ^ 2 + 2 * Q₁ * Q₂ * t + Q₂ ^ 2 ≠ 0) (_ha : a ^ 2 = 1 + 4 * e / Q₁ ^ 2)
    (_hb : b ^ 2 = 1 + 4 * e / Q₂ ^ 2) :
    ker9 Q₁ Q₂ t e a b X =
      (8 * (Q₁ + Q₂ * t) * (Q₁ * t + Q₂)) / (Q₁ * Q₂) * X +
      (Q₁ ^ 2 + 2 * Q₁ * Q₂ * t + Q₂ ^ 2) / (Q₂ ^ 2) * ((a - 1 - 2 * Q₂ ^ 2 * X) / e) +
      (Q₁ ^ 2 + 2 * Q₁ * Q₂ * t + Q₂ ^ 2) / (Q₁ ^ 2) * ((b - 1 - 2 * Q₁ ^ 2 * X) / e) +
      (-2 * (Q₁ ^ 2 + 2 * Q₁ * Q₂ * t + Q₂ ^ 2)) / (Q₁ ^ 2 * Q₂ ^ 2) * (1 - Q₁ ^ 2 * Q₂ ^
        2 * X / e) := by
  unfold ker9
  obtain ⟨S, hSd⟩ : ∃ S, S = Q₁ ^ 2 + 2 * Q₁ * Q₂ * t + Q₂ ^ 2 := ⟨_, rfl⟩
  rw [← hSd] at hS ⊢
  field_simp
  subst hSd
  ring

theorem ker10_eq_four {Q₁ Q₂ t e a b X : ℝ} (h1 : Q₁ ≠ 0) (h2 : Q₂ ≠ 0) (he : e ≠ 0)
    (hS : Q₁ ^ 2 + 2 * Q₁ * Q₂ * t + Q₂ ^ 2 ≠ 0) (ha : a ^ 2 = 1 + 4 * e / Q₁ ^ 2)
    (hb : b ^ 2 = 1 + 4 * e / Q₂ ^ 2) :
    ker10 Q₁ Q₂ t e a b X =
      (-8 * (t - 1) * (t + 1) * (Q₁ ^ 2 + Q₁ * Q₂ * t + Q₂ ^ 2)) / ((Q₁ ^ 2 + 2 * Q₁ * Q₂
        * t + Q₂ ^ 2)) * X +
      (-(Q₁ * t + Q₂) * (Q₁ ^ 2 + Q₁ * Q₂ * t + Q₂ ^ 2)) / (Q₂ * (Q₁ ^ 2 + 2 * Q₁ * Q₂ * t
        + Q₂ ^ 2)) * ((a - 1 - 2 * Q₂ ^ 2 * X) / e) +
      (-(Q₁ + Q₂ * t) * (Q₁ ^ 2 + Q₁ * Q₂ * t + Q₂ ^ 2)) / (Q₁ * (Q₁ ^ 2 + 2 * Q₁ * Q₂ * t
        + Q₂ ^ 2)) * ((b - 1 - 2 * Q₁ ^ 2 * X) / e) +
      0 * (1 - Q₁ ^ 2 * Q₂ ^ 2 * X / e) := by
  unfold ker10
  obtain ⟨S, hSd⟩ : ∃ S, S = Q₁ ^ 2 + 2 * Q₁ * Q₂ * t + Q₂ ^ 2 := ⟨_, rfl⟩
  rw [← hSd] at hS ⊢
  linear_combination (norm := (field_simp; subst hSd; ring))
    (-Q₁ * t * (Q₁ ^ 2 + Q₁ * Q₂ * t + Q₂ ^ 2)) / (2 * Q₂ * e * S) * ha +
    (-Q₂ * t * (Q₁ ^ 2 + Q₁ * Q₂ * t + Q₂ ^ 2)) / (2 * Q₁ * e * S) * hb

theorem ker11_eq_four {Q₁ Q₂ t e a b X : ℝ} (h1 : Q₁ ≠ 0) (h2 : Q₂ ≠ 0) (he : e ≠ 0)
    (hS : Q₁ ^ 2 + 2 * Q₁ * Q₂ * t + Q₂ ^ 2 ≠ 0) (ha : a ^ 2 = 1 + 4 * e / Q₁ ^ 2)
    (hb : b ^ 2 = 1 + 4 * e / Q₂ ^ 2) :
    ker11 Q₁ Q₂ t e a b X =
      (-8 * (2 * Q₁ * t + Q₂) * (2 * Q₁ ^ 2 + 4 * Q₁ * Q₂ * t + Q₂ ^ 2 * t ^ 2 + Q₂ ^ 2))
        / (Q₂ * (Q₁ ^ 2 + 2 * Q₁ * Q₂ * t + Q₂ ^ 2)) * X +
      (-4 * Q₁ ^ 4 - 14 * Q₁ ^ 3 * Q₂ * t - 12 * Q₁ ^ 2 * Q₂ ^ 2 * t ^ 2 - 4 * Q₁ ^ 2 * Q₂
        ^ 2 - 4 * Q₁ * Q₂ ^ 3 * t ^ 3 - 3 * Q₁ * Q₂ ^ 3 * t - Q₂ ^ 4) / (Q₂ ^ 2 *
        (Q₁ ^ 2 + 2 * Q₁ * Q₂ * t + Q₂ ^ 2)) * ((a - 1 - 2 * Q₂ ^ 2 * X) / e) +
      (-(Q₁ + Q₂ * t) * (4 * Q₁ ^ 2 * t ^ 2 + 4 * Q₁ ^ 2 + 10 * Q₁ * Q₂ * t + 3 * Q₂ ^ 2))
        / (Q₁ * (Q₁ ^ 2 + 2 * Q₁ * Q₂ * t + Q₂ ^ 2)) * ((b - 1 - 2 * Q₁ ^ 2 * X) /
        e) +
      (4 * (Q₁ + Q₂ * t) * (2 * Q₁ ^ 2 + 3 * Q₁ * Q₂ * t + Q₂ ^ 2)) / (Q₁ * Q₂ ^ 2 * (Q₁ ^
        2 + 2 * Q₁ * Q₂ * t + Q₂ ^ 2)) * (1 - Q₁ ^ 2 * Q₂ ^ 2 * X / e) := by
  unfold ker11
  obtain ⟨S, hSd⟩ : ∃ S, S = Q₁ ^ 2 + 2 * Q₁ * Q₂ * t + Q₂ ^ 2 := ⟨_, rfl⟩
  rw [← hSd] at hS ⊢
  linear_combination (norm := (field_simp; subst hSd; ring))
    (-Q₁ * Q₂ * t) / (2 * e * S) * ha +
    (Q₂ ^ 2 * t * (2 * Q₁ * t + Q₂)) / (2 * Q₁ * e * S) * hb

theorem ker12_eq_four {Q₁ Q₂ t e a b X : ℝ} (h1 : Q₁ ≠ 0) (h2 : Q₂ ≠ 0) (he : e ≠ 0)
    (hS : Q₁ ^ 2 + 2 * Q₁ * Q₂ * t + Q₂ ^ 2 ≠ 0) (ha : a ^ 2 = 1 + 4 * e / Q₁ ^ 2)
    (hb : b ^ 2 = 1 + 4 * e / Q₂ ^ 2) :
    ker12 Q₁ Q₂ t e a b X =
      (-4 * (Q₁ - Q₂) * (Q₁ + Q₂) * (t ^ 2 + 1)) / (Q₁ ^ 2 + 2 * Q₁ * Q₂ * t + Q₂ ^ 2) *
        X +
      (-3 * Q₁ ^ 3 * t - 2 * Q₁ ^ 2 * Q₂ * t ^ 2 + 3 * Q₁ ^ 2 * Q₂ - 4 * Q₁ * Q₂ ^ 2 * t ^
        3 + 5 * Q₁ * Q₂ ^ 2 * t + Q₂ ^ 3) / (2 * Q₂ * (Q₁ ^ 2 + 2 * Q₁ * Q₂ * t + Q₂
        ^ 2)) * ((a - 1 - 2 * Q₂ ^ 2 * X) / e) +
      (-Q₁ ^ 3 + 4 * Q₁ ^ 2 * Q₂ * t ^ 3 - 5 * Q₁ ^ 2 * Q₂ * t + 2 * Q₁ * Q₂ ^ 2 * t ^ 2 -
        3 * Q₁ * Q₂ ^ 2 + 3 * Q₂ ^ 3 * t) / (2 * Q₁ * (Q₁ ^ 2 + 2 * Q₁ * Q₂ * t + Q₂
        ^ 2)) * ((b - 1 - 2 * Q₁ ^ 2 * X) / e) +
      (2 * t * (Q₁ - Q₂) * (Q₁ + Q₂)) / (Q₁ * Q₂ * (Q₁ ^ 2 + 2 * Q₁ * Q₂ * t + Q₂ ^ 2)) *
        (1 - Q₁ ^ 2 * Q₂ ^ 2 * X / e) := by
  unfold ker12
  obtain ⟨S, hSd⟩ : ∃ S, S = Q₁ ^ 2 + 2 * Q₁ * Q₂ * t + Q₂ ^ 2 := ⟨_, rfl⟩
  rw [← hSd] at hS ⊢
  linear_combination (norm := (field_simp; subst hSd; ring))
    (Q₁ * t) / (4 * Q₂ * e) * ha +
    (-Q₂ * t) / (4 * Q₁ * e) * hb

/-- Every electron kernel is a combination of four functions, with coefficients free of `m`. -/
theorem kernel_eq_four {Q₁ Q₂ t m : ℝ} (h1 : Q₁ ≠ 0) (h2 : Q₂ ≠ 0) (hm : m ≠ 0)
    (hS : Q₁ ^ 2 + 2 * Q₁ * Q₂ * t + Q₂ ^ 2 ≠ 0) (i : Fin 12) :
    kernel Q₁ Q₂ t m i = coefX Q₁ Q₂ t i * angleTerm Q₁ Q₂ t m + coefA Q₁ Q₂ t i * fourA Q₁ Q₂ t m +
      coefB Q₁ Q₂ t i * fourB Q₁ Q₂ t m + coef0 Q₁ Q₂ t i * four0 Q₁ Q₂ t m := by
  have he : m ^ 2 ≠ 0 := pow_ne_zero 2 hm
  have ha := root_sq (Q := Q₁) (m := m)
  have hb := root_sq (Q := Q₂) (m := m)
  fin_cases i
  · exact ker1_eq_four h1 h2 he hS ha hb
  · exact ker2_eq_four h1 h2 he hS ha hb
  · exact ker3_eq_four h1 h2 he hS ha hb
  · exact ker4_eq_four h1 h2 he hS ha hb
  · exact ker5_eq_four h1 h2 he hS ha hb
  · exact ker6_eq_four h1 h2 he hS ha hb
  · exact ker7_eq_four h1 h2 he hS ha hb
  · exact ker8_eq_four h1 h2 he hS ha hb
  · exact ker9_eq_four h1 h2 he hS ha hb
  · exact ker10_eq_four h1 h2 he hS ha hb
  · exact ker11_eq_four h1 h2 he hS ha hb
  · exact ker12_eq_four h1 h2 he hS ha hb

end QED.TotalProof.Lbl

end
