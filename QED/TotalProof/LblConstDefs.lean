/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.Basic
public import QED.TotalProof.LblMaster

/-!
# The constant of the light-by-light term: definitions

The number `lblLead` is computed in four steps: the common scale of the two momenta, the two
Feynman variables (`closedP, …, closedU`), the sum over the six orderings of the three momenta
(`tot`), the angle (`angW`, `angRest`, `angVal`) and the ratio of the momenta (`lastPrim`).
This file contains the definitions of these functions only; the rational coefficients are generated
by a script from exact computer algebra. All relations between them are separate theorems.
-/

@[expose] public section

open MeasureTheory Set

namespace QED.TotalProof.Lbl

/-! ### Triangle shapes and the massless triangle function -/

/-- The quadratic form `s₁² + s₂² + s₃² - 2 s₁ s₂ - 2 s₁ s₃ - 2 s₂ s₃`. It is negative exactly when
`√s₁, √s₂, √s₃` are the sides of a triangle. -/
noncomputable def triDisc (s₁ s₂ s₃ : ℝ) : ℝ :=
  s₁ ^ 2 + s₂ ^ 2 + s₃ ^ 2 - 2 * s₁ * s₂ - 2 * s₁ * s₃ - 2 * s₂ * s₃

/-- Squares of the sides of a nondegenerate triangle without a right angle. -/
def Shape (s₁ s₂ s₃ : ℝ) : Prop :=
  (0 < s₁ ∧ 0 < s₂ ∧ 0 < s₃) ∧ triDisc s₁ s₂ s₃ < 0 ∧
    s₁ ≠ s₂ + s₃ ∧ s₂ ≠ s₁ + s₃ ∧ s₃ ≠ s₁ + s₂

/-- `s₁ x y + s₂ x z + s₃ y z` with `z = 1 - x - y`: the leading part of `denA`. -/
noncomputable def formA (s₁ s₂ s₃ x y : ℝ) : ℝ :=
  s₁ * (x * y) + s₂ * (x * (1 - x - y)) + s₃ * (y * (1 - x - y))

/-- `s₁ x (1 - x) + s₂ y (1 - y)`: the leading part of `denB`. -/
noncomputable def formB (s₁ s₂ x y : ℝ) : ℝ := s₁ * (x * (1 - x)) + s₂ * (y * (1 - y))

/-- The massless triangle function. -/
noncomputable def triPhi (s₁ s₂ s₃ : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..(1 - x), 1 / formA s₁ s₂ s₃ x y

/-! ### The loop integrands with the common scale of the momenta integrated out

`∫ r in Ioi 0, r ^ k * loop? (r² s₁) (r² s₂) (r² s₃) x y = scale? s₁ s₂ s₃ x y / 2`, with `k = 1`
for `loopP`, `loopQ` and `k = 3` for the others, away from the right-angled shapes. -/

/-- The integrated form of `loopP`. -/
noncomputable def scaleP (s₁ s₂ s₃ x y : ℝ) : ℝ :=
  -16 * (x * (1 - x - y)) / formA s₁ s₃ s₂ x y -
    16 * ((1 - 2 * x) * (1 - 2 * y)) *
      (Real.log (formA s₁ s₃ s₂ x y) - Real.log (formB s₃ s₂ x y)) / (s₁ - s₃ - s₂)

/-- The integrated form of `loopQ`. -/
noncomputable def scaleQ (s₁ s₂ s₃ x y : ℝ) : ℝ :=
  -16 * (s₁ - s₂ + s₃) * (x * y * (1 - 2 * x) * (x + y) * (1 - x - y) ^ 2) /
      formA s₃ s₁ s₂ x y ^ 2 -
    32 * ((1 - x) * x * (x + y) * (1 - x - y)) / formA s₃ s₁ s₂ x y -
    32 * ((1 - 2 * x) * (1 - 2 * y)) *
      (Real.log (formA s₃ s₁ s₂ x y) - Real.log (formB s₁ s₂ x y)) / (s₃ - s₁ - s₂)

/-- The integrated form of `loopR`. -/
noncomputable def scaleR (s₁ s₂ s₃ x y : ℝ) : ℝ :=
  -32 * (x * y ^ 2 * (1 - x - y) * (1 - 2 * x) * (1 - y)) / formA s₁ s₃ s₂ x y ^ 2

/-- The integrated form of `loopS`. -/
noncomputable def scaleS (s₁ s₂ s₃ x y : ℝ) : ℝ :=
  32 * (x * y * (1 - 2 * x) * (1 - 2 * y)) / (formA s₃ s₁ s₂ x y * (s₃ - s₁ - s₂)) -
    32 * ((1 - 2 * x) * (1 - 2 * y)) *
      (Real.log (formA s₃ s₁ s₂ x y) - Real.log (formB s₁ s₂ x y)) / (s₃ - s₁ - s₂) ^ 2

/-- The integrated form of `loopT`. -/
noncomputable def scaleT (s₁ s₂ s₃ x y : ℝ) : ℝ :=
  32 * (x * y * (1 - x - y) *
    ((2 * x - 1) * y ^ 2 + x * y * (2 * x - 3) + x * (1 - x) + y)) / formA s₁ s₃ s₂ x y ^ 2

/-- The integrated form of `loopU`. -/
noncomputable def scaleU (s₁ s₂ s₃ x y : ℝ) : ℝ :=
  -16 * ((1 - x - y) * (1 - 2 * x) * (1 - 2 * y) * (x - y)) *
    (1 / formB s₁ s₂ x y - 1 / formA s₃ s₁ s₂ x y) / (s₃ - s₁ - s₂)

/-- The twelve integrated loop integrands, in the order of `loopInt`. -/
noncomputable def scaleInt (s₁ s₂ s₃ x y : ℝ) : Fin 12 → ℝ :=
  ![scaleP s₁ s₂ s₃ x y, scaleP s₁ s₃ s₂ x y, scaleQ s₁ s₂ s₃ x y, scaleQ s₁ s₃ s₂ x y,
    scaleR s₁ s₂ s₃ x y, scaleR s₃ s₁ s₂ x y, scaleR s₁ s₃ s₂ x y, scaleS s₃ s₂ s₁ x y,
    scaleS s₁ s₂ s₃ x y, scaleT s₁ s₂ s₃ x y, -scaleU s₁ s₃ s₂ x y, scaleU s₁ s₂ s₃ x y]

/-- The twelve integrated loop functions. -/
noncomputable def scaleFun (s₁ s₂ s₃ : ℝ) (i : Fin 12) : ℝ :=
  ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..(1 - x), scaleInt s₁ s₂ s₃ x y i

/-! ### The six closed forms -/

/-- The coefficient of the triangle function in the closed form of `scaleP`. -/
noncomputable def coPPhi (s₁ s₂ s₃ : ℝ) : ℝ :=
  16 * s₁ * s₂ * (s₁ ^ 4 - 4 * s₁ ^ 3 * s₂ + 6 * s₁ ^ 2 * s₂ ^ 2 - 4 * s₁ ^ 2 * s₃ ^ 2 - 4 * s₁ *
    s₂ ^ 3 + 2 * s₁ * s₂ * s₃ ^ 2 + 4 * s₁ * s₃ ^ 3 + s₂ ^ 4 - 4 * s₂ ^ 2 * s₃ ^ 2 + 4 * s₂ * s₃ ^ 3
    - s₃ ^ 4) / (triDisc s₁ s₂ s₃ ^ 3)

/-- The coefficient of `log s₃` in the closed form of `scaleP`. -/
noncomputable def coPLog₃ (s₁ s₂ s₃ : ℝ) : ℝ :=
  8 * (3 * s₁ ^ 5 - 9 * s₁ ^ 4 * s₂ - 11 * s₁ ^ 4 * s₃ + 6 * s₁ ^ 3 * s₂ ^ 2 + 44 * s₁ ^ 3 * s₂ *
    s₃ + 15 * s₁ ^ 3 * s₃ ^ 2 + 6 * s₁ ^ 2 * s₂ ^ 3 - 66 * s₁ ^ 2 * s₂ ^ 2 * s₃ - 33 * s₁ ^ 2 * s₂ *
    s₃ ^ 2 - 9 * s₁ ^ 2 * s₃ ^ 3 - 9 * s₁ * s₂ ^ 4 + 44 * s₁ * s₂ ^ 3 * s₃ - 33 * s₁ * s₂ ^ 2 * s₃ ^
    2 - 4 * s₁ * s₂ * s₃ ^ 3 + 2 * s₁ * s₃ ^ 4 + 3 * s₂ ^ 5 - 11 * s₂ ^ 4 * s₃ + 15 * s₂ ^ 3 * s₃ ^
    2 - 9 * s₂ ^ 2 * s₃ ^ 3 + 2 * s₂ * s₃ ^ 4) / (3 * triDisc s₁ s₂ s₃ ^ 3)

/-- The coefficient of `log s₂` in the closed form of `scaleP`. -/
noncomputable def coPLog₂ (s₁ s₂ s₃ : ℝ) : ℝ :=
  8 * s₂ * (16 * s₁ ^ 4 - 45 * s₁ ^ 3 * s₂ - 34 * s₁ ^ 3 * s₃ + 39 * s₁ ^ 2 * s₂ ^ 2 + 33 * s₁ ^ 2
    * s₂ * s₃ + 18 * s₁ ^ 2 * s₃ ^ 2 - 7 * s₁ * s₂ ^ 3 - 10 * s₁ * s₂ ^ 2 * s₃ + 15 * s₁ * s₂ * s₃ ^
    2 + 2 * s₁ * s₃ ^ 3 - 3 * s₂ ^ 4 + 11 * s₂ ^ 3 * s₃ - 15 * s₂ ^ 2 * s₃ ^ 2 + 9 * s₂ * s₃ ^ 3 - 2
    * s₃ ^ 4) / (3 * triDisc s₁ s₂ s₃ ^ 3)

/-- The coefficient of `log s₁` in the closed form of `scaleP`. -/
noncomputable def coPLog₁ (s₁ s₂ s₃ : ℝ) : ℝ :=
  (-8) * s₁ * (3 * s₁ ^ 4 + 7 * s₁ ^ 3 * s₂ - 11 * s₁ ^ 3 * s₃ - 39 * s₁ ^ 2 * s₂ ^ 2 + 10 * s₁ ^
    2 * s₂ * s₃ + 15 * s₁ ^ 2 * s₃ ^ 2 + 45 * s₁ * s₂ ^ 3 - 33 * s₁ * s₂ ^ 2 * s₃ - 15 * s₁ * s₂ *
    s₃ ^ 2 - 9 * s₁ * s₃ ^ 3 - 16 * s₂ ^ 4 + 34 * s₂ ^ 3 * s₃ - 18 * s₂ ^ 2 * s₃ ^ 2 - 2 * s₂ * s₃ ^
    3 + 2 * s₃ ^ 4) / (3 * triDisc s₁ s₂ s₃ ^ 3)

/-- The constant term in the closed form of `scaleP`. -/
noncomputable def coPOne (s₁ s₂ s₃ : ℝ) : ℝ :=
  4 * (7 * s₁ ^ 3 - 7 * s₁ ^ 2 * s₂ - 19 * s₁ ^ 2 * s₃ - 7 * s₁ * s₂ ^ 2 + 2 * s₁ * s₂ * s₃ + 17 *
    s₁ * s₃ ^ 2 + 7 * s₂ ^ 3 - 19 * s₂ ^ 2 * s₃ + 17 * s₂ * s₃ ^ 2 - 5 * s₃ ^ 3) / (3 * triDisc s₁
    s₂ s₃ ^ 2)

/-- The closed form of the integral of `scaleP` over the triangle. -/
noncomputable def closedP (s₁ s₂ s₃ : ℝ) : ℝ :=
  coPPhi s₁ s₂ s₃ * triPhi s₁ s₃ s₂ + coPLog₁ s₁ s₂ s₃ * Real.log s₁ + coPLog₂ s₁ s₂ s₃ * Real.log
    s₂ + coPLog₃ s₁ s₂ s₃ * Real.log s₃ + coPOne s₁ s₂ s₃

/-- The coefficient of the triangle function in the closed form of `scaleQ`. -/
noncomputable def coQPhi (s₁ s₂ s₃ : ℝ) : ℝ :=
  32 * s₃ * (s₁ ^ 9 + 2 * s₁ ^ 8 * s₂ - 4 * s₁ ^ 8 * s₃ - 25 * s₁ ^ 7 * s₂ ^ 2 + 27 * s₁ ^ 7 * s₂
    * s₃ + 4 * s₁ ^ 7 * s₃ ^ 2 + 53 * s₁ ^ 6 * s₂ ^ 3 + 2 * s₁ ^ 6 * s₂ ^ 2 * s₃ - 85 * s₁ ^ 6 * s₂
    * s₃ ^ 2 + 4 * s₁ ^ 6 * s₃ ^ 3 - 31 * s₁ ^ 5 * s₂ ^ 4 - 187 * s₁ ^ 5 * s₂ ^ 3 * s₃ + 233 * s₁ ^
    5 * s₂ ^ 2 * s₃ ^ 2 + 41 * s₁ ^ 5 * s₂ * s₃ ^ 3 - 10 * s₁ ^ 5 * s₃ ^ 4 - 31 * s₁ ^ 4 * s₂ ^ 5 +
    324 * s₁ ^ 4 * s₂ ^ 4 * s₃ - 152 * s₁ ^ 4 * s₂ ^ 3 * s₃ ^ 2 - 262 * s₁ ^ 4 * s₂ ^ 2 * s₃ ^ 3 +
    77 * s₁ ^ 4 * s₂ * s₃ ^ 4 + 4 * s₁ ^ 4 * s₃ ^ 5 + 53 * s₁ ^ 3 * s₂ ^ 6 - 187 * s₁ ^ 3 * s₂ ^ 5 *
    s₃ - 152 * s₁ ^ 3 * s₂ ^ 4 * s₃ ^ 2 + 442 * s₁ ^ 3 * s₂ ^ 3 * s₃ ^ 3 - 61 * s₁ ^ 3 * s₂ ^ 2 * s₃
    ^ 4 - 75 * s₁ ^ 3 * s₂ * s₃ ^ 5 + 4 * s₁ ^ 3 * s₃ ^ 6 - 25 * s₁ ^ 2 * s₂ ^ 7 + 2 * s₁ ^ 2 * s₂ ^
    6 * s₃ + 233 * s₁ ^ 2 * s₂ ^ 5 * s₃ ^ 2 - 262 * s₁ ^ 2 * s₂ ^ 4 * s₃ ^ 3 - 61 * s₁ ^ 2 * s₂ ^ 3
    * s₃ ^ 4 + 112 * s₁ ^ 2 * s₂ ^ 2 * s₃ ^ 5 + 5 * s₁ ^ 2 * s₂ * s₃ ^ 6 - 4 * s₁ ^ 2 * s₃ ^ 7 + 2 *
    s₁ * s₂ ^ 8 + 27 * s₁ * s₂ ^ 7 * s₃ - 85 * s₁ * s₂ ^ 6 * s₃ ^ 2 + 41 * s₁ * s₂ ^ 5 * s₃ ^ 3 + 77
    * s₁ * s₂ ^ 4 * s₃ ^ 4 - 75 * s₁ * s₂ ^ 3 * s₃ ^ 5 + 5 * s₁ * s₂ ^ 2 * s₃ ^ 6 + 7 * s₁ * s₂ * s₃
    ^ 7 + s₁ * s₃ ^ 8 + s₂ ^ 9 - 4 * s₂ ^ 8 * s₃ + 4 * s₂ ^ 7 * s₃ ^ 2 + 4 * s₂ ^ 6 * s₃ ^ 3 - 10 *
    s₂ ^ 5 * s₃ ^ 4 + 4 * s₂ ^ 4 * s₃ ^ 5 + 4 * s₂ ^ 3 * s₃ ^ 6 - 4 * s₂ ^ 2 * s₃ ^ 7 + s₂ * s₃ ^ 8)
    / (triDisc s₁ s₂ s₃ ^ 5)

/-- The coefficient of `log s₁` in the closed form of `scaleQ`. -/
noncomputable def coQLog₁ (s₁ s₂ s₃ : ℝ) : ℝ :=
  (-16) * (s₁ ^ 9 - 5 * s₁ ^ 8 * s₂ + 26 * s₁ ^ 8 * s₃ + 8 * s₁ ^ 7 * s₂ ^ 2 + 44 * s₁ ^ 7 * s₂ *
    s₃ - 88 * s₁ ^ 7 * s₃ ^ 2 - 481 * s₁ ^ 6 * s₂ ^ 2 * s₃ + 422 * s₁ ^ 6 * s₂ * s₃ ^ 2 + 37 * s₁ ^
    6 * s₃ ^ 3 - 14 * s₁ ^ 5 * s₂ ^ 4 + 840 * s₁ ^ 5 * s₂ ^ 3 * s₃ - 82 * s₁ ^ 5 * s₂ ^ 2 * s₃ ^ 2 -
    936 * s₁ ^ 5 * s₂ * s₃ ^ 3 + 156 * s₁ ^ 5 * s₃ ^ 4 + 14 * s₁ ^ 4 * s₂ ^ 5 - 345 * s₁ ^ 4 * s₂ ^
    4 * s₃ - 1596 * s₁ ^ 4 * s₂ ^ 3 * s₃ ^ 2 + 2326 * s₁ ^ 4 * s₂ ^ 2 * s₃ ^ 3 + 18 * s₁ ^ 4 * s₂ *
    s₃ ^ 4 - 201 * s₁ ^ 4 * s₃ ^ 5 - 396 * s₁ ^ 3 * s₂ ^ 5 * s₃ + 2340 * s₁ ^ 3 * s₂ ^ 4 * s₃ ^ 2 -
    1676 * s₁ ^ 3 * s₂ ^ 3 * s₃ ^ 3 - 1248 * s₁ ^ 3 * s₂ ^ 2 * s₃ ^ 4 + 792 * s₁ ^ 3 * s₂ * s₃ ^ 5 +
    44 * s₁ ^ 3 * s₃ ^ 6 - 8 * s₁ ^ 2 * s₂ ^ 7 + 421 * s₁ ^ 2 * s₂ ^ 6 * s₃ - 1106 * s₁ ^ 2 * s₂ ^ 5
    * s₃ ^ 2 - 171 * s₁ ^ 2 * s₂ ^ 4 * s₃ ^ 3 + 1864 * s₁ ^ 2 * s₂ ^ 3 * s₃ ^ 4 - 805 * s₁ ^ 2 * s₂
    ^ 2 * s₃ ^ 5 - 238 * s₁ ^ 2 * s₂ * s₃ ^ 6 + 43 * s₁ ^ 2 * s₃ ^ 7 + 5 * s₁ * s₂ ^ 8 - 104 * s₁ *
    s₂ ^ 7 * s₃ + 70 * s₁ * s₂ ^ 6 * s₃ ^ 2 + 500 * s₁ * s₂ ^ 5 * s₃ ^ 3 - 812 * s₁ * s₂ ^ 4 * s₃ ^
    4 + 208 * s₁ * s₂ ^ 3 * s₃ ^ 5 + 242 * s₁ * s₂ ^ 2 * s₃ ^ 6 - 92 * s₁ * s₂ * s₃ ^ 7 - 17 * s₁ *
    s₃ ^ 8 - s₂ ^ 9 - 5 * s₂ ^ 8 * s₃ + 40 * s₂ ^ 7 * s₃ ^ 2 - 80 * s₂ ^ 6 * s₃ ^ 3 + 46 * s₂ ^ 5 *
    s₃ ^ 4 + 46 * s₂ ^ 4 * s₃ ^ 5 - 80 * s₂ ^ 3 * s₃ ^ 6 + 40 * s₂ ^ 2 * s₃ ^ 7 - 5 * s₂ * s₃ ^ 8 -
    s₃ ^ 9) / (3 * triDisc s₁ s₂ s₃ ^ 5)

/-- The coefficient of `log s₂` in the closed form of `scaleQ`. -/
noncomputable def coQLog₂ (s₁ s₂ s₃ : ℝ) : ℝ :=
  16 * (s₁ ^ 9 - 5 * s₁ ^ 8 * s₂ + 5 * s₁ ^ 8 * s₃ + 8 * s₁ ^ 7 * s₂ ^ 2 + 104 * s₁ ^ 7 * s₂ * s₃
    - 40 * s₁ ^ 7 * s₃ ^ 2 - 421 * s₁ ^ 6 * s₂ ^ 2 * s₃ - 70 * s₁ ^ 6 * s₂ * s₃ ^ 2 + 80 * s₁ ^ 6 *
    s₃ ^ 3 - 14 * s₁ ^ 5 * s₂ ^ 4 + 396 * s₁ ^ 5 * s₂ ^ 3 * s₃ + 1106 * s₁ ^ 5 * s₂ ^ 2 * s₃ ^ 2 -
    500 * s₁ ^ 5 * s₂ * s₃ ^ 3 - 46 * s₁ ^ 5 * s₃ ^ 4 + 14 * s₁ ^ 4 * s₂ ^ 5 + 345 * s₁ ^ 4 * s₂ ^ 4
    * s₃ - 2340 * s₁ ^ 4 * s₂ ^ 3 * s₃ ^ 2 + 171 * s₁ ^ 4 * s₂ ^ 2 * s₃ ^ 3 + 812 * s₁ ^ 4 * s₂ * s₃
    ^ 4 - 46 * s₁ ^ 4 * s₃ ^ 5 - 840 * s₁ ^ 3 * s₂ ^ 5 * s₃ + 1596 * s₁ ^ 3 * s₂ ^ 4 * s₃ ^ 2 + 1676
    * s₁ ^ 3 * s₂ ^ 3 * s₃ ^ 3 - 1864 * s₁ ^ 3 * s₂ ^ 2 * s₃ ^ 4 - 208 * s₁ ^ 3 * s₂ * s₃ ^ 5 + 80 *
    s₁ ^ 3 * s₃ ^ 6 - 8 * s₁ ^ 2 * s₂ ^ 7 + 481 * s₁ ^ 2 * s₂ ^ 6 * s₃ + 82 * s₁ ^ 2 * s₂ ^ 5 * s₃ ^
    2 - 2326 * s₁ ^ 2 * s₂ ^ 4 * s₃ ^ 3 + 1248 * s₁ ^ 2 * s₂ ^ 3 * s₃ ^ 4 + 805 * s₁ ^ 2 * s₂ ^ 2 *
    s₃ ^ 5 - 242 * s₁ ^ 2 * s₂ * s₃ ^ 6 - 40 * s₁ ^ 2 * s₃ ^ 7 + 5 * s₁ * s₂ ^ 8 - 44 * s₁ * s₂ ^ 7
    * s₃ - 422 * s₁ * s₂ ^ 6 * s₃ ^ 2 + 936 * s₁ * s₂ ^ 5 * s₃ ^ 3 - 18 * s₁ * s₂ ^ 4 * s₃ ^ 4 - 792
    * s₁ * s₂ ^ 3 * s₃ ^ 5 + 238 * s₁ * s₂ ^ 2 * s₃ ^ 6 + 92 * s₁ * s₂ * s₃ ^ 7 + 5 * s₁ * s₃ ^ 8 -
    s₂ ^ 9 - 26 * s₂ ^ 8 * s₃ + 88 * s₂ ^ 7 * s₃ ^ 2 - 37 * s₂ ^ 6 * s₃ ^ 3 - 156 * s₂ ^ 5 * s₃ ^ 4
    + 201 * s₂ ^ 4 * s₃ ^ 5 - 44 * s₂ ^ 3 * s₃ ^ 6 - 43 * s₂ ^ 2 * s₃ ^ 7 + 17 * s₂ * s₃ ^ 8 + s₃ ^
    9) / (3 * triDisc s₁ s₂ s₃ ^ 5)

/-- The coefficient of `log s₃` in the closed form of `scaleQ`. -/
noncomputable def coQLog₃ (s₁ s₂ s₃ : ℝ) : ℝ :=
  16 * s₃ * (21 * s₁ ^ 8 - 60 * s₁ ^ 7 * s₂ - 48 * s₁ ^ 7 * s₃ - 60 * s₁ ^ 6 * s₂ ^ 2 + 492 * s₁ ^
    6 * s₂ * s₃ - 43 * s₁ ^ 6 * s₃ ^ 2 + 444 * s₁ ^ 5 * s₂ ^ 3 - 1188 * s₁ ^ 5 * s₂ ^ 2 * s₃ - 436 *
    s₁ ^ 5 * s₂ * s₃ ^ 2 + 202 * s₁ ^ 5 * s₃ ^ 3 - 690 * s₁ ^ 4 * s₂ ^ 4 + 744 * s₁ ^ 4 * s₂ ^ 3 *
    s₃ + 2155 * s₁ ^ 4 * s₂ ^ 2 * s₃ ^ 2 - 794 * s₁ ^ 4 * s₂ * s₃ ^ 3 - 155 * s₁ ^ 4 * s₃ ^ 4 + 444
    * s₁ ^ 3 * s₂ ^ 5 + 744 * s₁ ^ 3 * s₂ ^ 4 * s₃ - 3352 * s₁ ^ 3 * s₂ ^ 3 * s₃ ^ 2 + 616 * s₁ ^ 3
    * s₂ ^ 2 * s₃ ^ 3 + 1000 * s₁ ^ 3 * s₂ * s₃ ^ 4 - 36 * s₁ ^ 3 * s₃ ^ 5 - 60 * s₁ ^ 2 * s₂ ^ 6 -
    1188 * s₁ ^ 2 * s₂ ^ 5 * s₃ + 2155 * s₁ ^ 2 * s₂ ^ 4 * s₃ ^ 2 + 616 * s₁ ^ 2 * s₂ ^ 3 * s₃ ^ 3 -
    1610 * s₁ ^ 2 * s₂ ^ 2 * s₃ ^ 4 + 4 * s₁ ^ 2 * s₂ * s₃ ^ 5 + 83 * s₁ ^ 2 * s₃ ^ 6 - 60 * s₁ * s₂
    ^ 7 + 492 * s₁ * s₂ ^ 6 * s₃ - 436 * s₁ * s₂ ^ 5 * s₃ ^ 2 - 794 * s₁ * s₂ ^ 4 * s₃ ^ 3 + 1000 *
    s₁ * s₂ ^ 3 * s₃ ^ 4 + 4 * s₁ * s₂ ^ 2 * s₃ ^ 5 - 184 * s₁ * s₂ * s₃ ^ 6 - 22 * s₁ * s₃ ^ 7 + 21
    * s₂ ^ 8 - 48 * s₂ ^ 7 * s₃ - 43 * s₂ ^ 6 * s₃ ^ 2 + 202 * s₂ ^ 5 * s₃ ^ 3 - 155 * s₂ ^ 4 * s₃ ^
    4 - 36 * s₂ ^ 3 * s₃ ^ 5 + 83 * s₂ ^ 2 * s₃ ^ 6 - 22 * s₂ * s₃ ^ 7 - 2 * s₃ ^ 8) / (3 * triDisc
    s₁ s₂ s₃ ^ 5)

/-- The constant term in the closed form of `scaleQ`. -/
noncomputable def coQOne (s₁ s₂ s₃ : ℝ) : ℝ :=
  8 * (4 * s₁ ^ 7 - 20 * s₁ ^ 6 * s₂ + 43 * s₁ ^ 6 * s₃ + 36 * s₁ ^ 5 * s₂ ^ 2 + 10 * s₁ ^ 5 * s₂
    * s₃ - 156 * s₁ ^ 5 * s₃ ^ 2 - 20 * s₁ ^ 4 * s₂ ^ 3 - 427 * s₁ ^ 4 * s₂ ^ 2 * s₃ + 492 * s₁ ^ 4
    * s₂ * s₃ ^ 2 + 123 * s₁ ^ 4 * s₃ ^ 3 - 20 * s₁ ^ 3 * s₂ ^ 4 + 748 * s₁ ^ 3 * s₂ ^ 3 * s₃ - 336
    * s₁ ^ 3 * s₂ ^ 2 * s₃ ^ 2 - 644 * s₁ ^ 3 * s₂ * s₃ ^ 3 + 68 * s₁ ^ 3 * s₃ ^ 4 + 36 * s₁ ^ 2 *
    s₂ ^ 5 - 427 * s₁ ^ 2 * s₂ ^ 4 * s₃ - 336 * s₁ ^ 2 * s₂ ^ 3 * s₃ ^ 2 + 1090 * s₁ ^ 2 * s₂ ^ 2 *
    s₃ ^ 3 - 108 * s₁ ^ 2 * s₂ * s₃ ^ 4 - 111 * s₁ ^ 2 * s₃ ^ 5 - 20 * s₁ * s₂ ^ 6 + 10 * s₁ * s₂ ^
    5 * s₃ + 492 * s₁ * s₂ ^ 4 * s₃ ^ 2 - 644 * s₁ * s₂ ^ 3 * s₃ ^ 3 - 108 * s₁ * s₂ ^ 2 * s₃ ^ 4 +
    250 * s₁ * s₂ * s₃ ^ 5 + 20 * s₁ * s₃ ^ 6 + 4 * s₂ ^ 7 + 43 * s₂ ^ 6 * s₃ - 156 * s₂ ^ 5 * s₃ ^
    2 + 123 * s₂ ^ 4 * s₃ ^ 3 + 68 * s₂ ^ 3 * s₃ ^ 4 - 111 * s₂ ^ 2 * s₃ ^ 5 + 20 * s₂ * s₃ ^ 6 + 9
    * s₃ ^ 7) / (3 * triDisc s₁ s₂ s₃ ^ 4)

/-- The closed form of the integral of `scaleQ` over the triangle. -/
noncomputable def closedQ (s₁ s₂ s₃ : ℝ) : ℝ :=
  coQPhi s₁ s₂ s₃ * triPhi s₃ s₁ s₂ + coQLog₁ s₁ s₂ s₃ * Real.log s₁ + coQLog₂ s₁ s₂ s₃ * Real.log
    s₂ + coQLog₃ s₁ s₂ s₃ * Real.log s₃ + coQOne s₁ s₂ s₃

/-- The coefficient of the triangle function in the closed form of `scaleR`. -/
noncomputable def coRPhi (s₁ s₂ s₃ : ℝ) : ℝ :=
  64 * s₃ * (s₁ ^ 8 + 4 * s₁ ^ 7 * s₂ - 5 * s₁ ^ 7 * s₃ - 26 * s₁ ^ 6 * s₂ ^ 2 + 13 * s₁ ^ 6 * s₂
    * s₃ + 9 * s₁ ^ 6 * s₃ ^ 2 + 36 * s₁ ^ 5 * s₂ ^ 3 + 63 * s₁ ^ 5 * s₂ ^ 2 * s₃ - 80 * s₁ ^ 5 * s₂
    * s₃ ^ 2 - 5 * s₁ ^ 5 * s₃ ^ 3 - 195 * s₁ ^ 4 * s₂ ^ 3 * s₃ + 55 * s₁ ^ 4 * s₂ ^ 2 * s₃ ^ 2 +
    111 * s₁ ^ 4 * s₂ * s₃ ^ 3 - 5 * s₁ ^ 4 * s₃ ^ 4 - 36 * s₁ ^ 3 * s₂ ^ 5 + 150 * s₁ ^ 3 * s₂ ^ 4
    * s₃ + 136 * s₁ ^ 3 * s₂ ^ 3 * s₃ ^ 2 - 185 * s₁ ^ 3 * s₂ ^ 2 * s₃ ^ 3 - 44 * s₁ ^ 3 * s₂ * s₃ ^
    4 + 9 * s₁ ^ 3 * s₃ ^ 5 + 26 * s₁ ^ 2 * s₂ ^ 6 - 188 * s₁ ^ 2 * s₂ ^ 4 * s₃ ^ 2 + 99 * s₁ ^ 2 *
    s₂ ^ 3 * s₃ ^ 3 + 81 * s₁ ^ 2 * s₂ ^ 2 * s₃ ^ 4 - 13 * s₁ ^ 2 * s₂ * s₃ ^ 5 - 5 * s₁ ^ 2 * s₃ ^
    6 - 4 * s₁ * s₂ ^ 7 - 28 * s₁ * s₂ ^ 6 * s₃ + 64 * s₁ * s₂ ^ 5 * s₃ ^ 2 + 5 * s₁ * s₂ ^ 4 * s₃ ^
    3 - 60 * s₁ * s₂ ^ 3 * s₃ ^ 4 + 14 * s₁ * s₂ ^ 2 * s₃ ^ 5 + 8 * s₁ * s₂ * s₃ ^ 6 + s₁ * s₃ ^ 7 -
    s₂ ^ 8 + 2 * s₂ ^ 7 * s₃ + 4 * s₂ ^ 6 * s₃ ^ 2 - 15 * s₂ ^ 5 * s₃ ^ 3 + 15 * s₂ ^ 4 * s₃ ^ 4 - 4
    * s₂ ^ 3 * s₃ ^ 5 - 2 * s₂ ^ 2 * s₃ ^ 6 + s₂ * s₃ ^ 7) / (triDisc s₁ s₂ s₃ ^ 5)

/-- The coefficient of `log s₃` in the closed form of `scaleR`. -/
noncomputable def coRLog₃ (s₁ s₂ s₃ : ℝ) : ℝ :=
  16 * s₃ * (44 * s₁ ^ 7 - 68 * s₁ ^ 6 * s₂ - 155 * s₁ ^ 6 * s₃ - 276 * s₁ ^ 5 * s₂ ^ 2 + 902 * s₁
    ^ 5 * s₂ * s₃ + 118 * s₁ ^ 5 * s₃ ^ 2 + 860 * s₁ ^ 4 * s₂ ^ 3 - 1015 * s₁ ^ 4 * s₂ ^ 2 * s₃ -
    1786 * s₁ ^ 4 * s₂ * s₃ ^ 2 + 195 * s₁ ^ 4 * s₃ ^ 3 - 860 * s₁ ^ 3 * s₂ ^ 4 - 840 * s₁ ^ 3 * s₂
    ^ 3 * s₃ + 3536 * s₁ ^ 3 * s₂ ^ 2 * s₃ ^ 2 + 688 * s₁ ^ 3 * s₂ * s₃ ^ 3 - 400 * s₁ ^ 3 * s₃ ^ 4
    + 276 * s₁ ^ 2 * s₂ ^ 5 + 1915 * s₁ ^ 2 * s₂ ^ 4 * s₃ - 2272 * s₁ ^ 2 * s₂ ^ 3 * s₃ ^ 2 - 1846 *
    s₁ ^ 2 * s₂ ^ 2 * s₃ ^ 3 + 652 * s₁ ^ 2 * s₂ * s₃ ^ 4 + 251 * s₁ ^ 2 * s₃ ^ 5 + 68 * s₁ * s₂ ^ 6
    - 830 * s₁ * s₂ ^ 5 * s₃ + 130 * s₁ * s₂ ^ 4 * s₃ ^ 2 + 1532 * s₁ * s₂ ^ 3 * s₃ ^ 3 - 524 * s₁ *
    s₂ ^ 2 * s₃ ^ 4 - 326 * s₁ * s₂ * s₃ ^ 5 - 50 * s₁ * s₃ ^ 6 - 44 * s₂ ^ 7 + 23 * s₂ ^ 6 * s₃ +
    274 * s₂ ^ 5 * s₃ ^ 2 - 449 * s₂ ^ 4 * s₃ ^ 3 + 136 * s₂ ^ 3 * s₃ ^ 4 + 125 * s₂ ^ 2 * s₃ ^ 5 -
    62 * s₂ * s₃ ^ 6 - 3 * s₃ ^ 7) / (3 * triDisc s₁ s₂ s₃ ^ 5)

/-- The coefficient of `log s₂` in the closed form of `scaleR`. -/
noncomputable def coRLog₂ (s₁ s₂ s₃ : ℝ) : ℝ :=
  16 * (2 * s₁ ^ 8 - 6 * s₁ ^ 7 * s₂ + 8 * s₁ ^ 7 * s₃ - 5 * s₁ ^ 6 * s₂ ^ 2 + 230 * s₁ ^ 6 * s₂ *
    s₃ - 88 * s₁ ^ 6 * s₃ ^ 2 + 44 * s₁ ^ 5 * s₂ ^ 3 - 602 * s₁ ^ 5 * s₂ ^ 2 * s₃ - 546 * s₁ ^ 5 *
    s₂ * s₃ ^ 2 + 248 * s₁ ^ 5 * s₃ ^ 3 - 75 * s₁ ^ 4 * s₂ ^ 4 + 16 * s₁ ^ 4 * s₂ ^ 3 * s₃ + 2451 *
    s₁ ^ 4 * s₂ ^ 2 * s₃ ^ 2 + 42 * s₁ ^ 4 * s₂ * s₃ ^ 3 - 340 * s₁ ^ 4 * s₃ ^ 4 + 58 * s₁ ^ 3 * s₂
    ^ 5 + 1076 * s₁ ^ 3 * s₂ ^ 4 * s₃ - 2248 * s₁ ^ 3 * s₂ ^ 3 * s₃ ^ 2 - 2520 * s₁ ^ 3 * s₂ ^ 2 *
    s₃ ^ 3 + 902 * s₁ ^ 3 * s₂ * s₃ ^ 4 + 248 * s₁ ^ 3 * s₃ ^ 5 - 19 * s₁ ^ 2 * s₂ ^ 6 - 922 * s₁ ^
    2 * s₂ ^ 5 * s₃ - 362 * s₁ ^ 2 * s₂ ^ 4 * s₃ ^ 2 + 3136 * s₁ ^ 2 * s₂ ^ 3 * s₃ ^ 3 + 101 * s₁ ^
    2 * s₂ ^ 2 * s₃ ^ 4 - 822 * s₁ ^ 2 * s₂ * s₃ ^ 5 - 88 * s₁ ^ 2 * s₃ ^ 6 + 126 * s₁ * s₂ ^ 6 * s₃
    + 922 * s₁ * s₂ ^ 5 * s₃ ^ 2 - 1280 * s₁ * s₂ ^ 4 * s₃ ^ 3 - 532 * s₁ * s₂ ^ 3 * s₃ ^ 4 + 594 *
    s₁ * s₂ ^ 2 * s₃ ^ 5 + 162 * s₁ * s₂ * s₃ ^ 6 + 8 * s₁ * s₃ ^ 7 + s₂ ^ 8 + 68 * s₂ ^ 7 * s₃ -
    129 * s₂ ^ 6 * s₃ ^ 2 - 138 * s₂ ^ 5 * s₃ ^ 3 + 449 * s₂ ^ 4 * s₃ ^ 4 - 272 * s₂ ^ 3 * s₃ ^ 5 -
    19 * s₂ ^ 2 * s₃ ^ 6 + 38 * s₂ * s₃ ^ 7 + 2 * s₃ ^ 8) / (3 * triDisc s₁ s₂ s₃ ^ 5)

/-- The coefficient of `log s₁` in the closed form of `scaleR`. -/
noncomputable def coRLog₁ (s₁ s₂ s₃ : ℝ) : ℝ :=
  (-16) * (2 * s₁ ^ 8 - 6 * s₁ ^ 7 * s₂ + 52 * s₁ ^ 7 * s₃ - 5 * s₁ ^ 6 * s₂ ^ 2 + 162 * s₁ ^ 6 *
    s₂ * s₃ - 243 * s₁ ^ 6 * s₃ ^ 2 + 44 * s₁ ^ 5 * s₂ ^ 3 - 878 * s₁ ^ 5 * s₂ ^ 2 * s₃ + 356 * s₁ ^
    5 * s₂ * s₃ ^ 2 + 366 * s₁ ^ 5 * s₃ ^ 3 - 75 * s₁ ^ 4 * s₂ ^ 4 + 876 * s₁ ^ 4 * s₂ ^ 3 * s₃ +
    1436 * s₁ ^ 4 * s₂ ^ 2 * s₃ ^ 2 - 1744 * s₁ ^ 4 * s₂ * s₃ ^ 3 - 145 * s₁ ^ 4 * s₃ ^ 4 + 58 * s₁
    ^ 3 * s₂ ^ 5 + 216 * s₁ ^ 3 * s₂ ^ 4 * s₃ - 3088 * s₁ ^ 3 * s₂ ^ 3 * s₃ ^ 2 + 1016 * s₁ ^ 3 * s₂
    ^ 2 * s₃ ^ 3 + 1590 * s₁ ^ 3 * s₂ * s₃ ^ 4 - 152 * s₁ ^ 3 * s₃ ^ 5 - 19 * s₁ ^ 2 * s₂ ^ 6 - 646
    * s₁ ^ 2 * s₂ ^ 5 * s₃ + 1553 * s₁ ^ 2 * s₂ ^ 4 * s₃ ^ 2 + 864 * s₁ ^ 2 * s₂ ^ 3 * s₃ ^ 3 - 1745
    * s₁ ^ 2 * s₂ ^ 2 * s₃ ^ 4 - 170 * s₁ ^ 2 * s₂ * s₃ ^ 5 + 163 * s₁ ^ 2 * s₃ ^ 6 + 194 * s₁ * s₂
    ^ 6 * s₃ + 92 * s₁ * s₂ ^ 5 * s₃ ^ 2 - 1150 * s₁ * s₂ ^ 4 * s₃ ^ 3 + 1000 * s₁ * s₂ ^ 3 * s₃ ^ 4
    + 70 * s₁ * s₂ ^ 2 * s₃ ^ 5 - 164 * s₁ * s₂ * s₃ ^ 6 - 42 * s₁ * s₃ ^ 7 + s₂ ^ 8 + 24 * s₂ ^ 7 *
    s₃ - 106 * s₂ ^ 6 * s₃ ^ 2 + 136 * s₂ ^ 5 * s₃ ^ 3 - 136 * s₂ ^ 3 * s₃ ^ 5 + 106 * s₂ ^ 2 * s₃ ^
    6 - 24 * s₂ * s₃ ^ 7 - s₃ ^ 8) / (3 * triDisc s₁ s₂ s₃ ^ 5)

/-- The constant term in the closed form of `scaleR`. -/
noncomputable def coROne (s₁ s₂ s₃ : ℝ) : ℝ :=
  8 * (11 * s₁ ^ 6 - 48 * s₁ ^ 5 * s₂ + 56 * s₁ ^ 5 * s₃ + 75 * s₁ ^ 4 * s₂ ^ 2 + 236 * s₁ ^ 4 *
    s₂ * s₃ - 317 * s₁ ^ 4 * s₃ ^ 2 - 40 * s₁ ^ 3 * s₂ ^ 3 - 920 * s₁ ^ 3 * s₂ ^ 2 * s₃ + 204 * s₁ ^
    3 * s₂ * s₃ ^ 2 + 488 * s₁ ^ 3 * s₃ ^ 3 - 15 * s₁ ^ 2 * s₂ ^ 4 + 784 * s₁ ^ 2 * s₂ ^ 3 * s₃ +
    714 * s₁ ^ 2 * s₂ ^ 2 * s₃ ^ 2 - 836 * s₁ ^ 2 * s₂ * s₃ ^ 3 - 287 * s₁ ^ 2 * s₃ ^ 4 + 24 * s₁ *
    s₂ ^ 5 - 32 * s₁ * s₂ ^ 4 * s₃ - 876 * s₁ * s₂ ^ 3 * s₃ ^ 2 + 496 * s₁ * s₂ ^ 2 * s₃ ^ 3 + 356 *
    s₁ * s₂ * s₃ ^ 4 + 32 * s₁ * s₃ ^ 5 - 7 * s₂ ^ 6 - 124 * s₂ ^ 5 * s₃ + 275 * s₂ ^ 4 * s₃ ^ 2 -
    28 * s₂ ^ 3 * s₃ ^ 3 - 221 * s₂ ^ 2 * s₃ ^ 4 + 88 * s₂ * s₃ ^ 5 + 17 * s₃ ^ 6) / (3 * triDisc s₁
    s₂ s₃ ^ 4)

/-- The closed form of the integral of `scaleR` over the triangle. -/
noncomputable def closedR (s₁ s₂ s₃ : ℝ) : ℝ :=
  coRPhi s₁ s₂ s₃ * triPhi s₁ s₃ s₂ + coRLog₁ s₁ s₂ s₃ * Real.log s₁ + coRLog₂ s₁ s₂ s₃ * Real.log
    s₂ + coRLog₃ s₁ s₂ s₃ * Real.log s₃ + coROne s₁ s₂ s₃

/-- The coefficient of the triangle function in the closed form of `scaleS`. -/
noncomputable def coSPhi (s₁ s₂ s₃ : ℝ) : ℝ :=
  (-32) * s₁ * s₂ * (s₁ ^ 5 - 3 * s₁ ^ 4 * s₂ + 3 * s₁ ^ 4 * s₃ + 2 * s₁ ^ 3 * s₂ ^ 2 + 12 * s₁ ^
    3 * s₂ * s₃ - 12 * s₁ ^ 3 * s₃ ^ 2 + 2 * s₁ ^ 2 * s₂ ^ 3 - 30 * s₁ ^ 2 * s₂ ^ 2 * s₃ + 18 * s₁ ^
    2 * s₂ * s₃ ^ 2 + 8 * s₁ ^ 2 * s₃ ^ 3 - 3 * s₁ * s₂ ^ 4 + 12 * s₁ * s₂ ^ 3 * s₃ + 18 * s₁ * s₂ ^
    2 * s₃ ^ 2 - 30 * s₁ * s₂ * s₃ ^ 3 + 3 * s₁ * s₃ ^ 4 + s₂ ^ 5 + 3 * s₂ ^ 4 * s₃ - 12 * s₂ ^ 3 *
    s₃ ^ 2 + 8 * s₂ ^ 2 * s₃ ^ 3 + 3 * s₂ * s₃ ^ 4 - 3 * s₃ ^ 5) / (triDisc s₁ s₂ s₃ ^ 4)

/-- The coefficient of `log s₁` in the closed form of `scaleS`. -/
noncomputable def coSLog₁ (s₁ s₂ s₃ : ℝ) : ℝ :=
  16 * s₁ * (s₁ ^ 5 + 26 * s₁ ^ 4 * s₂ - 2 * s₁ ^ 4 * s₃ - 64 * s₁ ^ 3 * s₂ ^ 2 + 56 * s₁ ^ 3 * s₂
    * s₃ - 2 * s₁ ^ 3 * s₃ ^ 2 + 26 * s₁ ^ 2 * s₂ ^ 3 + 136 * s₁ ^ 2 * s₂ ^ 2 * s₃ - 158 * s₁ ^ 2 *
    s₂ * s₃ ^ 2 + 8 * s₁ ^ 2 * s₃ ^ 3 + 31 * s₁ * s₂ ^ 4 - 212 * s₁ * s₂ ^ 3 * s₃ + 144 * s₁ * s₂ ^
    2 * s₃ ^ 2 + 44 * s₁ * s₂ * s₃ ^ 3 - 7 * s₁ * s₃ ^ 4 - 20 * s₂ ^ 5 + 22 * s₂ ^ 4 * s₃ + 52 * s₂
    ^ 3 * s₃ ^ 2 - 88 * s₂ ^ 2 * s₃ ^ 3 + 32 * s₂ * s₃ ^ 4 + 2 * s₃ ^ 5) / (3 * triDisc s₁ s₂ s₃ ^
    4)

/-- The coefficient of `log s₂` in the closed form of `scaleS`. -/
noncomputable def coSLog₂ (s₁ s₂ s₃ : ℝ) : ℝ :=
  (-16) * s₂ * (20 * s₁ ^ 5 - 31 * s₁ ^ 4 * s₂ - 22 * s₁ ^ 4 * s₃ - 26 * s₁ ^ 3 * s₂ ^ 2 + 212 *
    s₁ ^ 3 * s₂ * s₃ - 52 * s₁ ^ 3 * s₃ ^ 2 + 64 * s₁ ^ 2 * s₂ ^ 3 - 136 * s₁ ^ 2 * s₂ ^ 2 * s₃ -
    144 * s₁ ^ 2 * s₂ * s₃ ^ 2 + 88 * s₁ ^ 2 * s₃ ^ 3 - 26 * s₁ * s₂ ^ 4 - 56 * s₁ * s₂ ^ 3 * s₃ +
    158 * s₁ * s₂ ^ 2 * s₃ ^ 2 - 44 * s₁ * s₂ * s₃ ^ 3 - 32 * s₁ * s₃ ^ 4 - s₂ ^ 5 + 2 * s₂ ^ 4 * s₃
    + 2 * s₂ ^ 3 * s₃ ^ 2 - 8 * s₂ ^ 2 * s₃ ^ 3 + 7 * s₂ * s₃ ^ 4 - 2 * s₃ ^ 5) / (3 * triDisc s₁ s₂
    s₃ ^ 4)

/-- The coefficient of `log s₃` in the closed form of `scaleS`. -/
noncomputable def coSLog₃ (s₁ s₂ s₃ : ℝ) : ℝ :=
  (-16) * (s₁ ^ 6 + 6 * s₁ ^ 5 * s₂ - 2 * s₁ ^ 5 * s₃ - 33 * s₁ ^ 4 * s₂ ^ 2 + 78 * s₁ ^ 4 * s₂ *
    s₃ - 2 * s₁ ^ 4 * s₃ ^ 2 + 52 * s₁ ^ 3 * s₂ ^ 3 - 76 * s₁ ^ 3 * s₂ ^ 2 * s₃ - 106 * s₁ ^ 3 * s₂
    * s₃ ^ 2 + 8 * s₁ ^ 3 * s₃ ^ 3 - 33 * s₁ ^ 2 * s₂ ^ 4 - 76 * s₁ ^ 2 * s₂ ^ 3 * s₃ + 288 * s₁ ^ 2
    * s₂ ^ 2 * s₃ ^ 2 - 44 * s₁ ^ 2 * s₂ * s₃ ^ 3 - 7 * s₁ ^ 2 * s₃ ^ 4 + 6 * s₁ * s₂ ^ 5 + 78 * s₁
    * s₂ ^ 4 * s₃ - 106 * s₁ * s₂ ^ 3 * s₃ ^ 2 - 44 * s₁ * s₂ ^ 2 * s₃ ^ 3 + 64 * s₁ * s₂ * s₃ ^ 4 +
    2 * s₁ * s₃ ^ 5 + s₂ ^ 6 - 2 * s₂ ^ 5 * s₃ - 2 * s₂ ^ 4 * s₃ ^ 2 + 8 * s₂ ^ 3 * s₃ ^ 3 - 7 * s₂
    ^ 2 * s₃ ^ 4 + 2 * s₂ * s₃ ^ 5) / (3 * triDisc s₁ s₂ s₃ ^ 4)

/-- The constant term in the closed form of `scaleS`. -/
noncomputable def coSOne (s₁ s₂ s₃ : ℝ) : ℝ :=
  (-8) * (5 * s₁ ^ 4 + 32 * s₁ ^ 3 * s₂ - 14 * s₁ ^ 3 * s₃ - 74 * s₁ ^ 2 * s₂ ^ 2 + 50 * s₁ ^ 2 *
    s₂ * s₃ + 12 * s₁ ^ 2 * s₃ ^ 2 + 32 * s₁ * s₂ ^ 3 + 50 * s₁ * s₂ ^ 2 * s₃ - 80 * s₁ * s₂ * s₃ ^
    2 - 2 * s₁ * s₃ ^ 3 + 5 * s₂ ^ 4 - 14 * s₂ ^ 3 * s₃ + 12 * s₂ ^ 2 * s₃ ^ 2 - 2 * s₂ * s₃ ^ 3 -
    s₃ ^ 4) / (3 * triDisc s₁ s₂ s₃ ^ 3)

/-- The closed form of the integral of `scaleS` over the triangle. -/
noncomputable def closedS (s₁ s₂ s₃ : ℝ) : ℝ :=
  coSPhi s₁ s₂ s₃ * triPhi s₃ s₁ s₂ + coSLog₁ s₁ s₂ s₃ * Real.log s₁ + coSLog₂ s₁ s₂ s₃ * Real.log
    s₂ + coSLog₃ s₁ s₂ s₃ * Real.log s₃ + coSOne s₁ s₂ s₃

/-- The coefficient of the triangle function in the closed form of `scaleT`. -/
noncomputable def coTPhi (s₁ s₂ s₃ : ℝ) : ℝ :=
  (-64) * (s₁ ^ 8 * s₂ + s₁ ^ 8 * s₃ - 5 * s₁ ^ 7 * s₂ ^ 2 + 5 * s₁ ^ 7 * s₂ * s₃ - 5 * s₁ ^ 7 *
    s₃ ^ 2 + 9 * s₁ ^ 6 * s₂ ^ 3 - 4 * s₁ ^ 6 * s₂ ^ 2 * s₃ - 4 * s₁ ^ 6 * s₂ * s₃ ^ 2 + 9 * s₁ ^ 6
    * s₃ ^ 3 - 5 * s₁ ^ 5 * s₂ ^ 4 - 45 * s₁ ^ 5 * s₂ ^ 3 * s₃ + 90 * s₁ ^ 5 * s₂ ^ 2 * s₃ ^ 2 - 45
    * s₁ ^ 5 * s₂ * s₃ ^ 3 - 5 * s₁ ^ 5 * s₃ ^ 4 - 5 * s₁ ^ 4 * s₂ ^ 5 + 86 * s₁ ^ 4 * s₂ ^ 4 * s₃ -
    81 * s₁ ^ 4 * s₂ ^ 3 * s₃ ^ 2 - 81 * s₁ ^ 4 * s₂ ^ 2 * s₃ ^ 3 + 86 * s₁ ^ 4 * s₂ * s₃ ^ 4 - 5 *
    s₁ ^ 4 * s₃ ^ 5 + 9 * s₁ ^ 3 * s₂ ^ 6 - 45 * s₁ ^ 3 * s₂ ^ 5 * s₃ - 81 * s₁ ^ 3 * s₂ ^ 4 * s₃ ^
    2 + 246 * s₁ ^ 3 * s₂ ^ 3 * s₃ ^ 3 - 81 * s₁ ^ 3 * s₂ ^ 2 * s₃ ^ 4 - 45 * s₁ ^ 3 * s₂ * s₃ ^ 5 +
    9 * s₁ ^ 3 * s₃ ^ 6 - 5 * s₁ ^ 2 * s₂ ^ 7 - 4 * s₁ ^ 2 * s₂ ^ 6 * s₃ + 90 * s₁ ^ 2 * s₂ ^ 5 * s₃
    ^ 2 - 81 * s₁ ^ 2 * s₂ ^ 4 * s₃ ^ 3 - 81 * s₁ ^ 2 * s₂ ^ 3 * s₃ ^ 4 + 90 * s₁ ^ 2 * s₂ ^ 2 * s₃
    ^ 5 - 4 * s₁ ^ 2 * s₂ * s₃ ^ 6 - 5 * s₁ ^ 2 * s₃ ^ 7 + s₁ * s₂ ^ 8 + 5 * s₁ * s₂ ^ 7 * s₃ - 4 *
    s₁ * s₂ ^ 6 * s₃ ^ 2 - 45 * s₁ * s₂ ^ 5 * s₃ ^ 3 + 86 * s₁ * s₂ ^ 4 * s₃ ^ 4 - 45 * s₁ * s₂ ^ 3
    * s₃ ^ 5 - 4 * s₁ * s₂ ^ 2 * s₃ ^ 6 + 5 * s₁ * s₂ * s₃ ^ 7 + s₁ * s₃ ^ 8 + s₂ ^ 8 * s₃ - 5 * s₂
    ^ 7 * s₃ ^ 2 + 9 * s₂ ^ 6 * s₃ ^ 3 - 5 * s₂ ^ 5 * s₃ ^ 4 - 5 * s₂ ^ 4 * s₃ ^ 5 + 9 * s₂ ^ 3 * s₃
    ^ 6 - 5 * s₂ ^ 2 * s₃ ^ 7 + s₂ * s₃ ^ 8) / (triDisc s₁ s₂ s₃ ^ 5)

/-- The coefficient of `log s₃` in the closed form of `scaleT`. -/
noncomputable def coTLog₃ (s₁ s₂ s₃ : ℝ) : ℝ :=
  (-32) * (s₁ ^ 8 + 4 * s₁ ^ 7 * s₂ + 17 * s₁ ^ 7 * s₃ - 44 * s₁ ^ 6 * s₂ ^ 2 + 53 * s₁ ^ 6 * s₂ *
    s₃ - 69 * s₁ ^ 6 * s₃ ^ 2 + 124 * s₁ ^ 5 * s₂ ^ 3 - 261 * s₁ ^ 5 * s₂ ^ 2 * s₃ + 160 * s₁ ^ 5 *
    s₂ * s₃ ^ 2 + 57 * s₁ ^ 5 * s₃ ^ 3 - 170 * s₁ ^ 4 * s₂ ^ 4 + 191 * s₁ ^ 4 * s₂ ^ 3 * s₃ + 557 *
    s₁ ^ 4 * s₂ ^ 2 * s₃ ^ 2 - 669 * s₁ ^ 4 * s₂ * s₃ ^ 3 + 85 * s₁ ^ 4 * s₃ ^ 4 + 124 * s₁ ^ 3 * s₂
    ^ 5 + 191 * s₁ ^ 3 * s₂ ^ 4 * s₃ - 1296 * s₁ ^ 3 * s₂ ^ 3 * s₃ ^ 2 + 648 * s₁ ^ 3 * s₂ ^ 2 * s₃
    ^ 3 + 478 * s₁ ^ 3 * s₂ * s₃ ^ 4 - 181 * s₁ ^ 3 * s₃ ^ 5 - 44 * s₁ ^ 2 * s₂ ^ 6 - 261 * s₁ ^ 2 *
    s₂ ^ 5 * s₃ + 557 * s₁ ^ 2 * s₂ ^ 4 * s₃ ^ 2 + 648 * s₁ ^ 2 * s₂ ^ 3 * s₃ ^ 3 - 1114 * s₁ ^ 2 *
    s₂ ^ 2 * s₃ ^ 4 + 101 * s₁ ^ 2 * s₂ * s₃ ^ 5 + 113 * s₁ ^ 2 * s₃ ^ 6 + 4 * s₁ * s₂ ^ 7 + 53 * s₁
    * s₂ ^ 6 * s₃ + 160 * s₁ * s₂ ^ 5 * s₃ ^ 2 - 669 * s₁ * s₂ ^ 4 * s₃ ^ 3 + 478 * s₁ * s₂ ^ 3 * s₃
    ^ 4 + 101 * s₁ * s₂ ^ 2 * s₃ ^ 5 - 106 * s₁ * s₂ * s₃ ^ 6 - 21 * s₁ * s₃ ^ 7 + s₂ ^ 8 + 17 * s₂
    ^ 7 * s₃ - 69 * s₂ ^ 6 * s₃ ^ 2 + 57 * s₂ ^ 5 * s₃ ^ 3 + 85 * s₂ ^ 4 * s₃ ^ 4 - 181 * s₂ ^ 3 *
    s₃ ^ 5 + 113 * s₂ ^ 2 * s₃ ^ 6 - 21 * s₂ * s₃ ^ 7 - 2 * s₃ ^ 8) / (3 * triDisc s₁ s₂ s₃ ^ 5)

/-- The coefficient of `log s₂` in the closed form of `scaleT`. -/
noncomputable def coTLog₂ (s₁ s₂ s₃ : ℝ) : ℝ :=
  (-32) * (s₁ ^ 8 + 17 * s₁ ^ 7 * s₂ + 4 * s₁ ^ 7 * s₃ - 69 * s₁ ^ 6 * s₂ ^ 2 + 53 * s₁ ^ 6 * s₂ *
    s₃ - 44 * s₁ ^ 6 * s₃ ^ 2 + 57 * s₁ ^ 5 * s₂ ^ 3 + 160 * s₁ ^ 5 * s₂ ^ 2 * s₃ - 261 * s₁ ^ 5 *
    s₂ * s₃ ^ 2 + 124 * s₁ ^ 5 * s₃ ^ 3 + 85 * s₁ ^ 4 * s₂ ^ 4 - 669 * s₁ ^ 4 * s₂ ^ 3 * s₃ + 557 *
    s₁ ^ 4 * s₂ ^ 2 * s₃ ^ 2 + 191 * s₁ ^ 4 * s₂ * s₃ ^ 3 - 170 * s₁ ^ 4 * s₃ ^ 4 - 181 * s₁ ^ 3 *
    s₂ ^ 5 + 478 * s₁ ^ 3 * s₂ ^ 4 * s₃ + 648 * s₁ ^ 3 * s₂ ^ 3 * s₃ ^ 2 - 1296 * s₁ ^ 3 * s₂ ^ 2 *
    s₃ ^ 3 + 191 * s₁ ^ 3 * s₂ * s₃ ^ 4 + 124 * s₁ ^ 3 * s₃ ^ 5 + 113 * s₁ ^ 2 * s₂ ^ 6 + 101 * s₁ ^
    2 * s₂ ^ 5 * s₃ - 1114 * s₁ ^ 2 * s₂ ^ 4 * s₃ ^ 2 + 648 * s₁ ^ 2 * s₂ ^ 3 * s₃ ^ 3 + 557 * s₁ ^
    2 * s₂ ^ 2 * s₃ ^ 4 - 261 * s₁ ^ 2 * s₂ * s₃ ^ 5 - 44 * s₁ ^ 2 * s₃ ^ 6 - 21 * s₁ * s₂ ^ 7 - 106
    * s₁ * s₂ ^ 6 * s₃ + 101 * s₁ * s₂ ^ 5 * s₃ ^ 2 + 478 * s₁ * s₂ ^ 4 * s₃ ^ 3 - 669 * s₁ * s₂ ^ 3
    * s₃ ^ 4 + 160 * s₁ * s₂ ^ 2 * s₃ ^ 5 + 53 * s₁ * s₂ * s₃ ^ 6 + 4 * s₁ * s₃ ^ 7 - 2 * s₂ ^ 8 -
    21 * s₂ ^ 7 * s₃ + 113 * s₂ ^ 6 * s₃ ^ 2 - 181 * s₂ ^ 5 * s₃ ^ 3 + 85 * s₂ ^ 4 * s₃ ^ 4 + 57 *
    s₂ ^ 3 * s₃ ^ 5 - 69 * s₂ ^ 2 * s₃ ^ 6 + 17 * s₂ * s₃ ^ 7 + s₃ ^ 8) / (3 * triDisc s₁ s₂ s₃ ^ 5)

/-- The coefficient of `log s₁` in the closed form of `scaleT`. -/
noncomputable def coTLog₁ (s₁ s₂ s₃ : ℝ) : ℝ :=
  32 * (2 * s₁ ^ 8 + 21 * s₁ ^ 7 * s₂ + 21 * s₁ ^ 7 * s₃ - 113 * s₁ ^ 6 * s₂ ^ 2 + 106 * s₁ ^ 6 *
    s₂ * s₃ - 113 * s₁ ^ 6 * s₃ ^ 2 + 181 * s₁ ^ 5 * s₂ ^ 3 - 101 * s₁ ^ 5 * s₂ ^ 2 * s₃ - 101 * s₁
    ^ 5 * s₂ * s₃ ^ 2 + 181 * s₁ ^ 5 * s₃ ^ 3 - 85 * s₁ ^ 4 * s₂ ^ 4 - 478 * s₁ ^ 4 * s₂ ^ 3 * s₃ +
    1114 * s₁ ^ 4 * s₂ ^ 2 * s₃ ^ 2 - 478 * s₁ ^ 4 * s₂ * s₃ ^ 3 - 85 * s₁ ^ 4 * s₃ ^ 4 - 57 * s₁ ^
    3 * s₂ ^ 5 + 669 * s₁ ^ 3 * s₂ ^ 4 * s₃ - 648 * s₁ ^ 3 * s₂ ^ 3 * s₃ ^ 2 - 648 * s₁ ^ 3 * s₂ ^ 2
    * s₃ ^ 3 + 669 * s₁ ^ 3 * s₂ * s₃ ^ 4 - 57 * s₁ ^ 3 * s₃ ^ 5 + 69 * s₁ ^ 2 * s₂ ^ 6 - 160 * s₁ ^
    2 * s₂ ^ 5 * s₃ - 557 * s₁ ^ 2 * s₂ ^ 4 * s₃ ^ 2 + 1296 * s₁ ^ 2 * s₂ ^ 3 * s₃ ^ 3 - 557 * s₁ ^
    2 * s₂ ^ 2 * s₃ ^ 4 - 160 * s₁ ^ 2 * s₂ * s₃ ^ 5 + 69 * s₁ ^ 2 * s₃ ^ 6 - 17 * s₁ * s₂ ^ 7 - 53
    * s₁ * s₂ ^ 6 * s₃ + 261 * s₁ * s₂ ^ 5 * s₃ ^ 2 - 191 * s₁ * s₂ ^ 4 * s₃ ^ 3 - 191 * s₁ * s₂ ^ 3
    * s₃ ^ 4 + 261 * s₁ * s₂ ^ 2 * s₃ ^ 5 - 53 * s₁ * s₂ * s₃ ^ 6 - 17 * s₁ * s₃ ^ 7 - s₂ ^ 8 - 4 *
    s₂ ^ 7 * s₃ + 44 * s₂ ^ 6 * s₃ ^ 2 - 124 * s₂ ^ 5 * s₃ ^ 3 + 170 * s₂ ^ 4 * s₃ ^ 4 - 124 * s₂ ^
    3 * s₃ ^ 5 + 44 * s₂ ^ 2 * s₃ ^ 6 - 4 * s₂ * s₃ ^ 7 - s₃ ^ 8) / (3 * triDisc s₁ s₂ s₃ ^ 5)

/-- The constant term in the closed form of `scaleT`. -/
noncomputable def coTOne (s₁ s₂ s₃ : ℝ) : ℝ :=
  (-32) * (5 * s₁ ^ 6 + 2 * s₁ ^ 5 * s₂ + 2 * s₁ ^ 5 * s₃ - 53 * s₁ ^ 4 * s₂ ^ 2 + 83 * s₁ ^ 4 *
    s₂ * s₃ - 53 * s₁ ^ 4 * s₃ ^ 2 + 92 * s₁ ^ 3 * s₂ ^ 3 - 85 * s₁ ^ 3 * s₂ ^ 2 * s₃ - 85 * s₁ ^ 3
    * s₂ * s₃ ^ 2 + 92 * s₁ ^ 3 * s₃ ^ 3 - 53 * s₁ ^ 2 * s₂ ^ 4 - 85 * s₁ ^ 2 * s₂ ^ 3 * s₃ + 312 *
    s₁ ^ 2 * s₂ ^ 2 * s₃ ^ 2 - 85 * s₁ ^ 2 * s₂ * s₃ ^ 3 - 53 * s₁ ^ 2 * s₃ ^ 4 + 2 * s₁ * s₂ ^ 5 +
    83 * s₁ * s₂ ^ 4 * s₃ - 85 * s₁ * s₂ ^ 3 * s₃ ^ 2 - 85 * s₁ * s₂ ^ 2 * s₃ ^ 3 + 83 * s₁ * s₂ *
    s₃ ^ 4 + 2 * s₁ * s₃ ^ 5 + 5 * s₂ ^ 6 + 2 * s₂ ^ 5 * s₃ - 53 * s₂ ^ 4 * s₃ ^ 2 + 92 * s₂ ^ 3 *
    s₃ ^ 3 - 53 * s₂ ^ 2 * s₃ ^ 4 + 2 * s₂ * s₃ ^ 5 + 5 * s₃ ^ 6) / (3 * triDisc s₁ s₂ s₃ ^ 4)

/-- The closed form of the integral of `scaleT` over the triangle. -/
noncomputable def closedT (s₁ s₂ s₃ : ℝ) : ℝ :=
  coTPhi s₁ s₂ s₃ * triPhi s₁ s₃ s₂ + coTLog₁ s₁ s₂ s₃ * Real.log s₁ + coTLog₂ s₁ s₂ s₃ * Real.log
    s₂ + coTLog₃ s₁ s₂ s₃ * Real.log s₃ + coTOne s₁ s₂ s₃

/-- The coefficient of the triangle function in the closed form of `scaleU`. -/
noncomputable def coUPhi (s₁ s₂ s₃ : ℝ) : ℝ :=
  16 * s₃ * (s₁ - s₂) * (s₁ ^ 5 + 7 * s₁ ^ 4 * s₂ - 3 * s₁ ^ 4 * s₃ - 8 * s₁ ^ 3 * s₂ ^ 2 + 6 * s₁
    ^ 3 * s₂ * s₃ + 2 * s₁ ^ 3 * s₃ ^ 2 - 8 * s₁ ^ 2 * s₂ ^ 3 + 54 * s₁ ^ 2 * s₂ ^ 2 * s₃ - 36 * s₁
    ^ 2 * s₂ * s₃ ^ 2 + 2 * s₁ ^ 2 * s₃ ^ 3 + 7 * s₁ * s₂ ^ 4 + 6 * s₁ * s₂ ^ 3 * s₃ - 36 * s₁ * s₂
    ^ 2 * s₃ ^ 2 + 26 * s₁ * s₂ * s₃ ^ 3 - 3 * s₁ * s₃ ^ 4 + s₂ ^ 5 - 3 * s₂ ^ 4 * s₃ + 2 * s₂ ^ 3 *
    s₃ ^ 2 + 2 * s₂ ^ 2 * s₃ ^ 3 - 3 * s₂ * s₃ ^ 4 + s₃ ^ 5) / (triDisc s₁ s₂ s₃ ^ 4)

/-- The coefficient of `log s₁` in the closed form of `scaleU`. -/
noncomputable def coULog₁ (s₁ s₂ s₃ : ℝ) : ℝ :=
  (-8) * (s₁ ^ 6 + 28 * s₁ ^ 5 * s₃ - 9 * s₁ ^ 4 * s₂ ^ 2 + 120 * s₁ ^ 4 * s₂ * s₃ - 71 * s₁ ^ 4 *
    s₃ ^ 2 + 16 * s₁ ^ 3 * s₂ ^ 3 - 202 * s₁ ^ 3 * s₂ ^ 2 * s₃ + 92 * s₁ ^ 3 * s₂ * s₃ ^ 2 + 34 * s₁
    ^ 3 * s₃ ^ 3 - 9 * s₁ ^ 2 * s₂ ^ 4 - 62 * s₁ ^ 2 * s₂ ^ 3 * s₃ + 432 * s₁ ^ 2 * s₂ ^ 2 * s₃ ^ 2
    - 318 * s₁ ^ 2 * s₂ * s₃ ^ 3 + 29 * s₁ ^ 2 * s₃ ^ 4 + 110 * s₁ * s₂ ^ 4 * s₃ - 164 * s₁ * s₂ ^ 3
    * s₃ ^ 2 - 24 * s₁ * s₂ ^ 2 * s₃ ^ 3 + 100 * s₁ * s₂ * s₃ ^ 4 - 22 * s₁ * s₃ ^ 5 + s₂ ^ 6 + 6 *
    s₂ ^ 5 * s₃ - 33 * s₂ ^ 4 * s₃ ^ 2 + 52 * s₂ ^ 3 * s₃ ^ 3 - 33 * s₂ ^ 2 * s₃ ^ 4 + 6 * s₂ * s₃ ^
    5 + s₃ ^ 6) / (3 * triDisc s₁ s₂ s₃ ^ 4)

/-- The coefficient of `log s₂` in the closed form of `scaleU`. -/
noncomputable def coULog₂ (s₁ s₂ s₃ : ℝ) : ℝ :=
  8 * (s₁ ^ 6 + 6 * s₁ ^ 5 * s₃ - 9 * s₁ ^ 4 * s₂ ^ 2 + 110 * s₁ ^ 4 * s₂ * s₃ - 33 * s₁ ^ 4 * s₃
    ^ 2 + 16 * s₁ ^ 3 * s₂ ^ 3 - 62 * s₁ ^ 3 * s₂ ^ 2 * s₃ - 164 * s₁ ^ 3 * s₂ * s₃ ^ 2 + 52 * s₁ ^
    3 * s₃ ^ 3 - 9 * s₁ ^ 2 * s₂ ^ 4 - 202 * s₁ ^ 2 * s₂ ^ 3 * s₃ + 432 * s₁ ^ 2 * s₂ ^ 2 * s₃ ^ 2 -
    24 * s₁ ^ 2 * s₂ * s₃ ^ 3 - 33 * s₁ ^ 2 * s₃ ^ 4 + 120 * s₁ * s₂ ^ 4 * s₃ + 92 * s₁ * s₂ ^ 3 *
    s₃ ^ 2 - 318 * s₁ * s₂ ^ 2 * s₃ ^ 3 + 100 * s₁ * s₂ * s₃ ^ 4 + 6 * s₁ * s₃ ^ 5 + s₂ ^ 6 + 28 *
    s₂ ^ 5 * s₃ - 71 * s₂ ^ 4 * s₃ ^ 2 + 34 * s₂ ^ 3 * s₃ ^ 3 + 29 * s₂ ^ 2 * s₃ ^ 4 - 22 * s₂ * s₃
    ^ 5 + s₃ ^ 6) / (3 * triDisc s₁ s₂ s₃ ^ 4)

/-- The coefficient of `log s₃` in the closed form of `scaleU`. -/
noncomputable def coULog₃ (s₁ s₂ s₃ : ℝ) : ℝ :=
  16 * s₃ * (s₁ - s₂) * (11 * s₁ ^ 4 + 16 * s₁ ^ 3 * s₂ - 19 * s₁ ^ 3 * s₃ - 54 * s₁ ^ 2 * s₂ ^ 2
    + 109 * s₁ ^ 2 * s₂ * s₃ - 9 * s₁ ^ 2 * s₃ ^ 2 + 16 * s₁ * s₂ ^ 3 + 109 * s₁ * s₂ ^ 2 * s₃ - 156
    * s₁ * s₂ * s₃ ^ 2 + 31 * s₁ * s₃ ^ 3 + 11 * s₂ ^ 4 - 19 * s₂ ^ 3 * s₃ - 9 * s₂ ^ 2 * s₃ ^ 2 +
    31 * s₂ * s₃ ^ 3 - 14 * s₃ ^ 4) / (3 * triDisc s₁ s₂ s₃ ^ 4)

/-- The constant term in the closed form of `scaleU`. -/
noncomputable def coUOne (s₁ s₂ s₃ : ℝ) : ℝ :=
  8 * (s₁ - s₂) * (3 * s₁ ^ 3 - 3 * s₁ ^ 2 * s₂ + 17 * s₁ ^ 2 * s₃ - 3 * s₁ * s₂ ^ 2 + 82 * s₁ *
    s₂ * s₃ - 43 * s₁ * s₃ ^ 2 + 3 * s₂ ^ 3 + 17 * s₂ ^ 2 * s₃ - 43 * s₂ * s₃ ^ 2 + 23 * s₃ ^ 3) /
    (3 * triDisc s₁ s₂ s₃ ^ 3)

/-- The closed form of the integral of `scaleU` over the triangle. -/
noncomputable def closedU (s₁ s₂ s₃ : ℝ) : ℝ :=
  coUPhi s₁ s₂ s₃ * triPhi s₃ s₁ s₂ + coULog₁ s₁ s₂ s₃ * Real.log s₁ + coULog₂ s₁ s₂ s₃ * Real.log
    s₂ + coULog₃ s₁ s₂ s₃ * Real.log s₃ + coUOne s₁ s₂ s₃

/-- The twelve closed forms, in the order of `loopInt`. -/
noncomputable def closedFun (s₁ s₂ s₃ : ℝ) : Fin 12 → ℝ :=
  ![closedP s₁ s₂ s₃, closedP s₁ s₃ s₂, closedQ s₁ s₂ s₃, closedQ s₁ s₃ s₂,
    closedR s₁ s₂ s₃, closedR s₃ s₁ s₂, closedR s₁ s₃ s₂, closedS s₃ s₂ s₁,
    closedS s₁ s₂ s₃, closedT s₁ s₂ s₃, -closedU s₁ s₃ s₂, closedU s₁ s₂ s₃]

/-! ### The integrals over the shapes, with `Q₁ = q`, `Q₂ = 1` -/

/-- The domain `q > 0`, `-1 < t < 1`. -/
def shapeDomain : Set (ℝ × ℝ) := Ioi 0 ×ˢ Ioo (-1) 1

/-- The integrand over the shapes. -/
noncomputable def shapeInt (p : ℝ × ℝ) : ℝ :=
  √(1 - p.2 ^ 2) * p.1 ^ 3 *
    ∑ i, leadKernel p.1 1 p.2 i * scaleFun (p.1 ^ 2) 1 (thirdSq p.1 1 p.2) i

/-- The same with the closed forms. -/
noncomputable def shapeClosed (p : ℝ × ℝ) : ℝ :=
  √(1 - p.2 ^ 2) * p.1 ^ 3 *
    ∑ i, leadKernel p.1 1 p.2 i * closedFun (p.1 ^ 2) 1 (thirdSq p.1 1 p.2) i

/-! ### The sum over the six orderings -/

/-- The coefficient of the triangle function in the sum over the six orderings. -/
noncomputable def totA (s₁ s₂ s₃ : ℝ) : ℝ :=
  (-32) * (s₁ ^ 7 - 7 * s₁ ^ 6 * s₂ - 7 * s₁ ^ 6 * s₃ + 15 * s₁ ^ 5 * s₂ ^ 2 + 19 * s₁ ^ 5 * s₂ *
    s₃ + 15 * s₁ ^ 5 * s₃ ^ 2 - 9 * s₁ ^ 4 * s₂ ^ 3 - 6 * s₁ ^ 4 * s₂ ^ 2 * s₃ - 6 * s₁ ^ 4 * s₂ *
    s₃ ^ 2 - 9 * s₁ ^ 4 * s₃ ^ 3 - 9 * s₁ ^ 3 * s₂ ^ 4 - 12 * s₁ ^ 3 * s₂ ^ 3 * s₃ - 8 * s₁ ^ 3 * s₂
    ^ 2 * s₃ ^ 2 - 12 * s₁ ^ 3 * s₂ * s₃ ^ 3 - 9 * s₁ ^ 3 * s₃ ^ 4 + 15 * s₁ ^ 2 * s₂ ^ 5 - 6 * s₁ ^
    2 * s₂ ^ 4 * s₃ - 8 * s₁ ^ 2 * s₂ ^ 3 * s₃ ^ 2 - 8 * s₁ ^ 2 * s₂ ^ 2 * s₃ ^ 3 - 6 * s₁ ^ 2 * s₂
    * s₃ ^ 4 + 15 * s₁ ^ 2 * s₃ ^ 5 - 7 * s₁ * s₂ ^ 6 + 19 * s₁ * s₂ ^ 5 * s₃ - 6 * s₁ * s₂ ^ 4 * s₃
    ^ 2 - 12 * s₁ * s₂ ^ 3 * s₃ ^ 3 - 6 * s₁ * s₂ ^ 2 * s₃ ^ 4 + 19 * s₁ * s₂ * s₃ ^ 5 - 7 * s₁ * s₃
    ^ 6 + s₂ ^ 7 - 7 * s₂ ^ 6 * s₃ + 15 * s₂ ^ 5 * s₃ ^ 2 - 9 * s₂ ^ 4 * s₃ ^ 3 - 9 * s₂ ^ 3 * s₃ ^
    4 + 15 * s₂ ^ 2 * s₃ ^ 5 - 7 * s₂ * s₃ ^ 6 + s₃ ^ 7) / (s₁ ^ 2 * s₂ ^ 2 * s₃ ^ 2 * triDisc s₁ s₂
    s₃ ^ 2)

/-- The coefficient of `log s₁` in the sum over the six orderings. -/
noncomputable def totB₁ (s₁ s₂ s₃ : ℝ) : ℝ :=
  8 * (2 * s₁ ^ 7 * s₂ + 2 * s₁ ^ 7 * s₃ - 15 * s₁ ^ 6 * s₂ ^ 2 - 12 * s₁ ^ 6 * s₂ * s₃ - 15 * s₁
    ^ 6 * s₃ ^ 2 + 47 * s₁ ^ 5 * s₂ ^ 3 - 54 * s₁ ^ 5 * s₂ ^ 2 * s₃ - 54 * s₁ ^ 5 * s₂ * s₃ ^ 2 + 47
    * s₁ ^ 5 * s₃ ^ 3 - 80 * s₁ ^ 4 * s₂ ^ 4 + 194 * s₁ ^ 4 * s₂ ^ 3 * s₃ + 276 * s₁ ^ 4 * s₂ ^ 2 *
    s₃ ^ 2 + 194 * s₁ ^ 4 * s₂ * s₃ ^ 3 - 80 * s₁ ^ 4 * s₃ ^ 4 + 80 * s₁ ^ 3 * s₂ ^ 5 - 174 * s₁ ^ 3
    * s₂ ^ 4 * s₃ - 120 * s₁ ^ 3 * s₂ ^ 3 * s₃ ^ 2 - 120 * s₁ ^ 3 * s₂ ^ 2 * s₃ ^ 3 - 174 * s₁ ^ 3 *
    s₂ * s₃ ^ 4 + 80 * s₁ ^ 3 * s₃ ^ 5 - 47 * s₁ ^ 2 * s₂ ^ 6 + 36 * s₁ ^ 2 * s₂ ^ 5 * s₃ - s₁ ^ 2 *
    s₂ ^ 4 * s₃ ^ 2 - s₁ ^ 2 * s₂ ^ 2 * s₃ ^ 4 + 36 * s₁ ^ 2 * s₂ * s₃ ^ 5 - 47 * s₁ ^ 2 * s₃ ^ 6 +
    15 * s₁ * s₂ ^ 7 + 2 * s₁ * s₂ ^ 6 * s₃ - 138 * s₁ * s₂ ^ 5 * s₃ ^ 2 + 121 * s₁ * s₂ ^ 4 * s₃ ^
    3 + 121 * s₁ * s₂ ^ 3 * s₃ ^ 4 - 138 * s₁ * s₂ ^ 2 * s₃ ^ 5 + 2 * s₁ * s₂ * s₃ ^ 6 + 15 * s₁ *
    s₃ ^ 7 - 2 * s₂ ^ 8 + 6 * s₂ ^ 7 * s₃ + 52 * s₂ ^ 6 * s₃ ^ 2 - 230 * s₂ ^ 5 * s₃ ^ 3 + 348 * s₂
    ^ 4 * s₃ ^ 4 - 230 * s₂ ^ 3 * s₃ ^ 5 + 52 * s₂ ^ 2 * s₃ ^ 6 + 6 * s₂ * s₃ ^ 7 - 2 * s₃ ^ 8) / (3
    * s₁ ^ 2 * s₂ ^ 3 * s₃ ^ 3 * triDisc s₁ s₂ s₃ ^ 2)

/-- The coefficient of `log s₂` in the sum over the six orderings. -/
noncomputable def totB₂ (s₁ s₂ s₃ : ℝ) : ℝ :=
  (-8) * (2 * s₁ ^ 8 - 15 * s₁ ^ 7 * s₂ - 6 * s₁ ^ 7 * s₃ + 47 * s₁ ^ 6 * s₂ ^ 2 - 2 * s₁ ^ 6 * s₂
    * s₃ - 52 * s₁ ^ 6 * s₃ ^ 2 - 80 * s₁ ^ 5 * s₂ ^ 3 - 36 * s₁ ^ 5 * s₂ ^ 2 * s₃ + 138 * s₁ ^ 5 *
    s₂ * s₃ ^ 2 + 230 * s₁ ^ 5 * s₃ ^ 3 + 80 * s₁ ^ 4 * s₂ ^ 4 + 174 * s₁ ^ 4 * s₂ ^ 3 * s₃ + s₁ ^ 4
    * s₂ ^ 2 * s₃ ^ 2 - 121 * s₁ ^ 4 * s₂ * s₃ ^ 3 - 348 * s₁ ^ 4 * s₃ ^ 4 - 47 * s₁ ^ 3 * s₂ ^ 5 -
    194 * s₁ ^ 3 * s₂ ^ 4 * s₃ + 120 * s₁ ^ 3 * s₂ ^ 3 * s₃ ^ 2 - 121 * s₁ ^ 3 * s₂ * s₃ ^ 4 + 230 *
    s₁ ^ 3 * s₃ ^ 5 + 15 * s₁ ^ 2 * s₂ ^ 6 + 54 * s₁ ^ 2 * s₂ ^ 5 * s₃ - 276 * s₁ ^ 2 * s₂ ^ 4 * s₃
    ^ 2 + 120 * s₁ ^ 2 * s₂ ^ 3 * s₃ ^ 3 + s₁ ^ 2 * s₂ ^ 2 * s₃ ^ 4 + 138 * s₁ ^ 2 * s₂ * s₃ ^ 5 -
    52 * s₁ ^ 2 * s₃ ^ 6 - 2 * s₁ * s₂ ^ 7 + 12 * s₁ * s₂ ^ 6 * s₃ + 54 * s₁ * s₂ ^ 5 * s₃ ^ 2 - 194
    * s₁ * s₂ ^ 4 * s₃ ^ 3 + 174 * s₁ * s₂ ^ 3 * s₃ ^ 4 - 36 * s₁ * s₂ ^ 2 * s₃ ^ 5 - 2 * s₁ * s₂ *
    s₃ ^ 6 - 6 * s₁ * s₃ ^ 7 - 2 * s₂ ^ 7 * s₃ + 15 * s₂ ^ 6 * s₃ ^ 2 - 47 * s₂ ^ 5 * s₃ ^ 3 + 80 *
    s₂ ^ 4 * s₃ ^ 4 - 80 * s₂ ^ 3 * s₃ ^ 5 + 47 * s₂ ^ 2 * s₃ ^ 6 - 15 * s₂ * s₃ ^ 7 + 2 * s₃ ^ 8) /
    (3 * s₂ ^ 2 * s₁ ^ 3 * s₃ ^ 3 * triDisc s₁ s₂ s₃ ^ 2)

/-- The coefficient of `log s₃` in the sum over the six orderings. -/
noncomputable def totB₃ (s₁ s₂ s₃ : ℝ) : ℝ :=
  (-8) * (2 * s₁ ^ 8 - 6 * s₁ ^ 7 * s₂ - 15 * s₁ ^ 7 * s₃ - 52 * s₁ ^ 6 * s₂ ^ 2 - 2 * s₁ ^ 6 * s₂
    * s₃ + 47 * s₁ ^ 6 * s₃ ^ 2 + 230 * s₁ ^ 5 * s₂ ^ 3 + 138 * s₁ ^ 5 * s₂ ^ 2 * s₃ - 36 * s₁ ^ 5 *
    s₂ * s₃ ^ 2 - 80 * s₁ ^ 5 * s₃ ^ 3 - 348 * s₁ ^ 4 * s₂ ^ 4 - 121 * s₁ ^ 4 * s₂ ^ 3 * s₃ + s₁ ^ 4
    * s₂ ^ 2 * s₃ ^ 2 + 174 * s₁ ^ 4 * s₂ * s₃ ^ 3 + 80 * s₁ ^ 4 * s₃ ^ 4 + 230 * s₁ ^ 3 * s₂ ^ 5 -
    121 * s₁ ^ 3 * s₂ ^ 4 * s₃ + 120 * s₁ ^ 3 * s₂ ^ 2 * s₃ ^ 3 - 194 * s₁ ^ 3 * s₂ * s₃ ^ 4 - 47 *
    s₁ ^ 3 * s₃ ^ 5 - 52 * s₁ ^ 2 * s₂ ^ 6 + 138 * s₁ ^ 2 * s₂ ^ 5 * s₃ + s₁ ^ 2 * s₂ ^ 4 * s₃ ^ 2 +
    120 * s₁ ^ 2 * s₂ ^ 3 * s₃ ^ 3 - 276 * s₁ ^ 2 * s₂ ^ 2 * s₃ ^ 4 + 54 * s₁ ^ 2 * s₂ * s₃ ^ 5 + 15
    * s₁ ^ 2 * s₃ ^ 6 - 6 * s₁ * s₂ ^ 7 - 2 * s₁ * s₂ ^ 6 * s₃ - 36 * s₁ * s₂ ^ 5 * s₃ ^ 2 + 174 *
    s₁ * s₂ ^ 4 * s₃ ^ 3 - 194 * s₁ * s₂ ^ 3 * s₃ ^ 4 + 54 * s₁ * s₂ ^ 2 * s₃ ^ 5 + 12 * s₁ * s₂ *
    s₃ ^ 6 - 2 * s₁ * s₃ ^ 7 + 2 * s₂ ^ 8 - 15 * s₂ ^ 7 * s₃ + 47 * s₂ ^ 6 * s₃ ^ 2 - 80 * s₂ ^ 5 *
    s₃ ^ 3 + 80 * s₂ ^ 4 * s₃ ^ 4 - 47 * s₂ ^ 3 * s₃ ^ 5 + 15 * s₂ ^ 2 * s₃ ^ 6 - 2 * s₂ * s₃ ^ 7) /
    (3 * s₃ ^ 2 * s₁ ^ 3 * s₂ ^ 3 * triDisc s₁ s₂ s₃ ^ 2)

/-- The constant term in the sum over the six orderings. -/
noncomputable def totC (s₁ s₂ s₃ : ℝ) : ℝ :=
  4 * (s₁ ^ 6 * s₂ + s₁ ^ 6 * s₃ - 3 * s₁ ^ 5 * s₂ ^ 2 + 30 * s₁ ^ 5 * s₂ * s₃ - 3 * s₁ ^ 5 * s₃ ^
    2 + 2 * s₁ ^ 4 * s₂ ^ 3 - 97 * s₁ ^ 4 * s₂ ^ 2 * s₃ - 97 * s₁ ^ 4 * s₂ * s₃ ^ 2 + 2 * s₁ ^ 4 *
    s₃ ^ 3 + 2 * s₁ ^ 3 * s₂ ^ 4 + 132 * s₁ ^ 3 * s₂ ^ 3 * s₃ + 88 * s₁ ^ 3 * s₂ ^ 2 * s₃ ^ 2 + 132
    * s₁ ^ 3 * s₂ * s₃ ^ 3 + 2 * s₁ ^ 3 * s₃ ^ 4 - 3 * s₁ ^ 2 * s₂ ^ 5 - 97 * s₁ ^ 2 * s₂ ^ 4 * s₃ +
    88 * s₁ ^ 2 * s₂ ^ 3 * s₃ ^ 2 + 88 * s₁ ^ 2 * s₂ ^ 2 * s₃ ^ 3 - 97 * s₁ ^ 2 * s₂ * s₃ ^ 4 - 3 *
    s₁ ^ 2 * s₃ ^ 5 + s₁ * s₂ ^ 6 + 30 * s₁ * s₂ ^ 5 * s₃ - 97 * s₁ * s₂ ^ 4 * s₃ ^ 2 + 132 * s₁ *
    s₂ ^ 3 * s₃ ^ 3 - 97 * s₁ * s₂ ^ 2 * s₃ ^ 4 + 30 * s₁ * s₂ * s₃ ^ 5 + s₁ * s₃ ^ 6 + s₂ ^ 6 * s₃
    - 3 * s₂ ^ 5 * s₃ ^ 2 + 2 * s₂ ^ 4 * s₃ ^ 3 + 2 * s₂ ^ 3 * s₃ ^ 4 - 3 * s₂ ^ 2 * s₃ ^ 5 + s₂ *
    s₃ ^ 6) / (3 * s₁ ^ 3 * s₂ ^ 3 * s₃ ^ 3 * triDisc s₁ s₂ s₃)

/-- The sum over the six orderings. -/
noncomputable def tot (s₁ s₂ s₃ : ℝ) : ℝ :=
  totA s₁ s₂ s₃ * triPhi s₁ s₂ s₃ + totB₁ s₁ s₂ s₃ * Real.log s₁ + totB₂ s₁ s₂ s₃ * Real.log s₂ +
    totB₃ s₁ s₂ s₃ * Real.log s₃ + totC s₁ s₂ s₃

/-! ### The angle, with `s = 1 - 2 q cos θ + q²` -/

/-- The square of the third side. -/
noncomputable def sideSq (q θ : ℝ) : ℝ := 1 - 2 * q * Real.cos θ + q ^ 2

/-- `∑ qⁿ sin (n θ) / n`. -/
noncomputable def sinOne (q θ : ℝ) : ℝ :=
  ∑' n : ℕ, q ^ (n + 1) * Real.sin (((n : ℝ) + 1) * θ) / ((n : ℝ) + 1)

/-- `∑ qⁿ sin (n θ) / n²`. -/
noncomputable def sinTwo (q θ : ℝ) : ℝ :=
  ∑' n : ℕ, q ^ (n + 1) * Real.sin (((n : ℝ) + 1) * θ) / ((n : ℝ) + 1) ^ 2

/-- The factor of `sinTwo` in the antiderivative, with `c = cos θ`. -/
noncomputable def angU (q c : ℝ) : ℝ :=
  (-4) * (-32 * c ^ 5 * q ^ 3 - 48 * c ^ 4 * q ^ 4 - 48 * c ^ 4 * q ^ 2 + 8 * c ^ 2 * q ^ 6 + 170
    * c ^ 2 * q ^ 4 + 170 * c ^ 2 * q ^ 2 + 8 * c ^ 2 - 17 * c * q ^ 5 - 36 * c * q ^ 3 - 17 * c * q
    - 8 * q ^ 6 - 71 * q ^ 4 - 71 * q ^ 2 - 8) / ((c - 1) * (c + 1) * q ^ 6 * (-2 * c * q + q ^ 2 +
    1))

/-- The factor of `sin θ log s` in the antiderivative. -/
noncomputable def angV (q c : ℝ) : ℝ :=
  2 * (-32 * c ^ 5 * q ^ 5 - 32 * c ^ 5 * q ^ 3 - 44 * c ^ 4 * q ^ 6 + 272 * c ^ 4 * q ^ 4 - 44 *
    c ^ 4 * q ^ 2 - 54 * c ^ 3 * q ^ 7 + 1582 * c ^ 3 * q ^ 5 + 1582 * c ^ 3 * q ^ 3 - 54 * c ^ 3 *
    q + 54 * c ^ 2 * q ^ 8 - 722 * c ^ 2 * q ^ 6 - 1942 * c ^ 2 * q ^ 4 - 722 * c ^ 2 * q ^ 2 + 54 *
    c ^ 2 + 54 * c * q ^ 7 - 2009 * c * q ^ 5 - 2009 * c * q ^ 3 + 54 * c * q - 54 * q ^ 8 + 919 * q
    ^ 6 + 2282 * q ^ 4 + 919 * q ^ 2 - 54) / (9 * (c - 1) * (c + 1) * q ^ 7 * (-2 * c * q + q ^ 2 +
    1))

/-- The factor of `sin θ` in the antiderivative. -/
noncomputable def angZ (q c : ℝ) : ℝ :=
  (-2) * (16 * c ^ 4 * q ^ 6 + 16 * c ^ 4 * q ^ 4 + 212 * c ^ 3 * q ^ 7 + 640 * c ^ 3 * q ^ 5 +
    212 * c ^ 3 * q ^ 3 + 544 * c ^ 2 * q ^ 8 - 10060 * c ^ 2 * q ^ 6 - 10060 * c ^ 2 * q ^ 4 + 544
    * c ^ 2 * q ^ 2 - 657 * c * q ^ 9 + 8155 * c * q ^ 7 + 17336 * c * q ^ 5 + 8155 * c * q ^ 3 -
    657 * c * q + 165 * q ^ 10 - 1666 * q ^ 8 - 5697 * q ^ 6 - 5697 * q ^ 4 - 1666 * q ^ 2 + 165) /
    (27 * q ^ 7 * (-2 * c * q + q ^ 2 + 1) ^ 2)

/-- The factor of `log q sin θ` in the antiderivative. -/
noncomputable def angY (q c : ℝ) : ℝ :=
  (-4) * (64 * c ^ 6 * q ^ 6 - 64 * c ^ 6 * q ^ 4 + 56 * c ^ 5 * q ^ 7 - 360 * c ^ 5 * q ^ 5 + 304
    * c ^ 5 * q ^ 3 + 64 * c ^ 4 * q ^ 8 - 1192 * c ^ 4 * q ^ 6 - 680 * c ^ 4 * q ^ 4 + 1808 * c ^ 4
    * q ^ 2 - 162 * c ^ 3 * q ^ 9 + 974 * c ^ 3 * q ^ 7 + 3996 * c ^ 3 * q ^ 5 - 80 * c ^ 3 * q ^ 3
    - 2160 * c ^ 3 * q + 54 * c ^ 2 * q ^ 10 - 230 * c ^ 2 * q ^ 8 + 182 * c ^ 2 * q ^ 6 - 1226 * c
    ^ 2 * q ^ 4 - 1948 * c ^ 2 * q ^ 2 + 600 * c ^ 2 + 162 * c * q ^ 9 - 1642 * c * q ^ 7 - 4095 * c
    * q ^ 5 + 694 * c * q ^ 3 + 2313 * c * q - 54 * q ^ 10 + 319 * q ^ 8 + 1864 * q ^ 6 + 1511 * q ^
    4 - 472 * q ^ 2 - 600) / (9 * (c - 1) * (q - 1) * (c + 1) * (q + 1) * q ^ 5 * (-2 * c * q + q ^
    2 + 1) ^ 2)

/-- The antiderivative in the angle. -/
noncomputable def angW (q θ : ℝ) : ℝ :=
  angU q (Real.cos θ) * (sinTwo q θ - Real.log q * sinOne q θ) +
    Real.sin θ * (angV q (Real.cos θ) * Real.log (sideSq q θ) + angZ q (Real.cos θ) +
      Real.log q * angY q (Real.cos θ))

/-- The coefficient of `(S₂ - log q S₁) / sin θ` in the remaining angular integrand. -/
noncomputable def mSin (q : ℝ) : ℝ :=
  (-4) * (q ^ 2 + 1) * (83 * q ^ 4 - 66 * q ^ 2 + 83) / ((q - 1) ^ 2 * (q + 1) ^ 2 * q ^ 5)

/-- The coefficient of `(S₂ - log q S₁) cos θ / sin θ` in the remaining angular integrand. -/
noncomputable def mCot (q : ℝ) : ℝ :=
  (-800) / ((q - 1) ^ 2 * q ^ 2 * (q + 1) ^ 2)

/-- The coefficient of `(S₂ - log q S₁) sin θ / s` in the remaining angular integrand. -/
noncomputable def mPoisson (q : ℝ) : ℝ :=
  64 * (3 * q ^ 8 + 3 * q ^ 6 + 13 * q ^ 4 + 3 * q ^ 2 + 3) / ((q - 1) ^ 2 * (q + 1) ^ 2 * q ^ 5)

/-- The coefficient of `log s` in the remaining angular integrand. -/
noncomputable def mLog (q : ℝ) : ℝ :=
  2 * (9 * q ^ 8 - 19 * q ^ 6 + 36 * q ^ 4 - 19 * q ^ 2 + 9) / (3 * q ^ 8)

/-- The coefficient of `log s / s` in the remaining angular integrand. -/
noncomputable def mLogPoisson (q : ℝ) : ℝ :=
  (-2) * (q ^ 2 + 1) * (9 * q ^ 8 - 13 * q ^ 6 + 158 * q ^ 4 - 13 * q ^ 2 + 9) / (3 * q ^ 8)

/-- The coefficient of `1` in the remaining angular integrand. -/
noncomputable def mOne (q : ℝ) : ℝ :=
  -(55 * q ^ 8 - 647 * q ^ 6 - 1494 * q ^ 4 - 647 * q ^ 2 + 55) / (9 * q ^ 8)

/-- The coefficient of `1 / s` in the remaining angular integrand. -/
noncomputable def mOnePoisson (q : ℝ) : ℝ :=
  (q ^ 2 + 1) * (55 * q ^ 8 - 865 * q ^ 6 + 2136 * q ^ 4 - 865 * q ^ 2 + 55) / (9 * q ^ 8)

/-- The coefficient of `log q` in the remaining angular integrand. -/
noncomputable def mLogOne (q : ℝ) : ℝ :=
  (-4) * (9 * q ^ 6 + 93 * q ^ 4 + 18 * q ^ 2 - 112) / (3 * q ^ 6)

/-- The coefficient of `log q / s` in the remaining angular integrand. -/
noncomputable def mLogOnePoisson (q : ℝ) : ℝ :=
  4 * (9 * q ^ 10 + 99 * q ^ 8 + 84 * q ^ 6 + 189 * q ^ 4 - 65 * q ^ 2 + 112) / (3 * (q - 1) * (q
    + 1) * q ^ 6)

/-- The remaining angular integrand: `sin² θ · tot` minus the derivative of `angW`. -/
noncomputable def angRest (q θ : ℝ) : ℝ :=
  (sinTwo q θ - Real.log q * sinOne q θ) *
      (mSin q / Real.sin θ + mCot q * Real.cos θ / Real.sin θ +
        mPoisson q * Real.sin θ / sideSq q θ) +
    mLog q * Real.log (sideSq q θ) + mLogPoisson q * Real.log (sideSq q θ) / sideSq q θ +
    (mOne q + mOnePoisson q / sideSq q θ) +
    Real.log q * (mLogOne q + mLogOnePoisson q / sideSq q θ)

/-! ### The last variable -/

/-- `∑ q ^ (2 n + 1) / (2 n + 1)`, the inverse hyperbolic tangent. -/
noncomputable def oddOne (q : ℝ) : ℝ := (Real.log (1 + q) - Real.log (1 - q)) / 2

/-- `∑ q ^ (2 n + 1) / (2 n + 1)²`. -/
noncomputable def oddTwo (q : ℝ) : ℝ := (Polylog.Li₂ q - Polylog.Li₂ (-q)) / 2

/-- The coefficient of `oddTwo q` in `angVal`. -/
noncomputable def angOddTwo (q : ℝ) : ℝ :=
  (-4) * (q ^ 2 + 1) * (83 * q ^ 4 - 66 * q ^ 2 + 83) / ((q - 1) ^ 2 * (q + 1) ^ 2 * q ^ 5)

/-- The coefficient of `Li₂ (q²)` in `angVal`. -/
noncomputable def angLi (q : ℝ) : ℝ :=
  24 * (2 * q ^ 4 + q ^ 2 + 2) ^ 2 / ((q - 1) ^ 2 * (q + 1) ^ 2 * q ^ 6)

/-- The coefficient of `log (1 - q²)` in `angVal`. -/
noncomputable def angLog (q : ℝ) : ℝ :=
  4 * (q ^ 2 + 1) * (9 * q ^ 8 - 13 * q ^ 6 + 158 * q ^ 4 - 13 * q ^ 2 + 9) / (3 * (q - 1) * (q +
    1) * q ^ 8)

/-- The coefficient of `1` in `angVal`. -/
noncomputable def angOne (q : ℝ) : ℝ :=
  (-2) * (55 * q ^ 8 - 756 * q ^ 6 + 212 * q ^ 4 + 1059 * q ^ 2 - 54) / (9 * (q - 1) * (q + 1) * q
    ^ 6)

/-- The coefficient of `log q · oddOne q` in `angVal`. -/
noncomputable def angLogOddOne (q : ℝ) : ℝ :=
  4 * (q ^ 2 + 1) * (83 * q ^ 4 - 66 * q ^ 2 + 83) / ((q - 1) ^ 2 * (q + 1) ^ 2 * q ^ 5)

/-- The coefficient of `log q · log (1 - q²)` in `angVal`. -/
noncomputable def angLogLog (q : ℝ) : ℝ :=
  16 * (6 * q ^ 8 + 6 * q ^ 6 + q ^ 4 + 6 * q ^ 2 + 6) / ((q - 1) ^ 2 * (q + 1) ^ 2 * q ^ 6)

/-- The coefficient of `log q` in `angVal`. -/
noncomputable def angLogOne (q : ℝ) : ℝ :=
  (-4) * (18 * q ^ 8 + 174 * q ^ 6 - 75 * q ^ 4 + 134 * q ^ 2 + 177) / (3 * (q - 1) ^ 2 * (q + 1)
    ^ 2 * q ^ 4)

/-- The integral of `sin² θ · tot` over the angle. -/
noncomputable def angVal (q : ℝ) : ℝ :=
  Real.pi * (angOddTwo q * oddTwo q + angLi q * Polylog.Li₂ (q ^ 2) +
    angLog q * Real.log (1 - q ^ 2) + angOne q +
    Real.log q * (angLogOddOne q * oddOne q + angLogLog q * Real.log (1 - q ^ 2) + angLogOne q))

/-- The integrand of the last integral. -/
noncomputable def lastInt (q : ℝ) : ℝ := q ^ 3 * angVal q / (144 * Real.pi)

/-- The coefficient of `oddTwo q` in `lastPrim`. -/
noncomputable def primOddTwo (q : ℝ) : ℝ :=
  -(83 * q ^ 4 - 266 * q ^ 2 + 83) / (36 * (q - 1) * q * (q + 1))

/-- The coefficient of `Li₂ (q²)` in `lastPrim`. -/
noncomputable def primLi (q : ℝ) : ℝ :=
  (q ^ 2 + 1) * (8 * q ^ 4 - 41 * q ^ 2 + 8) / (24 * (q - 1) * (q + 1) * q ^ 2)

/-- The coefficient of `log (1 - q²)` in `lastPrim`. -/
noncomputable def primLog (q : ℝ) : ℝ :=
  (9 * q ^ 8 + 82 * q ^ 6 - 782 * q ^ 4 + 82 * q ^ 2 + 9) / (432 * q ^ 4)

/-- The coefficient of `1` in `lastPrim`. -/
noncomputable def primOne (q : ℝ) : ℝ :=
  -(55 * q ^ 6 - 2548 * q ^ 4 + 4593 * q ^ 2 - 54) / (2592 * q ^ 2)

/-- The coefficient of `log q · oddOne q` in `lastPrim`. -/
noncomputable def primLogOddOne (q : ℝ) : ℝ :=
  (83 * q ^ 4 - 266 * q ^ 2 + 83) / (36 * (q - 1) * q * (q + 1))

/-- The coefficient of `log q · log (1 - q²)` in `lastPrim`. -/
noncomputable def primLogLog (q : ℝ) : ℝ :=
  (q ^ 2 + 1) * (12 * q ^ 4 - 49 * q ^ 2 + 12) / (36 * (q - 1) * (q + 1) * q ^ 2)

/-- The coefficient of `log q` in `lastPrim`. -/
noncomputable def primLogOne (q : ℝ) : ℝ :=
  -(9 * q ^ 6 + 273 * q ^ 4 - 1136 * q ^ 2 + 426) / (216 * (q - 1) * (q + 1))

/-- The primitive of `lastInt`. -/
noncomputable def lastPrim (q : ℝ) : ℝ :=
  3 / 2 * Polylog.Li₃ (q ^ 2) + primOddTwo q * oddTwo q +
    primLi q * Polylog.Li₂ (q ^ 2) + primLog q * Real.log (1 - q ^ 2) + primOne q +
    Real.log q * (primLogOddOne q * oddOne q - Polylog.Li₂ (q ^ 2) +
      primLogLog q * Real.log (1 - q ^ 2) + primLogOne q)

end QED.TotalProof.Lbl

end
