/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# The light-by-light coefficient of a heavy lepton as a three-dimensional integral

Definitions for the light-by-light term of one heavy lepton in the sixth-order coefficient, in units
of the lepton mass, with electron mass `m`. The variables are the Euclidean photon momenta `Q₁, Q₂`
and the cosine `t` of their angle, with `Q₃² = Q₁² + 2 Q₁ Q₂ t + Q₂²`.

* `ker1, …, ker12`: the electron kernels `T_i` (Colangelo, Hoferichter, Procura and Stoffer,
  JHEP 04 (2017) 161), rational in the roots `root Q m` and the angle term `angleTerm`;
* `lead1, …, lead12`: their coefficients of `m²`;
* `loop1, …, loop12`: the integrands of the lepton loop functions (Colangelo, Hagelstein,
  Hoferichter, Laub and Stoffer, JHEP 03 (2020) 101), on the triangle `x, y ≥ 0`, `x + y ≤ 1`;
* `lblMaster m`: the integral of `∑ T_i Π_i`; `lblLead`: the same with the leading kernels.

These are definitions only. That `lblMaster` is the light-by-light term of the model is a separate
theorem; nothing here is taken from the literature as a fact.
-/

@[expose] public section

open MeasureTheory Set

namespace QED.TotalProof.Lbl

/-! ### The electron kernels -/

/-- The root `√(1 + 4 m²/Q²)`. -/
noncomputable def root (Q m : ℝ) : ℝ := √(1 + 4 * m ^ 2 / Q ^ 2)

/-- The product `z = Q₁ Q₂ (σ₁ - 1) (σ₂ - 1) / (4 m²)` of the angular averages. -/
noncomputable def angleZ (Q₁ Q₂ m : ℝ) : ℝ :=
  Q₁ * Q₂ / (4 * m ^ 2) * ((root Q₁ m - 1) * (root Q₂ m - 1))

/-- The angle term `arctan (z s / (1 - z t)) / (Q₁ Q₂ s)`, `s = √(1 - t²)`. -/
noncomputable def angleTerm (Q₁ Q₂ t m : ℝ) : ℝ :=
  Real.arctan (angleZ Q₁ Q₂ m * √(1 - t ^ 2) / (1 - angleZ Q₁ Q₂ m * t)) /
    (Q₁ * Q₂ * √(1 - t ^ 2))

/-- The kernel `T_1` as a rational function of its roots and its angle term. -/
noncomputable def ker1 (Q₁ Q₂ t e a b X : ℝ) : ℝ :=
  (Q₁ ^ 2 * t * (a - 1) * (a + 5) + Q₂ ^ 2 * t * (b - 1) * (b + 5) + 4 * Q₁ * Q₂ * ((a - 1) +
    (b - 1)) - 8 * t * e) / (2 * Q₁ * Q₂ * (Q₁ ^ 2 + 2 * Q₁ * Q₂ * t + Q₂ ^ 2) * e) + X * (8 * (t
    * t - 1) / (Q₁ ^ 2 + 2 * Q₁ * Q₂ * t + Q₂ ^ 2) - 4 / e)

/-- The kernel `T_2` as a rational function of its roots and its angle term. -/
noncomputable def ker2 (Q₁ Q₂ t e a _b X : ℝ) : ℝ :=
  (Q₁ * (a - 1) * (Q₁ * t * (a + 1) + 4 * Q₂ * (t * t - 1)) - 4 * t * e) / (Q₁ * Q₂ * (Q₁ ^ 2 +
    2 * Q₁ * Q₂ * t + Q₂ ^ 2) * e) + X * 8 * (t * t - 1) * (2 * e - Q₂ ^ 2) / ((Q₁ ^ 2 + 2 * Q₁ *
    Q₂ * t + Q₂ ^ 2) * e)

/-- The kernel `T_3` as a rational function of its roots and its angle term. -/
noncomputable def ker3 (Q₁ Q₂ t e a b X : ℝ) : ℝ :=
  (-2 * ((a - 1) + (b - 1)) / e - Q₁ * t * (a - 1) * (a + 7) / (2 * Q₂ * e) + 8 * t / (Q₁ * Q₂)
    - Q₂ * t * (b - 1) * (b + 7) / (2 * Q₁ * e) - Q₁ ^ 2 * (a - 1) / (Q₂ ^ 2 * e) - Q₂ ^ 2 * (b -
    1) / (Q₁ ^ 2 * e) + 2 / Q₁ ^ 2 + 2 / Q₂ ^ 2) / (Q₁ ^ 2 + 2 * Q₁ * Q₂ * t + Q₂ ^ 2) + X * (4 /
    e - 8 * t / (Q₁ * Q₂))

/-- The kernel `T_4` as a rational function of its roots and its angle term. -/
noncomputable def ker4 (Q₁ Q₂ t e a b X : ℝ) : ℝ :=
  (4 * (t * t * (a - 1) + (b - 1)) / e - Q₁ * t * (a - 5) * (a - 1) / (Q₂ * e) + 4 * t / (Q₁ *
    Q₂) - Q₂ * t * (b - 3) * (b - 1) / (Q₁ * e) + 2 * Q₂ ^ 2 * (b - 1) / (Q₁ ^ 2 * e) - 4 / Q₁ ^
    2 + X * (-8 * Q₂ ^ 2 * t * t / e - 16 * Q₂ * Q₁ * t / e - 8 * Q₁ ^ 2 / e + 16 * Q₂ * t / Q₁ +
    16)) / (Q₁ ^ 2 + 2 * Q₁ * Q₂ * t + Q₂ ^ 2)

/-- The kernel `T_5` as a rational function of its roots and its angle term. -/
noncomputable def ker5 (Q₁ Q₂ t e a b X : ℝ) : ℝ :=
  (Q₁ ^ 2 * ((t * t * (a - 1) * (a + 3) + 4 * ((a - 1) + (b - 1))) / (2 * e) - 4 / Q₂ ^ 2) - Q₂
    ^ 2 * t * t * (b - 5) * (b - 1) / (2 * e) + Q₁ ^ 3 * t * (a - 1) * (a + 5) / (Q₂ * e) + Q₁ *
    (Q₂ * t * (a + 5 * b - 6) / e - 12 * t / Q₂) + 2 * Q₁ ^ 4 * (a - 1) / (Q₂ ^ 2 * e) - 4 * t *
    t + X * (Q₁ * (8 * Q₂ * (t ^ 3 + t) - 2 * Q₂ ^ 3 * t / e) + Q₁ ^ 2 * (32 * t * t - 4 * Q₂ ^ 2
    * (t * t + 1) / e) + Q₁ ^ 3 * (16 * t / Q₂ - 10 * Q₂ * t / e) - 4 * Q₁ ^ 4 / e)) / (Q₁ ^ 2 +
    2 * Q₁ * Q₂ * t + Q₂ ^ 2)

/-- The kernel `T_6` as a rational function of its roots and its angle term. -/
noncomputable def ker6 (Q₁ Q₂ t e a b X : ℝ) : ℝ :=
  (Q₁ ^ 2 * (t * t * ((a - 22) * a - 8 * b + 29) + 2 * (-5 * a + b + 4)) / (2 * e) + Q₁ * (Q₂ *
    t * (2 * t * t * ((b - 3) ^ 2 - 4 * a) - 26 * a + b * (b - 12) + 37) / (2 * e) - 4 * t / Q₂)
    + Q₂ ^ 2 * (t * t * (-8 * a + b * (5 * b - 26) + 29) - 4 * (a + 2 * b - 3)) / (2 * e) + Q₁ ^
    3 * t * (a - 9) * (a - 1) / (2 * Q₂ * e) + Q₂ ^ 3 * t * (b - 9) * (b - 1) / (Q₁ * e) + 8 * Q₂
    * t / Q₁ - 2 * Q₂ ^ 4 * (b - 1) / (Q₁ ^ 2 * e) + 4 * Q₂ ^ 2 / Q₁ ^ 2 + X * (Q₂ * Q₁ ^ 3 * (8
    * t ^ 3 + 22 * t) / e + Q₁ ^ 4 * (8 * t * t - 2) / e + Q₁ ^ 2 * (Q₂ ^ 2 * (36 * t * t + 18) /
    e - 8 * (t * t + 1)) + Q₂ ^ 4 * (8 * t * t + 4) / e + Q₁ * (Q₂ ^ 3 * (8 * t ^ 3 + 34 * t) / e
    - 8 * Q₂ * t * (t * t + 5)) - 16 * Q₂ ^ 2 * (2 * t * t + 1) - 16 * Q₂ ^ 3 * t / Q₁)) / (Q₁ ^
    2 + 2 * Q₁ * Q₂ * t + Q₂ ^ 2)

/-- The kernel `T_7` as a rational function of its roots and its angle term. -/
noncomputable def ker7 (Q₁ Q₂ t e a b X : ℝ) : ℝ :=
  (Q₁ ^ 2 * (2 * ((a - 1) + (b - 1)) - t * t * ((a + 10) * a + 8 * b - 19)) / (2 * e) + Q₁ *
    (Q₂ * t * (2 * t * t * (b - 5) * (b - 1) - 2 * a + b * (b + 4) - 3) / (2 * e) - 4 * t / Q₂) +
    Q₂ ^ 2 * t * t * (b - 5) * (b - 1) / (2 * e) + Q₁ ^ 3 * t * (a - 9) * (a - 1) / (2 * Q₂ * e)
    + 4 * t * t + X * (Q₂ * Q₁ ^ 3 * (8 * t ^ 3 + 6 * t) / e + Q₁ * (2 * Q₂ ^ 3 * t / e - 8 * Q₂
    * (t ^ 3 + t)) + Q₁ ^ 4 * (8 * t * t - 2) / e + Q₁ ^ 2 * (2 * Q₂ ^ 2 * (6 * t * t - 1) / e -
    8 * (t * t + 1)))) / (Q₁ ^ 2 + 2 * Q₁ * Q₂ * t + Q₂ ^ 2)

/-- The kernel `T_8` as a rational function of its roots and its angle term. -/
noncomputable def ker8 (Q₁ Q₂ t e a b X : ℝ) : ℝ :=
  (Q₁ ^ 2 * (4 / Q₂ ^ 2 - 2 * (2 * t * t + 1) * ((a - 1) + (b - 1)) / e) + Q₁ * (4 * t / Q₂ - 4
    * Q₂ * t * (t * t + 1) * (b - 1) / e) - 6 * Q₁ ^ 3 * t * (a - 1) / (Q₂ * e) - 2 * Q₁ ^ 4 * (a
    - 1) / (Q₂ ^ 2 * e) + X * (Q₁ ^ 4 * (8 * t * t + 4) / e + Q₁ ^ 3 * (8 * Q₂ * t * (t * t + 2)
    / e - 16 * t / Q₂) + Q₁ ^ 2 * (Q₂ ^ 2 * (8 * t * t + 4) / e - 16 * t * t))) / (Q₁ ^ 2 + 2 *
    Q₁ * Q₂ * t + Q₂ ^ 2)

/-- The kernel `T_9` as a rational function of its roots and its angle term. -/
noncomputable def ker9 (Q₁ Q₂ t e a b X : ℝ) : ℝ :=
  (Q₁ ^ 2 + 2 * Q₁ * Q₂ * t + Q₂ ^ 2) * ((a - 1) / (Q₂ ^ 2 * e) + (b - 1) / (Q₁ ^ 2 * e) - 2 /
    (Q₁ ^ 2 * Q₂ ^ 2)) + X * (-2 * (Q₁ ^ 2 + 2 * Q₁ * Q₂ * t + Q₂ ^ 2) / e + 8 * Q₂ * t / Q₁ + 8
    * Q₁ * t / Q₂ + 8 * (t * t + 1))

/-- The kernel `T_10` as a rational function of its roots and its angle term. -/
noncomputable def ker10 (Q₁ Q₂ t e a b X : ℝ) : ℝ :=
  (-Q₁ ^ 2 * (t * t * (a - 1) * (a + 3) + 2 * ((a - 1) + (b - 1))) / e - Q₂ ^ 3 * t * (b - 1) *
    (b + 3) / (Q₁ * e) - Q₂ ^ 2 * (t * t * (b - 1) * (b + 3) + 2 * ((a - 1) + (b - 1))) / e - Q₁
    ^ 3 * t * (a - 1) * (a + 3) / (Q₂ * e) + Q₁ * (8 * t / Q₂ - Q₂ * t * ((a + 4) * a + b * (b +
    4) - 10) / e) + 8 * Q₂ * t / Q₁ + 8 * t * t + X * (-16 * (t * t - 1)) * (Q₁ ^ 2 + Q₁ * Q₂ * t
    + Q₂ ^ 2)) / (2 * (Q₁ ^ 2 + 2 * Q₁ * Q₂ * t + Q₂ ^ 2)) + X / 2 * (4 * Q₂ * Q₁ * t + 4 * Q₁ ^
    2 + 4 * Q₂ ^ 2) / e

/-- The kernel `T_11` as a rational function of its roots and its angle term. -/
noncomputable def ker11 (Q₁ Q₂ t e a b X : ℝ) : ℝ :=
  (Q₂ ^ 5 * t * (-6 * b + b * b + 5) + 8 * Q₁ ^ 5 * (-(a - 1) + 2 * Q₂ ^ 2 * (t * t + 1) * X) +
    4 * Q₂ * Q₁ ^ 4 * t * (-7 * (a - 1) + 2 * Q₂ ^ 2 * (2 * t * t + 9) * X) + 4 * Q₂ ^ 2 * Q₁ ^ 3
    * (2 * t * t * (-3 * a - b + 8 * Q₂ ^ 2 * X + 4) - 2 * ((a - 1) + (b - 1)) + 5 * Q₂ ^ 2 * X)
    + Q₂ ^ 3 * Q₁ ^ 2 * t * (8 * t * t * (-(a - 1) - (b - 1) + 2 * Q₂ ^ 2 * X) - 6 * a - a * a -
    28 * b + 16 * Q₂ ^ 2 * X + 35) + 2 * Q₂ ^ 4 * Q₁ * (t * t * (-10 * b + b * b + 9) - a - 3 * b
    + 2 * Q₂ ^ 2 * X + 4) - 8 * e * (-Q₂ ^ 3 * t + 2 * Q₁ ^ 3 * (2 * Q₂ ^ 2 * (4 * t * t * X + X)
    - 1) + Q₂ * Q₁ ^ 2 * t * (4 * Q₂ ^ 2 * (t * t + 3) * X - 5) + Q₂ ^ 2 * Q₁ * (2 * t * t * (Q₂
    ^ 2 * X - 1) + 2 * Q₂ ^ 2 * X - 1) + 8 * Q₂ * Q₁ ^ 4 * t * X)) / (2 * e * Q₁ * Q₂ ^ 2 * (Q₁ ^
    2 + 2 * Q₁ * Q₂ * t + Q₂ ^ 2))

/-- The kernel `T_12` as a rational function of its roots and its angle term. -/
noncomputable def ker12 (Q₁ Q₂ t e a b X : ℝ) : ℝ :=
  (Q₂ ^ 2 * t * (-(Q₁ ^ 2 + 2 * Q₁ * Q₂ * t + Q₂ ^ 2) * b * b + Q₂ ^ 2 * (6 * b - 5) - 8 * e) -
    2 * Q₂ * Q₁ ^ 3 * (t * t * (2 * a + 8 * X * e - 1) - 3 * a + b + 8 * X * e + 2) + Q₁ ^ 2 * t
    * (-2 * Q₂ ^ 2 * (4 * t * t - 5) * (a - b) + (Q₁ ^ 2 + 2 * Q₁ * Q₂ * t + Q₂ ^ 2) * a * a + 8
    * e + 8 * Q₂ ^ 4 * (2 * t * t - 3) * X) + 2 * Q₂ ^ 3 * Q₁ * (t * t * (2 * b + 8 * X * e - 1)
    + a - 3 * b + 8 * X * e - 2 * Q₂ ^ 2 * X + 2) + Q₁ ^ 4 * t * (-6 * a - 8 * Q₂ ^ 2 * (2 * t *
    t - 3) * X + 5) + 4 * Q₂ * Q₁ ^ 5 * X) / (4 * e * Q₁ * Q₂ * (Q₁ ^ 2 + 2 * Q₁ * Q₂ * t + Q₂ ^
    2))

/-! ### The leading kernels -/

/-- The coefficient of `m²` in `T_1`. -/
noncomputable def lead1 (_Q₁ _Q₂ _t : ℝ) : ℝ :=
  0

/-- The coefficient of `m²` in `T_2`. -/
noncomputable def lead2 (Q₁ Q₂ t : ℝ) : ℝ :=
  -8 * (-3 * Q₁ + Q₂ * t) * (t - 1) * (t + 1) / (Q₁ ^ 3 * Q₂ ^ 2 * (Q₁ ^ 2 + 2 * Q₁ * Q₂ * t +
    Q₂ ^ 2))

/-- The coefficient of `m²` in `T_3`. -/
noncomputable def lead3 (Q₁ Q₂ t : ℝ) : ℝ :=
  -2 * (3 * Q₁ ^ 2 * t + 4 * Q₁ * Q₂ * t ^ 2 + 2 * Q₁ * Q₂ + 3 * Q₂ ^ 2 * t) / (Q₁ ^ 3 * Q₂ ^ 3
    * (Q₁ ^ 2 + 2 * Q₁ * Q₂ * t + Q₂ ^ 2))

/-- The coefficient of `m²` in `T_4`. -/
noncomputable def lead4 (Q₁ Q₂ t : ℝ) : ℝ :=
  -4 * (Q₁ + Q₂ * t) * (2 * t ^ 2 - 5) / (Q₁ ^ 3 * Q₂ ^ 2 * (Q₁ ^ 2 + 2 * Q₁ * Q₂ * t + Q₂ ^
    2))

/-- The coefficient of `m²` in `T_5`. -/
noncomputable def lead5 (Q₁ Q₂ t : ℝ) : ℝ :=
  4 * (3 * Q₁ ^ 2 * t + 5 * Q₁ * Q₂ * t ^ 2 + Q₁ * Q₂ + Q₂ ^ 2 * t ^ 3 + 2 * Q₂ ^ 2 * t) / (Q₁
    * Q₂ ^ 3 * (Q₁ ^ 2 + 2 * Q₁ * Q₂ * t + Q₂ ^ 2))

/-- The coefficient of `m²` in `T_6`. -/
noncomputable def lead6 (Q₁ Q₂ t : ℝ) : ℝ :=
  4 * (3 * Q₁ ^ 4 * t ^ 3 - 3 * Q₁ ^ 4 * t + 2 * Q₁ ^ 3 * Q₂ * t ^ 4 - Q₁ ^ 3 * Q₂ * t ^ 2 - 4
    * Q₁ ^ 3 * Q₂ + 3 * Q₁ ^ 2 * Q₂ ^ 2 * t ^ 3 - 12 * Q₁ ^ 2 * Q₂ ^ 2 * t + 2 * Q₁ * Q₂ ^ 3 * t
    ^ 4 - 5 * Q₁ * Q₂ ^ 3 * t ^ 2 - 6 * Q₁ * Q₂ ^ 3 + 2 * Q₂ ^ 4 * t ^ 3 - 5 * Q₂ ^ 4 * t) / (Q₁
    ^ 3 * Q₂ ^ 3 * (Q₁ ^ 2 + 2 * Q₁ * Q₂ * t + Q₂ ^ 2))

/-- The coefficient of `m²` in `T_7`. -/
noncomputable def lead7 (Q₁ Q₂ t : ℝ) : ℝ :=
  4 * (3 * Q₁ ^ 2 * t ^ 3 - 3 * Q₁ ^ 2 * t + 2 * Q₁ * Q₂ * t ^ 4 - 4 * Q₁ * Q₂ * t ^ 2 - Q₁ *
    Q₂ - Q₂ ^ 2 * t ^ 3 - 2 * Q₂ ^ 2 * t) / (Q₁ * Q₂ ^ 3 * (Q₁ ^ 2 + 2 * Q₁ * Q₂ * t + Q₂ ^ 2))

/-- The coefficient of `m²` in `T_8`. -/
noncomputable def lead8 (Q₁ Q₂ t : ℝ) : ℝ :=
  4 * (2 * Q₁ * t ^ 3 - 5 * Q₁ * t + 2 * Q₂ * t ^ 4 - 4 * Q₂ * t ^ 2 - Q₂) / (Q₂ ^ 3 * (Q₁ ^ 2
    + 2 * Q₁ * Q₂ * t + Q₂ ^ 2))

/-- The coefficient of `m²` in `T_9`. -/
noncomputable def lead9 (Q₁ Q₂ t : ℝ) : ℝ :=
  2 * (3 * Q₁ ^ 2 * t + 2 * Q₁ * Q₂ * t ^ 2 + 4 * Q₁ * Q₂ + 3 * Q₂ ^ 2 * t) / (Q₁ ^ 3 * Q₂ ^ 3)

/-- The coefficient of `m²` in `T_10`. -/
noncomputable def lead10 (Q₁ Q₂ t : ℝ) : ℝ :=
  -4 * (t - 1) * (t + 1) * (Q₁ ^ 2 + Q₁ * Q₂ * t + Q₂ ^ 2) / (Q₁ ^ 2 * Q₂ ^ 2 * (Q₁ ^ 2 + 2 *
    Q₁ * Q₂ * t + Q₂ ^ 2))

/-- The coefficient of `m²` in `T_11`. -/
noncomputable def lead11 (Q₁ Q₂ t : ℝ) : ℝ :=
  4 * (2 * Q₁ ^ 3 * t ^ 3 - 8 * Q₁ ^ 3 * t + 2 * Q₁ ^ 2 * Q₂ * t ^ 4 - 12 * Q₁ ^ 2 * Q₂ * t ^ 2
    - 5 * Q₁ ^ 2 * Q₂ - 12 * Q₁ * Q₂ ^ 2 * t + 2 * Q₂ ^ 3 * t ^ 4 - 2 * Q₂ ^ 3 * t ^ 2 - 3 * Q₂ ^
    3) / (Q₁ ^ 2 * Q₂ ^ 3 * (Q₁ ^ 2 + 2 * Q₁ * Q₂ * t + Q₂ ^ 2))

/-- The coefficient of `m²` in `T_12`. -/
noncomputable def lead12 (Q₁ Q₂ t : ℝ) : ℝ :=
  -2 * (Q₁ - Q₂) * (Q₁ + Q₂) * (2 * t ^ 4 + 1) / (Q₁ ^ 2 * Q₂ ^ 2 * (Q₁ ^ 2 + 2 * Q₁ * Q₂ * t +
    Q₂ ^ 2))

/-! ### The lepton loop functions -/

/-- `1 + s₁ x y + s₂ x z + s₃ y z` with `z = 1 - x - y`. -/
noncomputable def denA (s₁ s₂ s₃ x y : ℝ) : ℝ :=
  1 + s₁ * (x * y) + s₂ * (x * (1 - x - y)) + s₃ * (y * (1 - x - y))

/-- `1 + s₁ x (1 - x) + s₂ y (1 - y)`. -/
noncomputable def denB (s₁ s₂ x y : ℝ) : ℝ := 1 + s₁ * (x * (1 - x)) + s₂ * (y * (1 - y))

/-- The loop integrand of the first kind. -/
noncomputable def loopP (s₁ s₂ s₃ x y : ℝ) : ℝ :=
  -16 * x * (1 - x - y) / denA s₁ s₃ s₂ x y ^ 2 -
    16 * x * y * (1 - 2 * x) * (1 - 2 * y) / (denA s₁ s₃ s₂ x y * denB s₃ s₂ x y)

/-- The loop integrand of the fourth kind. -/
noncomputable def loopQ (s₁ s₂ s₃ x y : ℝ) : ℝ :=
  -32 * x * y * (1 - 2 * x) * (x + y) * (1 - x - y) ^ 2 * (s₁ - s₂ + s₃) /
      denA s₃ s₁ s₂ x y ^ 3 -
    32 * (1 - x) * x * (x + y) * (1 - x - y) / denA s₃ s₁ s₂ x y ^ 2 -
    32 * x * y * (1 - 2 * x) * (1 - 2 * y) / (denA s₃ s₁ s₂ x y * denB s₁ s₂ x y)

/-- The loop integrand of the seventh kind. -/
noncomputable def loopR (s₁ s₂ s₃ x y : ℝ) : ℝ :=
  -64 * x * y ^ 2 * (1 - x - y) * (1 - 2 * x) * (1 - y) / denA s₁ s₃ s₂ x y ^ 3

/-- The loop integrand of the seventeenth kind. -/
noncomputable def loopS (s₁ s₂ s₃ x y : ℝ) : ℝ :=
  -32 * x ^ 2 * y ^ 2 * (1 - 2 * x) * (1 - 2 * y) / (denA s₃ s₁ s₂ x y ^ 2 * denB s₁ s₂ x y)

/-- The loop integrand of the thirty-ninth kind. -/
noncomputable def loopT (s₁ s₂ s₃ x y : ℝ) : ℝ :=
  64 * x * y * (1 - x - y) *
    ((2 * x - 1) * y ^ 2 + x * y * (2 * x - 3) + x * (1 - x) + y) / denA s₁ s₃ s₂ x y ^ 3

/-- The loop integrand of the fifty-fourth kind. -/
noncomputable def loopU (s₁ s₂ s₃ x y : ℝ) : ℝ :=
  -16 * x * y * (1 - x - y) * (1 - 2 * x) * (1 - 2 * y) * (x - y) /
      (denA s₃ s₁ s₂ x y * denB s₁ s₂ x y) * (1 / denA s₃ s₁ s₂ x y + 1 / denB s₁ s₂ x y)

/-- The twelve loop integrands at the squares `s₁, s₂, s₃` of the photon momenta. -/
noncomputable def loopInt (s₁ s₂ s₃ x y : ℝ) : Fin 12 → ℝ :=
  ![loopP s₁ s₂ s₃ x y, loopP s₁ s₃ s₂ x y, loopQ s₁ s₂ s₃ x y, loopQ s₁ s₃ s₂ x y,
    loopR s₁ s₂ s₃ x y, loopR s₃ s₁ s₂ x y, loopR s₁ s₃ s₂ x y, loopS s₃ s₂ s₁ x y,
    loopS s₁ s₂ s₃ x y, loopT s₁ s₂ s₃ x y, -loopU s₁ s₃ s₂ x y, loopU s₁ s₂ s₃ x y]

/-- The square `Q₃²` of the third photon momentum. -/
noncomputable def thirdSq (Q₁ Q₂ t : ℝ) : ℝ := Q₁ ^ 2 + 2 * Q₁ * Q₂ * t + Q₂ ^ 2

/-- The twelve loop functions. -/
noncomputable def loopFun (Q₁ Q₂ t : ℝ) (i : Fin 12) : ℝ :=
  ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..(1 - x),
    loopInt (Q₁ ^ 2) (Q₂ ^ 2) (thirdSq Q₁ Q₂ t) x y i

/-! ### The kernels and the integrals -/

/-- The twelve electron kernels. -/
noncomputable def kernel (Q₁ Q₂ t m : ℝ) : Fin 12 → ℝ :=
  let e := m ^ 2
  let a := root Q₁ m
  let b := root Q₂ m
  let X := angleTerm Q₁ Q₂ t m
  ![ker1 Q₁ Q₂ t e a b X, ker2 Q₁ Q₂ t e a b X, ker3 Q₁ Q₂ t e a b X, ker4 Q₁ Q₂ t e a b X,
    ker5 Q₁ Q₂ t e a b X, ker6 Q₁ Q₂ t e a b X, ker7 Q₁ Q₂ t e a b X, ker8 Q₁ Q₂ t e a b X,
    ker9 Q₁ Q₂ t e a b X, ker10 Q₁ Q₂ t e a b X, ker11 Q₁ Q₂ t e a b X, ker12 Q₁ Q₂ t e a b X]

/-- The twelve leading kernels. -/
noncomputable def leadKernel (Q₁ Q₂ t : ℝ) : Fin 12 → ℝ :=
  ![lead1 Q₁ Q₂ t, lead2 Q₁ Q₂ t, lead3 Q₁ Q₂ t, lead4 Q₁ Q₂ t, lead5 Q₁ Q₂ t, lead6 Q₁ Q₂ t,
    lead7 Q₁ Q₂ t, lead8 Q₁ Q₂ t, lead9 Q₁ Q₂ t, lead10 Q₁ Q₂ t, lead11 Q₁ Q₂ t, lead12 Q₁ Q₂ t]

/-- The domain `Q₁, Q₂ > 0`, `-1 < t < 1`. -/
def domain : Set (ℝ × ℝ × ℝ) := Ioi 0 ×ˢ Ioi 0 ×ˢ Ioo (-1) 1

/-- The weight `√(1 - t²) Q₁³ Q₂³`. -/
noncomputable def weight (Q₁ Q₂ t : ℝ) : ℝ := √(1 - t ^ 2) * Q₁ ^ 3 * Q₂ ^ 3

/-- The light-by-light integral at electron mass `m`, in units of the lepton mass. -/
noncomputable def lblMaster (m : ℝ) : ℝ :=
  1 / (24 * Real.pi) * ∫ q in domain, weight q.1 q.2.1 q.2.2 *
    ∑ i, kernel q.1 q.2.1 q.2.2 m i * loopFun q.1 q.2.1 q.2.2 i

/-- The coefficient of `m²` of the light-by-light integral. -/
noncomputable def lblLead : ℝ :=
  1 / (24 * Real.pi) * ∫ q in domain, weight q.1 q.2.1 q.2.2 *
    ∑ i, leadKernel q.1 q.2.1 q.2.2 i * loopFun q.1 q.2.1 q.2.2 i

end QED.TotalProof.Lbl

end
