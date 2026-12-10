/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI1SecondPhoton
public import QED.ThreeLoopE.SetEMastersI1ThirdData

/-!
# Affine factors in the last photon

Record the affine coefficients of the last-photon logarithms and rational
weights. Numerator and denominator roots can coincide only on the explicit
electron loci identified below.
-/

public section

namespace QED.ThreeLoopE

/-- A table of the constant and linear coefficients in the last photon parameter. -/
@[expose] def i1LastAffine (y : Fin 8 → ℝ) (i : Fin 14) : ℝ × ℝ :=
  ![
    (y 0 * y 2 + y 0 * y 3 + y 0 * y 4 + y 1 * y 2 + y 1 * y 3 + y 1 * y 4 + y 2 * y 3 + y 2 *
      y 4,
      y 0 + y 1 + y 2),
    (y 2 + y 3 + y 4,
      1),
    (y 0 * y 1 * y 2 + y 0 * y 1 * y 3 + y 0 * y 1 * y 4 + y 0 * y 2 * y 4 + y 0 * y 3 * y 4 +
      y 1 * y 2 * y 3 + y 1 * y 3 * y 4 + y 2 * y 3 * y 4,
      y 0 * y 1 + y 0 * y 2 + y 0 * y 3 + y 1 * y 3 + y 2 * y 3),
    (y 1 * y 2 + y 1 * y 3 + y 1 * y 4 + y 2 * y 4 + y 3 * y 4,
      y 1 + y 2 + y 3),
    (y 0 ^ 2 * y 2 + y 0 ^ 2 * y 3 + y 0 ^ 2 * y 4 + 2 * y 0 * y 1 * y 2 + 2 * y 0 * y 1 * y 3
      + 2 * y 0 * y 1 * y 4 + y 0 * y 2 ^ 2 + 2 * y 0 * y 2 * y 3 + 2 * y 0 * y 2 * y 4 + y 0 *
      y 3 ^ 2 + 2 * y 0 * y 3 * y 4 + y 0 * y 4 ^ 2 + y 1 ^ 2 * y 2 + y 1 ^ 2 * y 3 + y 1 ^ 2 *
      y 4 + y 1 * y 2 ^ 2 + 2 * y 1 * y 2 * y 3 + 2 * y 1 * y 2 * y 4 + y 1 * y 3 ^ 2 + 2 * y 1
      * y 3 * y 4 + y 1 * y 4 ^ 2 + y 2 ^ 2 * y 3 + y 2 ^ 2 * y 4 + y 2 * y 3 ^ 2 + 2 * y 2 * y
      3 * y 4 + y 2 * y 4 ^ 2,
      y 0 ^ 2 + 2 * y 0 * y 1 + 2 * y 0 * y 2 + y 1 ^ 2 + 2 * y 1 * y 2 + y 2 ^ 2),
    (y 2 ^ 2 + 2 * y 2 * y 3 + 2 * y 2 * y 4 + y 3 ^ 2 + 2 * y 3 * y 4 + y 4 ^ 2,
      0),
    (y 0 ^ 2 * y 1 * y 2 + y 0 ^ 2 * y 1 * y 3 + y 0 ^ 2 * y 1 * y 4 + y 0 ^ 2 * y 2 * y 4 + y
      0 ^ 2 * y 3 * y 4 + y 0 * y 1 ^ 2 * y 2 + y 0 * y 1 ^ 2 * y 3 + y 0 * y 1 ^ 2 * y 4 + y 0
      * y 1 * y 2 ^ 2 + 2 * y 0 * y 1 * y 2 * y 3 + 2 * y 0 * y 1 * y 2 * y 4 + y 0 * y 1 * y 3
      ^ 2 + 4 * y 0 * y 1 * y 3 * y 4 + y 0 * y 1 * y 4 ^ 2 + y 0 * y 2 ^ 2 * y 4 + 2 * y 0 * y
      2 * y 3 * y 4 + y 0 * y 2 * y 4 ^ 2 + y 0 * y 3 ^ 2 * y 4 + y 0 * y 3 * y 4 ^ 2 + y 1 ^ 2
      * y 2 * y 3 + y 1 ^ 2 * y 3 * y 4 + y 1 * y 2 ^ 2 * y 3 + y 1 * y 2 * y 3 ^ 2 + 2 * y 1 *
      y 2 * y 3 * y 4 + y 1 * y 3 ^ 2 * y 4 + y 1 * y 3 * y 4 ^ 2 + y 2 ^ 2 * y 3 * y 4 + y 2 *
      y 3 ^ 2 * y 4 + y 2 * y 3 * y 4 ^ 2,
      y 0 ^ 2 * y 1 + y 0 ^ 2 * y 2 + y 0 ^ 2 * y 3 + y 0 * y 1 ^ 2 + 2 * y 0 * y 1 * y 2 + 2 *
      y 0 * y 1 * y 3 + y 0 * y 2 ^ 2 + 2 * y 0 * y 2 * y 3 + y 0 * y 3 ^ 2 + y 1 ^ 2 * y 3 + 2
      * y 1 * y 2 * y 3 + y 1 * y 3 ^ 2 + y 2 ^ 2 * y 3 + y 2 * y 3 ^ 2),
    (y 1 ^ 2 * y 2 + y 1 ^ 2 * y 3 + y 1 ^ 2 * y 4 + y 1 * y 2 ^ 2 + 2 * y 1 * y 2 * y 3 + 2 *
      y 1 * y 2 * y 4 + y 1 * y 3 ^ 2 + 2 * y 1 * y 3 * y 4 + y 1 * y 4 ^ 2 + y 2 ^ 2 * y 4 + 2
      * y 2 * y 3 * y 4 + y 2 * y 4 ^ 2 + y 3 ^ 2 * y 4 + y 3 * y 4 ^ 2,
      y 1 ^ 2 + 2 * y 1 * y 2 + 2 * y 1 * y 3 + y 2 ^ 2 + 2 * y 2 * y 3 + y 3 ^ 2),
    (-y 0 * y 2 * y 4 + y 1 * y 2 * y 3,
      y 0 * y 3 + y 1 * y 3 + y 2 * y 3),
    (y 1 * y 2 + y 1 * y 3 + y 1 * y 4,
      y 1 + y 2 + y 3),
    (y 1 * y 2 + y 1 * y 3 + y 1 * y 4 + y 2 * y 4,
      y 1 + y 2),
    (y 0 * y 2 + y 0 * y 3 + y 0 * y 4 + y 1 * y 2 + y 1 * y 3 + y 1 * y 4,
      y 0 + y 1 + y 2),
    (y 0 * y 1 * y 2 + y 0 * y 1 * y 3 + y 0 * y 1 * y 4 + y 0 * y 2 * y 4 + y 0 * y 3 * y 4 +
      y 1 * y 3 * y 4,
      y 0 * y 1 + y 0 * y 2 + y 0 * y 3),
    (y 0 * y 1 * y 2 + y 0 * y 1 * y 3 + y 0 * y 1 * y 4 + y 1 ^ 2 * y 2 + y 1 ^ 2 * y 3 + y 1
      ^ 2 * y 4 + y 1 * y 2 ^ 2 + 2 * y 1 * y 2 * y 3 + 2 * y 1 * y 2 * y 4 + y 1 * y 3 ^ 2 + 2
      * y 1 * y 3 * y 4 + y 1 * y 4 ^ 2 + y 2 ^ 2 * y 4 + y 2 * y 3 * y 4 + y 2 * y 4 ^ 2,
      y 0 * y 1 + y 0 * y 2 + y 0 * y 3 + y 1 ^ 2 + 2 * y 1 * y 2 + y 1 * y 3 + y 2 ^ 2 + y 2 *
      y 3)] i

/-- The fourteen quantities whose affine coefficients are stored in the table. -/
@[expose] def i1LastOriginal (y : Fin 8 → ℝ) (i : Fin 14) : ℝ :=
  ![(i1RawA y).1, (i1RawA y).2, (i1RawB y).1, (i1RawB y).2,
    (i1RawC y).1, (i1RawC y).2, (i1RawD y).1, (i1RawD y).2,
    (i1RawQ y).1, (i1RawQ y).2, i1CenterFactor1 y,
    i1CenterFactor2 y, i1CenterFactor3 y, i1CenterFactor4 y] i

/-- The table evaluates every coefficient along the last photon. -/
theorem i1LastOriginal_update (y : Fin 8 → ℝ) (i : Fin 14) (t : ℝ) :
    i1LastOriginal (Function.update y 7 t) i = i1AffineAt (i1LastAffine y i) t := by
  fin_cases i <;>
    norm_num [i1LastOriginal, i1LastAffine, i1AffineAt, i1RawA, i1RawB, i1RawC, i1RawD, i1RawQ,
      i1CenterFactor1, i1CenterFactor2, i1CenterFactor3, i1CenterFactor4, Function.update] <;> ring

/-- All intercepts other than the numerator intercept are strictly positive. -/
theorem i1LastAffine_intercept_pos {y : Fin 8 → ℝ} (h0 : 0 < y 0) (h1 : 0 < y 1)
    (h2 : 0 < y 2) (h3 : 0 < y 3) (h4 : 0 < y 4) (i : Fin 14) (hi : i ≠ 8) :
    0 < (i1LastAffine y i).1 := by
  fin_cases i <;> (try contradiction) <;> simp [i1LastAffine] <;> positivity

/-- All slopes are strictly positive except the constant slope of the third denominator. -/
theorem i1LastAffine_slope_pos {y : Fin 8 → ℝ} (h0 : 0 < y 0) (h1 : 0 < y 1)
    (h2 : 0 < y 2) (h3 : 0 < y 3) (_h4 : 0 < y 4) (i : Fin 14) (hi : i ≠ 5) :
    0 < (i1LastAffine y i).2 := by
  fin_cases i <;> (try contradiction) <;> simp [i1LastAffine] <;> positivity

/-- The slope in the last photon of the third denominator's linear coefficient vanishes. -/
theorem i1LastAffine_five_slope (y : Fin 8 → ℝ) : (i1LastAffine y 5).2 = 0 := by
  rfl

/-- The first polynomial whose zeros can cause the last-photon poles to coincide. -/
@[expose] def i1LastCollisionA (y : Fin 8 → ℝ) : ℝ :=
  y 0 * y 2 + y 0 * y 3 - y 1 * y 4 - y 2 * y 4
/-- The second polynomial whose zeros can cause the last-photon poles to coincide. -/
@[expose] def i1LastCollisionB (y : Fin 8 → ℝ) : ℝ :=
  y 0 * y 4 - y 1 * y 3
private theorem i1LastCross_8_9 (y : Fin 8 → ℝ) :
    (i1LastAffine y 8).1 * (i1LastAffine y 9).2 -
      (i1LastAffine y 9).1 * (i1LastAffine y 8).2 =
      -((y 1 * y 3 + y 1 * y 4 + y 2 * y 4) *
      (y 0 * y 2 + y 0 * y 3 + y 1 * y 3)) := by
  norm_num [i1LastAffine, i1LastCollisionA, i1LastCollisionB]
  ring

private theorem i1LastCross_8_10 (y : Fin 8 → ℝ) :
    (i1LastAffine y 8).1 * (i1LastAffine y 10).2 -
      (i1LastAffine y 10).1 * (i1LastAffine y 8).2 =
      -((y 1 * y 3 + y 1 * y 4 + y 2 * y 4) *
      (y 0 * y 2 + y 0 * y 3 + y 1 * y 3 + y 2 * y 3)) := by
  norm_num [i1LastAffine, i1LastCollisionA, i1LastCollisionB]
  ring

private theorem i1LastCross_8_11 (y : Fin 8 → ℝ) :
    (i1LastAffine y 8).1 * (i1LastAffine y 11).2 -
      (i1LastAffine y 11).1 * (i1LastAffine y 8).2 =
      -((y 3 + y 4) *
      (y 0 + y 1 + y 2) *
      (y 0 * y 2 + y 0 * y 3 + y 1 * y 3)) := by
  norm_num [i1LastAffine, i1LastCollisionA, i1LastCollisionB]
  ring

private theorem i1LastCross_8_12 (y : Fin 8 → ℝ) :
    (i1LastAffine y 8).1 * (i1LastAffine y 12).2 -
      (i1LastAffine y 12).1 * (i1LastAffine y 8).2 =
      -((y 0 * y 2 + y 0 * y 3 + y 1 * y 3) *
      (y 0 * y 1 * y 3 + y 0 * y 1 * y 4 + y 0 * y 2 * y 4 + y 0 * y 3 * y 4 + y 1 * y 3
        * y 4 + y 2 * y 3 * y 4)) := by
  norm_num [i1LastAffine, i1LastCollisionA, i1LastCollisionB]
  ring

private theorem i1LastCross_8_13 (y : Fin 8 → ℝ) :
    (i1LastAffine y 8).1 * (i1LastAffine y 13).2 -
      (i1LastAffine y 13).1 * (i1LastAffine y 8).2 =
      -((y 1 * y 3 + y 1 * y 4 + y 2 * y 4) *
      (y 0 + y 1 + y 2) *
      (y 0 * y 2 + y 0 * y 3 + y 1 * y 3 + y 2 * y 3 + y 3 ^ 2 + y 3 * y 4)) := by
  norm_num [i1LastAffine, i1LastCollisionA, i1LastCollisionB]
  ring

private theorem i1LastCross_9_10 (y : Fin 8 → ℝ) :
    (i1LastAffine y 9).1 * (i1LastAffine y 10).2 -
      (i1LastAffine y 10).1 * (i1LastAffine y 9).2 =
      -((y 2 + y 3) *
      (y 1 * y 3 + y 1 * y 4 + y 2 * y 4)) := by
  norm_num [i1LastAffine, i1LastCollisionA, i1LastCollisionB]
  ring

private theorem i1LastCross_9_11 (y : Fin 8 → ℝ) :
    (i1LastAffine y 9).1 * (i1LastAffine y 11).2 -
      (i1LastAffine y 11).1 * (i1LastAffine y 9).2 =
      -((y 2 + y 3 + y 4) *
      (y 0 * y 2 + y 0 * y 3 + y 1 * y 3)) := by
  norm_num [i1LastAffine, i1LastCollisionA, i1LastCollisionB]
  ring

private theorem i1LastCross_9_12 (y : Fin 8 → ℝ) :
    (i1LastAffine y 9).1 * (i1LastAffine y 12).2 -
      (i1LastAffine y 12).1 * (i1LastAffine y 9).2 =
      -((y 4) *
      (y 1 + y 2 + y 3) *
      (y 0 * y 2 + y 0 * y 3 + y 1 * y 3)) := by
  norm_num [i1LastAffine, i1LastCollisionA, i1LastCollisionB]
  ring

private theorem i1LastCross_9_13 (y : Fin 8 → ℝ) :
    (i1LastAffine y 9).1 * (i1LastAffine y 13).2 -
      (i1LastAffine y 13).1 * (i1LastAffine y 9).2 =
      -((y 2 + y 3 + y 4) *
      (y 1 + y 2 + y 3) *
      (y 1 * y 3 + y 1 * y 4 + y 2 * y 4)) := by
  norm_num [i1LastAffine, i1LastCollisionA, i1LastCollisionB]
  ring

private theorem i1LastCross_10_11 (y : Fin 8 → ℝ) :
    (i1LastAffine y 10).1 * (i1LastAffine y 11).2 -
      (i1LastAffine y 11).1 * (i1LastAffine y 10).2 =
      -((y 2) *
      i1LastCollisionA y) := by
  norm_num [i1LastAffine, i1LastCollisionA, i1LastCollisionB]
  ring

private theorem i1LastCross_10_12 (y : Fin 8 → ℝ) :
    (i1LastAffine y 10).1 * (i1LastAffine y 12).2 -
      (i1LastAffine y 12).1 * (i1LastAffine y 10).2 =
      (y 1) *
      (y 3) *
      i1LastCollisionA y := by
  norm_num [i1LastAffine, i1LastCollisionA, i1LastCollisionB]
  ring

private theorem i1LastCross_10_13 (y : Fin 8 → ℝ) :
    (i1LastAffine y 10).1 * (i1LastAffine y 13).2 -
      (i1LastAffine y 13).1 * (i1LastAffine y 10).2 =
      (y 1 * y 3 + y 1 * y 4 + y 2 * y 4) *
      i1LastCollisionA y := by
  norm_num [i1LastAffine, i1LastCollisionA, i1LastCollisionB]
  ring

private theorem i1LastCross_11_12 (y : Fin 8 → ℝ) :
    (i1LastAffine y 11).1 * (i1LastAffine y 12).2 -
      (i1LastAffine y 12).1 * (i1LastAffine y 11).2 =
      i1LastCollisionA y *
      (y 0 * y 2 + y 0 * y 3 + y 1 * y 3) := by
  norm_num [i1LastAffine, i1LastCollisionA, i1LastCollisionB]
  ring

private theorem i1LastCross_11_13 (y : Fin 8 → ℝ) :
    (i1LastAffine y 11).1 * (i1LastAffine y 13).2 -
      (i1LastAffine y 13).1 * (i1LastAffine y 11).2 =
      (y 2 + y 3 + y 4) *
      (y 0 + y 1 + y 2) *
      i1LastCollisionA y := by
  norm_num [i1LastAffine, i1LastCollisionA, i1LastCollisionB]
  ring

private theorem i1LastCross_12_13 (y : Fin 8 → ℝ) :
    (i1LastAffine y 12).1 * (i1LastAffine y 13).2 -
      (i1LastAffine y 13).1 * (i1LastAffine y 12).2 =
      (y 1 + y 2 + y 3) *
      i1LastCollisionA y *
      i1LastCollisionB y := by
  norm_num [i1LastAffine, i1LastCollisionA, i1LastCollisionB]
  ring

private theorem i1LastCross_nonzero {y : Fin 8 → ℝ}
    (h0 : 0 < y 0) (h1 : 0 < y 1) (h2 : 0 < y 2) (h3 : 0 < y 3) (h4 : 0 < y 4)
    (hA : i1LastCollisionA y ≠ 0) (hB : i1LastCollisionB y ≠ 0)
    (i j : Fin 6) (hlt : i < j) :
    (i1LastAffine y (i.natAdd 8)).1 * (i1LastAffine y (j.natAdd 8)).2 -
      (i1LastAffine y (j.natAdd 8)).1 * (i1LastAffine y (i.natAdd 8)).2 ≠ 0 := by
  fin_cases i <;> fin_cases j <;> norm_num [Fin.lt_def] at hlt
  · change (i1LastAffine y 8).1 * (i1LastAffine y 9).2 -
      (i1LastAffine y 9).1 * (i1LastAffine y 8).2 ≠ 0
    rw [i1LastCross_8_9]
    exact neg_ne_zero.mpr (by positivity)
  · change (i1LastAffine y 8).1 * (i1LastAffine y 10).2 -
      (i1LastAffine y 10).1 * (i1LastAffine y 8).2 ≠ 0
    rw [i1LastCross_8_10]
    exact neg_ne_zero.mpr (by positivity)
  · change (i1LastAffine y 8).1 * (i1LastAffine y 11).2 -
      (i1LastAffine y 11).1 * (i1LastAffine y 8).2 ≠ 0
    rw [i1LastCross_8_11]
    exact neg_ne_zero.mpr (by positivity)
  · change (i1LastAffine y 8).1 * (i1LastAffine y 12).2 -
      (i1LastAffine y 12).1 * (i1LastAffine y 8).2 ≠ 0
    rw [i1LastCross_8_12]
    exact neg_ne_zero.mpr (by positivity)
  · change (i1LastAffine y 8).1 * (i1LastAffine y 13).2 -
      (i1LastAffine y 13).1 * (i1LastAffine y 8).2 ≠ 0
    rw [i1LastCross_8_13]
    exact neg_ne_zero.mpr (by positivity)
  · change (i1LastAffine y 9).1 * (i1LastAffine y 10).2 -
      (i1LastAffine y 10).1 * (i1LastAffine y 9).2 ≠ 0
    rw [i1LastCross_9_10]
    exact neg_ne_zero.mpr (by positivity)
  · change (i1LastAffine y 9).1 * (i1LastAffine y 11).2 -
      (i1LastAffine y 11).1 * (i1LastAffine y 9).2 ≠ 0
    rw [i1LastCross_9_11]
    exact neg_ne_zero.mpr (by positivity)
  · change (i1LastAffine y 9).1 * (i1LastAffine y 12).2 -
      (i1LastAffine y 12).1 * (i1LastAffine y 9).2 ≠ 0
    rw [i1LastCross_9_12]
    exact neg_ne_zero.mpr (by positivity)
  · change (i1LastAffine y 9).1 * (i1LastAffine y 13).2 -
      (i1LastAffine y 13).1 * (i1LastAffine y 9).2 ≠ 0
    rw [i1LastCross_9_13]
    exact neg_ne_zero.mpr (by positivity)
  · change (i1LastAffine y 10).1 * (i1LastAffine y 11).2 -
      (i1LastAffine y 11).1 * (i1LastAffine y 10).2 ≠ 0
    rw [i1LastCross_10_11]
    exact neg_ne_zero.mpr (by positivity)
  · change (i1LastAffine y 10).1 * (i1LastAffine y 12).2 -
      (i1LastAffine y 12).1 * (i1LastAffine y 10).2 ≠ 0
    rw [i1LastCross_10_12]
    positivity
  · change (i1LastAffine y 10).1 * (i1LastAffine y 13).2 -
      (i1LastAffine y 13).1 * (i1LastAffine y 10).2 ≠ 0
    rw [i1LastCross_10_13]
    positivity
  · change (i1LastAffine y 11).1 * (i1LastAffine y 12).2 -
      (i1LastAffine y 12).1 * (i1LastAffine y 11).2 ≠ 0
    rw [i1LastCross_11_12]
    positivity
  · change (i1LastAffine y 11).1 * (i1LastAffine y 13).2 -
      (i1LastAffine y 13).1 * (i1LastAffine y 11).2 ≠ 0
    rw [i1LastCross_11_13]
    positivity
  · change (i1LastAffine y 12).1 * (i1LastAffine y 13).2 -
      (i1LastAffine y 13).1 * (i1LastAffine y 12).2 ≠ 0
    rw [i1LastCross_12_13]
    positivity

/-- The distinct roots of the six possible affine denominator factors. -/
@[expose] noncomputable def i1LastRoot (y : Fin 8 → ℝ) (i : Fin 6) : ℝ :=
  -(i1LastAffine y (i.natAdd 8)).1 / (i1LastAffine y (i.natAdd 8)).2

/-- The denominator roots are distinct away from the two electron collision loci. -/
theorem i1LastRoot_injective {y : Fin 8 → ℝ}
    (h0 : 0 < y 0) (h1 : 0 < y 1) (h2 : 0 < y 2) (h3 : 0 < y 3) (h4 : 0 < y 4)
    (hA : i1LastCollisionA y ≠ 0) (hB : i1LastCollisionB y ≠ 0) :
    Function.Injective (i1LastRoot y) := by
  have hs (i : Fin 6) : (i1LastAffine y (i.natAdd 8)).2 ≠ 0 := by
    refine (i1LastAffine_slope_pos h0 h1 h2 h3 h4 _ ?_).ne'
    fin_cases i <;> decide
  have hsep (i j : Fin 6) (hlt : i < j) : i1LastRoot y i ≠ i1LastRoot y j := by
    intro he
    unfold i1LastRoot at he
    have hc := (div_eq_div_iff (hs i) (hs j)).mp he
    apply i1LastCross_nonzero h0 h1 h2 h3 h4 hA hB i j hlt
    linarith
  intro i j he
  by_contra hn
  obtain h | h := lt_or_gt_of_ne hn
  · exact hsep i j h he
  · exact hsep j i h he.symm

end QED.ThreeLoopE
