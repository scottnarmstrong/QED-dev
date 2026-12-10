/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Mixed simple and double photon partial fractions

The four-logarithm representation uses a linear or squared-linear
numerator and a single doubled denominator factor. These formulas
record the coefficients without introducing artificial doubled poles.
-/

public section

namespace QED.ThreeLoopE

/-- A linear numerator over a single and a double root. -/
theorem i1MixedPhoton_partialFraction_linear (A B : ℝ) {r q x : ℝ}
    (hrq : r ≠ q) (hxr : x ≠ r) (hxq : x ≠ q) :
    let S := (A+B*r)/(r-q)^2
    let D := (A+B*q)/(q-r)
    (A+B*x)/((x-r)*(x-q)^2) = S/(x-r)-S/(x-q)+D/(x-q)^2 := by
  dsimp only
  field_simp [sub_ne_zero.mpr hrq, sub_ne_zero.mpr hrq.symm,
    sub_ne_zero.mpr hxr, sub_ne_zero.mpr hxq]
  ring

/-- A squared linear numerator over two single roots and a double root. -/
theorem i1MixedPhoton_partialFraction_square (A B : ℝ) {r q v x : ℝ}
    (hrq : r ≠ q) (hrv : r ≠ v) (hqv : q ≠ v)
    (hxr : x ≠ r) (hxq : x ≠ q) (hxv : x ≠ v) :
    let S := (A+B*r)^2/((r-q)*(r-v)^2)
    let T := (A+B*q)^2/((q-r)*(q-v)^2)
    let D := (A+B*v)^2/((v-r)*(v-q))
    (A+B*x)^2/((x-r)*(x-q)*(x-v)^2) =
      S/(x-r)+T/(x-q)-(S+T)/(x-v)+D/(x-v)^2 := by
  dsimp only
  field_simp [sub_ne_zero.mpr hrq, sub_ne_zero.mpr hrq.symm, sub_ne_zero.mpr hrv,
    sub_ne_zero.mpr hrv.symm, sub_ne_zero.mpr hqv, sub_ne_zero.mpr hqv.symm,
    sub_ne_zero.mpr hxr, sub_ne_zero.mpr hxq, sub_ne_zero.mpr hxv]
  ring

end QED.ThreeLoopE
