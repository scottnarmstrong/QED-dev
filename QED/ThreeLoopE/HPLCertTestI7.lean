/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.HPLCert
import Mathlib.Tactic.FieldSimp

/-!
# Test of the reflective HPL evaluator: the last integral of the master I₇

The one-variable integral of weight five in the offline route for `deriv setEI7F 0`, with the two
halves of the fibre added. This file evaluates the integral; it does not prove that the word lists
are the fibre.
-/

@[expose] public section

open Real Set MeasureTheory QED.Polylog QED.Polylog.HPL

namespace QED.ThreeLoopE

open Letter

/-- The coefficient `A` of the fibre, both halves added. -/
noncomputable def hplCertTestI7A : List (ℝ × List Letter) := [
    (16, [negOne, negOne, negOne, negOne]),
    (-8, [negOne, negOne, negOne, zero]),
    (-8, [negOne, negOne, zero, negOne]),
    (11, [negOne, negOne, zero, zero]),
    (-10, [negOne, zero, negOne, negOne]),
    (-5, [negOne, zero, negOne, zero]),
    (11, [negOne, zero, zero, negOne]),
    (1, [negOne, zero, zero, zero]),
    (-2, [zero, negOne, negOne, negOne]),
    (-2, [zero, negOne, negOne, zero]),
    (3, [zero, negOne, zero, negOne]),
    (-1, [zero, negOne, zero, zero]),
    (4, [zero, zero, negOne, negOne]),
    (1, [zero, zero, negOne, zero]),
    (4, [zero, zero, one, zero]),
    (-8, [negOne, negOne, negOne]),
    (4, [negOne, zero, negOne]),
    (2, [zero, negOne, zero]),
    (-1/2 * π ^ 2, [negOne, negOne]),
    (1/2 * π ^ 2, [negOne, zero]),
    (7/6 * π ^ 2, [zero, negOne]),
    (8, [negOne, zero, one, zero]),
    (4, [negOne, negOne, zero]),
    (4/3 * π ^ 2 + 8 * zeta3, [negOne])]

/-- The coefficient `B` of the fibre, both halves added. -/
noncomputable def hplCertTestI7B : List (ℝ × List Letter) := [
    (16, [negOne, negOne, negOne, negOne]),
    (-8, [negOne, negOne, negOne, zero]),
    (-8, [negOne, negOne, zero, negOne]),
    (11, [negOne, negOne, zero, zero]),
    (-6, [negOne, zero, negOne, negOne]),
    (-7, [negOne, zero, negOne, zero]),
    (9, [negOne, zero, zero, negOne]),
    (8, [negOne, zero, one, zero]),
    (-14, [zero, negOne, negOne, negOne]),
    (4, [zero, negOne, negOne, zero]),
    (9, [zero, negOne, zero, negOne]),
    (-9, [zero, negOne, zero, zero]),
    (8, [zero, zero, negOne, negOne]),
    (6, [zero, zero, negOne, zero]),
    (-14, [zero, zero, zero, negOne]),
    (-1, [zero, zero, zero, zero]),
    (-12, [zero, zero, one, zero]),
    (-8, [negOne, negOne, negOne]),
    (4, [negOne, zero, negOne]),
    (8, [zero, negOne, negOne]),
    (-4, [zero, zero, negOne]),
    (-2, [zero, zero, zero]),
    (-1/2 * π ^ 2, [negOne, negOne]),
    (-3/2 * π ^ 2, [zero, negOne]),
    (1/2 * π ^ 2, [zero, zero]),
    (4/3 * π ^ 2 + 6 * zeta3, [negOne]),
    (-1 * π ^ 2 + -2 * zeta3, [zero]),
    (-4 * zeta3 + 61/360 * π ^ 4, []),
    (4, [negOne, negOne, zero]),
    (-2, [zero, negOne, zero])]

/-- The integrand `A / s + (B - A) / (1 + s)`. -/
noncomputable def hplCertTestI7Fun (s : ℝ) : ℝ :=
  (hplCertTestI7A.map fun t => t.1 * hpl t.2 s).sum / s
    + ((hplCertTestI7B.map fun t => t.1 * hpl t.2 s).sum
      - (hplCertTestI7A.map fun t => t.1 * hpl t.2 s).sum) / (1 + s)

/-- The certificate. -/
def hplCertTestI7 : HplCert where
  density := [
    ⟨[(1, ⟨16, 0⟩)], [1], 1, 0, 0, [[negOne, negOne, negOne, negOne]]⟩,
    ⟨[(1, ⟨-8, 0⟩)], [1], 1, 0, 0, [[negOne, negOne, negOne, zero]]⟩,
    ⟨[(1, ⟨-8, 0⟩)], [1], 1, 0, 0, [[negOne, negOne, zero, negOne]]⟩,
    ⟨[(1, ⟨11, 0⟩)], [1], 1, 0, 0, [[negOne, negOne, zero, zero]]⟩,
    ⟨[(1, ⟨-10, 0⟩)], [1], 1, 0, 0, [[negOne, zero, negOne, negOne]]⟩,
    ⟨[(1, ⟨-5, 0⟩)], [1], 1, 0, 0, [[negOne, zero, negOne, zero]]⟩,
    ⟨[(1, ⟨11, 0⟩)], [1], 1, 0, 0, [[negOne, zero, zero, negOne]]⟩,
    ⟨[(1, ⟨1, 0⟩)], [1], 1, 0, 0, [[negOne, zero, zero, zero]]⟩,
    ⟨[(1, ⟨-2, 0⟩)], [1], 1, 0, 0, [[zero, negOne, negOne, negOne]]⟩,
    ⟨[(1, ⟨-2, 0⟩)], [1], 1, 0, 0, [[zero, negOne, negOne, zero]]⟩,
    ⟨[(1, ⟨3, 0⟩)], [1], 1, 0, 0, [[zero, negOne, zero, negOne]]⟩,
    ⟨[(1, ⟨-1, 0⟩)], [1], 1, 0, 0, [[zero, negOne, zero, zero]]⟩,
    ⟨[(1, ⟨4, 0⟩)], [1], 1, 0, 0, [[zero, zero, negOne, negOne]]⟩,
    ⟨[(1, ⟨1, 0⟩)], [1], 1, 0, 0, [[zero, zero, negOne, zero]]⟩,
    ⟨[(1, ⟨4, 0⟩)], [1], 1, 0, 0, [[zero, zero, one, zero]]⟩,
    ⟨[(1, ⟨-8, 0⟩)], [1], 1, 0, 0, [[negOne, negOne, negOne]]⟩,
    ⟨[(1, ⟨4, 0⟩)], [1], 1, 0, 0, [[negOne, zero, negOne]]⟩,
    ⟨[(1, ⟨2, 0⟩)], [1], 1, 0, 0, [[zero, negOne, zero]]⟩,
    ⟨[(3, ⟨-1, 1⟩)], [1], 1, 0, 0, [[negOne, negOne]]⟩,
    ⟨[(3, ⟨1, 1⟩)], [1], 1, 0, 0, [[negOne, zero]]⟩,
    ⟨[(3, ⟨7, 5⟩)], [1], 1, 0, 0, [[zero, negOne]]⟩,
    ⟨[(1, ⟨8, 0⟩)], [1], 1, 0, 0, [[negOne, zero, one, zero]]⟩,
    ⟨[(1, ⟨4, 0⟩)], [1], 1, 0, 0, [[negOne, negOne, zero]]⟩,
    ⟨[(3, ⟨4, 2⟩), (5, ⟨8, 0⟩)], [1], 1, 0, 0, [[negOne]]⟩,
    ⟨[(1, ⟨-1, 0⟩)], [1], 0, 0, 1, [[zero, zero, zero, zero]]⟩,
    ⟨[(1, ⟨-14, 0⟩)], [1], 0, 0, 1, [[zero, zero, zero, negOne]]⟩,
    ⟨[(1, ⟨-16, 0⟩)], [1], 0, 0, 1, [[zero, zero, one, zero]]⟩,
    ⟨[(1, ⟨5, 0⟩)], [1], 0, 0, 1, [[zero, zero, negOne, zero]]⟩,
    ⟨[(1, ⟨4, 0⟩)], [1], 0, 0, 1, [[zero, zero, negOne, negOne]]⟩,
    ⟨[(1, ⟨-8, 0⟩)], [1], 0, 0, 1, [[zero, negOne, zero, zero]]⟩,
    ⟨[(1, ⟨6, 0⟩)], [1], 0, 0, 1, [[zero, negOne, zero, negOne]]⟩,
    ⟨[(1, ⟨6, 0⟩)], [1], 0, 0, 1, [[zero, negOne, negOne, zero]]⟩,
    ⟨[(1, ⟨-12, 0⟩)], [1], 0, 0, 1, [[zero, negOne, negOne, negOne]]⟩,
    ⟨[(1, ⟨-1, 0⟩)], [1], 0, 0, 1, [[negOne, zero, zero, zero]]⟩,
    ⟨[(1, ⟨-2, 0⟩)], [1], 0, 0, 1, [[negOne, zero, zero, negOne]]⟩,
    ⟨[(1, ⟨-2, 0⟩)], [1], 0, 0, 1, [[negOne, zero, negOne, zero]]⟩,
    ⟨[(1, ⟨4, 0⟩)], [1], 0, 0, 1, [[negOne, zero, negOne, negOne]]⟩,
    ⟨[(1, ⟨-2, 0⟩)], [1], 0, 0, 1, [[zero, zero, zero]]⟩,
    ⟨[(1, ⟨-4, 0⟩)], [1], 0, 0, 1, [[zero, zero, negOne]]⟩,
    ⟨[(1, ⟨-4, 0⟩)], [1], 0, 0, 1, [[zero, negOne, zero]]⟩,
    ⟨[(1, ⟨8, 0⟩)], [1], 0, 0, 1, [[zero, negOne, negOne]]⟩,
    ⟨[(3, ⟨1, 1⟩)], [1], 0, 0, 1, [[zero, zero]]⟩,
    ⟨[(3, ⟨-8, 2⟩)], [1], 0, 0, 1, [[zero, negOne]]⟩,
    ⟨[(3, ⟨-1, 1⟩)], [1], 0, 0, 1, [[negOne, zero]]⟩,
    ⟨[(3, ⟨-1, 0⟩), (5, ⟨-2, 0⟩)], [1], 0, 0, 1, [[zero]]⟩,
    ⟨[(5, ⟨-2, 0⟩)], [1], 0, 0, 1, [[negOne]]⟩,
    ⟨[(5, ⟨-4, 0⟩), (9, ⟨61, 359⟩)], [1], 0, 0, 1, []⟩]
  prim := [
    ⟨[(5, ⟨-4, 0⟩), (9, ⟨61, 359⟩)], [1], 0, 0, 0, [negOne]⟩,
    ⟨[(3, ⟨4, 2⟩), (5, ⟨8, 0⟩)], [1], 0, 0, 0, [zero, negOne]⟩,
    ⟨[(3, ⟨-1, 0⟩), (5, ⟨-2, 0⟩)], [1], 0, 0, 0, [negOne, zero]⟩,
    ⟨[(5, ⟨-2, 0⟩)], [1], 0, 0, 0, [negOne, negOne]⟩,
    ⟨[(3, ⟨7, 5⟩)], [1], 0, 0, 0, [zero, zero, negOne]⟩,
    ⟨[(3, ⟨1, 1⟩)], [1], 0, 0, 0, [zero, negOne, zero]⟩,
    ⟨[(3, ⟨-1, 1⟩)], [1], 0, 0, 0, [zero, negOne, negOne]⟩,
    ⟨[(3, ⟨1, 1⟩)], [1], 0, 0, 0, [negOne, zero, zero]⟩,
    ⟨[(3, ⟨-8, 2⟩)], [1], 0, 0, 0, [negOne, zero, negOne]⟩,
    ⟨[(3, ⟨-1, 1⟩)], [1], 0, 0, 0, [negOne, negOne, zero]⟩,
    ⟨[(1, ⟨2, 0⟩)], [1], 0, 0, 0, [zero, zero, negOne, zero]⟩,
    ⟨[(1, ⟨4, 0⟩)], [1], 0, 0, 0, [zero, negOne, zero, negOne]⟩,
    ⟨[(1, ⟨4, 0⟩)], [1], 0, 0, 0, [zero, negOne, negOne, zero]⟩,
    ⟨[(1, ⟨-8, 0⟩)], [1], 0, 0, 0, [zero, negOne, negOne, negOne]⟩,
    ⟨[(1, ⟨-2, 0⟩)], [1], 0, 0, 0, [negOne, zero, zero, zero]⟩,
    ⟨[(1, ⟨-4, 0⟩)], [1], 0, 0, 0, [negOne, zero, zero, negOne]⟩,
    ⟨[(1, ⟨-4, 0⟩)], [1], 0, 0, 0, [negOne, zero, negOne, zero]⟩,
    ⟨[(1, ⟨8, 0⟩)], [1], 0, 0, 0, [negOne, zero, negOne, negOne]⟩,
    ⟨[(1, ⟨4, 0⟩)], [1], 0, 0, 0, [zero, zero, zero, one, zero]⟩,
    ⟨[(1, ⟨1, 0⟩)], [1], 0, 0, 0, [zero, zero, zero, negOne, zero]⟩,
    ⟨[(1, ⟨4, 0⟩)], [1], 0, 0, 0, [zero, zero, zero, negOne, negOne]⟩,
    ⟨[(1, ⟨-1, 0⟩)], [1], 0, 0, 0, [zero, zero, negOne, zero, zero]⟩,
    ⟨[(1, ⟨3, 0⟩)], [1], 0, 0, 0, [zero, zero, negOne, zero, negOne]⟩,
    ⟨[(1, ⟨-2, 0⟩)], [1], 0, 0, 0, [zero, zero, negOne, negOne, zero]⟩,
    ⟨[(1, ⟨-2, 0⟩)], [1], 0, 0, 0, [zero, zero, negOne, negOne, negOne]⟩,
    ⟨[(1, ⟨1, 0⟩)], [1], 0, 0, 0, [zero, negOne, zero, zero, zero]⟩,
    ⟨[(1, ⟨11, 0⟩)], [1], 0, 0, 0, [zero, negOne, zero, zero, negOne]⟩,
    ⟨[(1, ⟨8, 0⟩)], [1], 0, 0, 0, [zero, negOne, zero, one, zero]⟩,
    ⟨[(1, ⟨-5, 0⟩)], [1], 0, 0, 0, [zero, negOne, zero, negOne, zero]⟩,
    ⟨[(1, ⟨-10, 0⟩)], [1], 0, 0, 0, [zero, negOne, zero, negOne, negOne]⟩,
    ⟨[(1, ⟨11, 0⟩)], [1], 0, 0, 0, [zero, negOne, negOne, zero, zero]⟩,
    ⟨[(1, ⟨-8, 0⟩)], [1], 0, 0, 0, [zero, negOne, negOne, zero, negOne]⟩,
    ⟨[(1, ⟨-8, 0⟩)], [1], 0, 0, 0, [zero, negOne, negOne, negOne, zero]⟩,
    ⟨[(1, ⟨16, 0⟩)], [1], 0, 0, 0, [zero, negOne, negOne, negOne, negOne]⟩,
    ⟨[(1, ⟨-1, 0⟩)], [1], 0, 0, 0, [negOne, zero, zero, zero, zero]⟩,
    ⟨[(1, ⟨-14, 0⟩)], [1], 0, 0, 0, [negOne, zero, zero, zero, negOne]⟩,
    ⟨[(1, ⟨-16, 0⟩)], [1], 0, 0, 0, [negOne, zero, zero, one, zero]⟩,
    ⟨[(1, ⟨5, 0⟩)], [1], 0, 0, 0, [negOne, zero, zero, negOne, zero]⟩,
    ⟨[(1, ⟨4, 0⟩)], [1], 0, 0, 0, [negOne, zero, zero, negOne, negOne]⟩,
    ⟨[(1, ⟨-8, 0⟩)], [1], 0, 0, 0, [negOne, zero, negOne, zero, zero]⟩,
    ⟨[(1, ⟨6, 0⟩)], [1], 0, 0, 0, [negOne, zero, negOne, zero, negOne]⟩,
    ⟨[(1, ⟨6, 0⟩)], [1], 0, 0, 0, [negOne, zero, negOne, negOne, zero]⟩,
    ⟨[(1, ⟨-12, 0⟩)], [1], 0, 0, 0, [negOne, zero, negOne, negOne, negOne]⟩,
    ⟨[(1, ⟨-1, 0⟩)], [1], 0, 0, 0, [negOne, negOne, zero, zero, zero]⟩,
    ⟨[(1, ⟨-2, 0⟩)], [1], 0, 0, 0, [negOne, negOne, zero, zero, negOne]⟩,
    ⟨[(1, ⟨-2, 0⟩)], [1], 0, 0, 0, [negOne, negOne, zero, negOne, zero]⟩,
    ⟨[(1, ⟨4, 0⟩)], [1], 0, 0, 0, [negOne, negOne, zero, negOne, negOne]⟩]
  value := [(7, ⟨64, 0⟩), (9, ⟨2, 14⟩), (15, ⟨-6, 0⟩)]

theorem hplCertTestI7_check : hplCertTestI7.check = true := by decide +kernel

theorem hplCertTestI7_density (x : ℝ) :
    hplCertTestI7Fun x = hplCertDensity hplCertTestI7.density x := by
  simp only [hplCertTestI7Fun, hplCertTestI7A, hplCertTestI7B, hplCertTestI7]
  hpl_cert_dens
  simp only [hpl_nil]
  ring

/-- The value of the integral, with integrability. -/
theorem hplCertTestI7_integral : IntegrableOn hplCertTestI7Fun (Ioo 0 1) ∧
    ∫ x in Ioo (0 : ℝ) 1, hplCertTestI7Fun x =
      2 / 15 * π ^ 4 - 6 * π ^ 2 * zeta3 + 64 * zeta5 := by
  obtain ⟨hi, h⟩ := hplCertTestI7.integral_eq hplCertTestI7_check fun x _ => hplCertTestI7_density x
  refine ⟨hi, h.trans ?_⟩
  simp only [hplCertTestI7]
  hpl_cert_simp
  ring

end QED.ThreeLoopE
