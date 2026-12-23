/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4P2OuterHPL
public import QED.Polylog.HPLCert
import Mathlib.Tactic.FieldSimp

/-!
# Test of the reflective HPL evaluator: a weight-five integral

The integral of `i4P2HPLDensity` over `(0, 1)` through
`QED.Polylog.HPL.HplCert.integral_eq`. The primitive was found offline by integration by parts; the
kernel checks it. Integrability is proved, not assumed.
-/

@[expose] public section

open Real Set MeasureTheory QED.Polylog QED.Polylog.HPL

namespace QED.ThreeLoopE

open Letter

/-- The certificate. -/
def hplCertTestP2 : HplCert where
  density := [
    ⟨[(9, ⟨19, 89⟩)], [1], 0, 1, 0, []⟩,
    ⟨[(3, ⟨1, 2⟩)], [9, 32, -33], 1, 1, 0, []⟩,
    ⟨[(5, ⟨6, 0⟩)], [1, -3], 0, 1, 0, []⟩,
    ⟨[(5, ⟨-48, 0⟩)], [1], 0, 1, 0, [[zero]]⟩,
    ⟨[(3, ⟨2, 2⟩)], [1], 0, 1, 0, [[zero, zero]]⟩,
    ⟨[(1, ⟨2, 0⟩)], [17, -9], 0, 1, 0, [[zero, zero]]⟩,
    ⟨[(1, ⟨36, 0⟩)], [1], 0, 1, 0, [[zero, zero, zero]]⟩,
    ⟨[(1, ⟨28, 0⟩)], [1], 0, 1, 0, [[zero, zero, zero, zero]]⟩,
    ⟨[(1, ⟨12, 0⟩)], [-4, 5], 1, 1, 0, [[zero, zero, zero, negOne]]⟩,
    ⟨[(1, ⟨6, 0⟩)], [2, 1, -7], 1, 1, 0, [[zero, zero, negOne]]⟩,
    ⟨[(1, ⟨-4, 0⟩)], [5, 8], 1, 1, 0, [[zero, zero, negOne, zero]]⟩,
    ⟨[(1, ⟨8, 0⟩)], [5, 2], 1, 1, 0, [[zero, zero, negOne, negOne]]⟩,
    ⟨[(1, ⟨12, 0⟩)], [-1, 7], 1, 1, 0, [[zero, zero, one, zero]]⟩,
    ⟨[(3, ⟨4, 2⟩)], [1, 7], 1, 1, 0, [[zero, negOne]]⟩,
    ⟨[(1, ⟨2, 0⟩)], [49, -8, -57], 1, 1, 0, [[zero, negOne]]⟩,
    ⟨[(1, ⟨6, 0⟩)], [3, 3, -12, -2], 2, 1, 0, [[zero, negOne, zero]]⟩,
    ⟨[(1, ⟨-16, 0⟩)], [1, 1], 1, 1, 0, [[zero, negOne, zero, zero]]⟩,
    ⟨[(1, ⟨4, 0⟩)], [17, 5], 1, 1, 0, [[zero, negOne, zero, negOne]]⟩,
    ⟨[(1, ⟨12, 0⟩)], [-3, 2, 7, 2], 2, 1, 0, [[zero, negOne, negOne]]⟩,
    ⟨[(1, ⟨4, 0⟩)], [5, 17], 1, 1, 0, [[zero, negOne, negOne, zero]]⟩,
    ⟨[(1, ⟨-88, 0⟩)], [1, 1], 1, 1, 0, [[zero, negOne, negOne, negOne]]⟩,
    ⟨[(3, ⟨4, 2⟩)], [-7, 8], 1, 1, 0, [[zero, one]]⟩,
    ⟨[(1, ⟨6, 0⟩)], [-3, -2, 5], 2, 0, 0, [[zero, one, zero]]⟩,
    ⟨[(1, ⟨8, 0⟩)], [-1, 2], 1, 1, 0, [[zero, one, zero, zero]]⟩,
    ⟨[(1, ⟨16, 0⟩)], [-5, 4], 1, 1, 0, [[zero, one, zero, negOne]]⟩,
    ⟨[(1, ⟨-96, 0⟩)], [1], 1, 0, 0, [[zero, one, one, zero]]⟩,
    ⟨[(3, ⟨1, 0⟩)], [1, 2, 1], 2, 0, 0, [[negOne]]⟩,
    ⟨[(1, ⟨6, 0⟩)], [11, 19, 8], 2, 0, 0, [[negOne, zero]]⟩,
    ⟨[(1, ⟨-30, 0⟩)], [1, 2, 1], 2, 0, 0, [[negOne, zero, negOne]]⟩,
    ⟨[(1, ⟨-114, 0⟩)], [1, 2, 1], 2, 0, 0, [[negOne, negOne]]⟩,
    ⟨[(1, ⟨-30, 0⟩)], [1, 2, 1], 2, 0, 0, [[negOne, negOne, zero]]⟩,
    ⟨[(1, ⟨60, 0⟩)], [1, 2, 1], 2, 0, 0, [[negOne, negOne, negOne]]⟩,
    ⟨[(3, ⟨2, 0⟩)], [-2, 1, 1, -2], 2, 1, 0, [[one]]⟩,
    ⟨[(5, ⟨4, 0⟩)], [1, 1], 1, 1, 0, [[one]]⟩,
    ⟨[(1, ⟨66, 0⟩)], [-1, 0, 1], 2, 0, 0, [[one, zero]]⟩,
    ⟨[(1, ⟨-12, 0⟩)], [1, 1], 1, 1, 0, [[one, zero, zero]]⟩,
    ⟨[(1, ⟨-12, 0⟩)], [1, 1], 1, 1, 0, [[one, zero, zero, zero]]⟩,
    ⟨[(1, ⟨8, 0⟩)], [1, 1], 1, 1, 0, [[one, zero, zero, negOne]]⟩,
    ⟨[(1, ⟨24, 0⟩)], [-2, 3, 3, -2], 2, 1, 0, [[one, zero, negOne]]⟩,
    ⟨[(1, ⟨16, 0⟩)], [1, 1], 1, 1, 0, [[one, zero, negOne, zero]]⟩,
    ⟨[(1, ⟨-32, 0⟩)], [1, 1], 1, 1, 0, [[one, zero, negOne, negOne]]⟩,
    ⟨[(3, ⟨4, 2⟩)], [1, 1], 1, 1, 0, [[one, one]]⟩,
    ⟨[(1, ⟨48, 0⟩)], [-1, 0, 1], 2, 0, 0, [[one, one, zero]]⟩,
    ⟨[(1, ⟨8, 0⟩)], [1, 1], 1, 1, 0, [[one, one, zero, zero]]⟩,
    ⟨[(1, ⟨-16, 0⟩)], [1, 1], 1, 1, 0, [[one, one, zero, negOne]]⟩]
  prim := [
    ⟨[(3, ⟨14, 0⟩), (5, ⟨18, 0⟩)], [0, 1], 0, 0, 0, []⟩,
    ⟨[(3, ⟨4, 0⟩)], [1, 0, 1], 1, 0, 0, [one]⟩,
    ⟨[(3, ⟨-16, 2⟩), (5, ⟨-12, 0⟩), (9, ⟨19, 89⟩)], [1], 0, 0, 0, [one]⟩,
    ⟨[(3, ⟨1, 0⟩)], [-1, 0, 1], 1, 0, 0, [negOne]⟩,
    ⟨[(1, ⟨18, 0⟩)], [0, 1], 0, 0, 0, [zero, zero]⟩,
    ⟨[(3, ⟨-2, 0⟩), (5, ⟨4, 0⟩)], [1], 0, 0, 0, [zero, one]⟩,
    ⟨[(1, ⟨150, 0⟩)], [0, 1], 0, 0, 0, [zero, negOne]⟩,
    ⟨[(1, ⟨-150, 0⟩), (3, ⟨2, 0⟩)], [1], 0, 0, 0, [zero, negOne]⟩,
    ⟨[(1, ⟨84, 0⟩)], [1, 0, 1], 1, 0, 0, [one, zero]⟩,
    ⟨[(1, ⟨-168, 0⟩), (5, ⟨-48, 0⟩)], [1], 0, 0, 0, [one, zero]⟩,
    ⟨[(3, ⟨-4, 0⟩), (5, ⟨8, 0⟩)], [1], 0, 0, 0, [one, one]⟩,
    ⟨[(1, ⟨6, 0⟩)], [-14, -3, 11], 1, 0, 0, [negOne, zero]⟩,
    ⟨[(1, ⟨150, 0⟩)], [1, 0, -1], 1, 0, 0, [negOne, negOne]⟩,
    ⟨[(3, ⟨-28, 2⟩)], [1], 0, 0, 0, [zero, zero, one]⟩,
    ⟨[(1, ⟨42, 0⟩)], [0, 1], 0, 0, 0, [zero, zero, negOne]⟩,
    ⟨[(1, ⟨20, 0⟩), (3, ⟨4, 2⟩)], [1], 0, 0, 0, [zero, zero, negOne]⟩,
    ⟨[(1, ⟨6, 0⟩)], [3, -8, 5], 1, 0, 0, [zero, one, zero]⟩,
    ⟨[(3, ⟨4, 2⟩)], [1], 0, 0, 0, [zero, one, one]⟩,
    ⟨[(1, ⟨6, 0⟩)], [-3, 14, 2], 1, 0, 0, [zero, negOne, zero]⟩,
    ⟨[(1, ⟨12, 0⟩)], [3, -14, -2], 1, 0, 0, [zero, negOne, negOne]⟩,
    ⟨[(1, ⟨16, 0⟩), (3, ⟨2, 2⟩)], [1], 0, 0, 0, [one, zero, zero]⟩,
    ⟨[(3, ⟨4, 2⟩)], [1], 0, 0, 0, [one, zero, one]⟩,
    ⟨[(1, ⟨48, 0⟩)], [1, 0, 1], 1, 0, 0, [one, zero, negOne]⟩,
    ⟨[(1, ⟨-128, 0⟩), (3, ⟨32, 2⟩)], [1], 0, 0, 0, [one, zero, negOne]⟩,
    ⟨[(1, ⟨48, 0⟩)], [1, -2, 1], 1, 0, 0, [one, one, zero]⟩,
    ⟨[(3, ⟨8, 2⟩)], [1], 0, 0, 0, [one, one, one]⟩,
    ⟨[(1, ⟨30, 0⟩)], [1, 0, -1], 1, 0, 0, [negOne, zero, negOne]⟩,
    ⟨[(1, ⟨30, 0⟩)], [1, 0, -1], 1, 0, 0, [negOne, negOne, zero]⟩,
    ⟨[(1, ⟨60, 0⟩)], [-1, 0, 1], 1, 0, 0, [negOne, negOne, negOne]⟩,
    ⟨[(1, ⟨12, 0⟩)], [1], 0, 0, 0, [zero, zero, zero, negOne]⟩,
    ⟨[(1, ⟨-12, 0⟩)], [1], 0, 0, 0, [zero, zero, one, zero]⟩,
    ⟨[(1, ⟨36, 0⟩)], [1], 0, 0, 0, [zero, zero, negOne, zero]⟩,
    ⟨[(1, ⟨-12, 0⟩)], [1], 0, 0, 0, [zero, zero, negOne, negOne]⟩,
    ⟨[(1, ⟨-12, 0⟩)], [1], 0, 0, 0, [zero, one, zero, zero]⟩,
    ⟨[(1, ⟨24, 0⟩)], [1], 0, 0, 0, [zero, one, zero, negOne]⟩,
    ⟨[(1, ⟨-60, 0⟩)], [1], 0, 0, 0, [zero, negOne, zero, negOne]⟩,
    ⟨[(1, ⟨-60, 0⟩)], [1], 0, 0, 0, [zero, negOne, negOne, zero]⟩,
    ⟨[(1, ⟨120, 0⟩)], [1], 0, 0, 0, [zero, negOne, negOne, negOne]⟩,
    ⟨[(1, ⟨36, 0⟩)], [1], 0, 0, 0, [one, zero, zero, zero]⟩,
    ⟨[(1, ⟨-24, 0⟩)], [1], 0, 0, 0, [one, zero, zero, negOne]⟩,
    ⟨[(1, ⟨-48, 0⟩)], [1], 0, 0, 0, [one, zero, negOne, zero]⟩,
    ⟨[(1, ⟨96, 0⟩)], [1], 0, 0, 0, [one, zero, negOne, negOne]⟩,
    ⟨[(1, ⟨-24, 0⟩)], [1], 0, 0, 0, [one, one, zero, zero]⟩,
    ⟨[(1, ⟨48, 0⟩)], [1], 0, 0, 0, [one, one, zero, negOne]⟩,
    ⟨[(1, ⟨-48, 0⟩)], [1], 0, 0, 0, [zero, zero, zero, zero, negOne]⟩,
    ⟨[(1, ⟨-12, 0⟩)], [1], 0, 0, 0, [zero, zero, zero, one, zero]⟩,
    ⟨[(1, ⟨-20, 0⟩)], [1], 0, 0, 0, [zero, zero, zero, negOne, zero]⟩,
    ⟨[(1, ⟨40, 0⟩)], [1], 0, 0, 0, [zero, zero, zero, negOne, negOne]⟩,
    ⟨[(1, ⟨-8, 0⟩)], [1], 0, 0, 0, [zero, zero, one, zero, zero]⟩,
    ⟨[(1, ⟨-80, 0⟩)], [1], 0, 0, 0, [zero, zero, one, zero, negOne]⟩,
    ⟨[(1, ⟨-96, 0⟩)], [1], 0, 0, 0, [zero, zero, one, one, zero]⟩,
    ⟨[(1, ⟨-16, 0⟩)], [1], 0, 0, 0, [zero, zero, negOne, zero, zero]⟩,
    ⟨[(1, ⟨68, 0⟩)], [1], 0, 0, 0, [zero, zero, negOne, zero, negOne]⟩,
    ⟨[(1, ⟨20, 0⟩)], [1], 0, 0, 0, [zero, zero, negOne, negOne, zero]⟩,
    ⟨[(1, ⟨-88, 0⟩)], [1], 0, 0, 0, [zero, zero, negOne, negOne, negOne]⟩,
    ⟨[(1, ⟨-12, 0⟩)], [1], 0, 0, 0, [zero, one, zero, zero, zero]⟩,
    ⟨[(1, ⟨8, 0⟩)], [1], 0, 0, 0, [zero, one, zero, zero, negOne]⟩,
    ⟨[(1, ⟨16, 0⟩)], [1], 0, 0, 0, [zero, one, zero, negOne, zero]⟩,
    ⟨[(1, ⟨-32, 0⟩)], [1], 0, 0, 0, [zero, one, zero, negOne, negOne]⟩,
    ⟨[(1, ⟨8, 0⟩)], [1], 0, 0, 0, [zero, one, one, zero, zero]⟩,
    ⟨[(1, ⟨-16, 0⟩)], [1], 0, 0, 0, [zero, one, one, zero, negOne]⟩,
    ⟨[(1, ⟨28, 0⟩)], [1], 0, 0, 0, [one, zero, zero, zero, zero]⟩,
    ⟨[(1, ⟨12, 0⟩)], [1], 0, 0, 0, [one, zero, zero, zero, negOne]⟩,
    ⟨[(1, ⟨72, 0⟩)], [1], 0, 0, 0, [one, zero, zero, one, zero]⟩,
    ⟨[(1, ⟨-52, 0⟩)], [1], 0, 0, 0, [one, zero, zero, negOne, zero]⟩,
    ⟨[(1, ⟨56, 0⟩)], [1], 0, 0, 0, [one, zero, zero, negOne, negOne]⟩,
    ⟨[(1, ⟨8, 0⟩)], [1], 0, 0, 0, [one, zero, one, zero, zero]⟩,
    ⟨[(1, ⟨-16, 0⟩)], [1], 0, 0, 0, [one, zero, one, zero, negOne]⟩,
    ⟨[(1, ⟨-32, 0⟩)], [1], 0, 0, 0, [one, zero, negOne, zero, zero]⟩,
    ⟨[(1, ⟨88, 0⟩)], [1], 0, 0, 0, [one, zero, negOne, zero, negOne]⟩,
    ⟨[(1, ⟨88, 0⟩)], [1], 0, 0, 0, [one, zero, negOne, negOne, zero]⟩,
    ⟨[(1, ⟨-176, 0⟩)], [1], 0, 0, 0, [one, zero, negOne, negOne, negOne]⟩,
    ⟨[(1, ⟨-24, 0⟩)], [1], 0, 0, 0, [one, one, zero, zero, zero]⟩,
    ⟨[(1, ⟨16, 0⟩)], [1], 0, 0, 0, [one, one, zero, zero, negOne]⟩,
    ⟨[(1, ⟨32, 0⟩)], [1], 0, 0, 0, [one, one, zero, negOne, zero]⟩,
    ⟨[(1, ⟨-64, 0⟩)], [1], 0, 0, 0, [one, one, zero, negOne, negOne]⟩,
    ⟨[(1, ⟨16, 0⟩)], [1], 0, 0, 0, [one, one, one, zero, zero]⟩,
    ⟨[(1, ⟨-32, 0⟩)], [1], 0, 0, 0, [one, one, one, zero, negOne]⟩]
  value := [(3, ⟨14, 0⟩), (5, ⟨-36, 0⟩), (7, ⟨132, 0⟩), (9, ⟨-41, 29⟩), (15, ⟨-5, 0⟩)]

theorem hplCertTestP2_check : hplCertTestP2.check = true := by decide +kernel

theorem hplCertTestP2_density {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    i4P2HPLDensity x = hplCertDensity hplCertTestP2.density x := by
  have h0 := hx.1.ne'
  have h1 : 1 - x ≠ 0 := (sub_pos.2 hx.2).ne'
  have h2 : x - 1 = -(1 - x) := by ring
  simp only [i4P2HPLDensity, hplCertTestP2, h2]
  hpl_cert_dens
  simp only [hpl_nil]
  field_simp
  ring

/-- The integral, with integrability. -/
theorem hplCertTestP2_integral : IntegrableOn i4P2HPLDensity (Ioo 0 1) ∧
    ∫ x in Ioo (0 : ℝ) 1, i4P2HPLDensity x =
      -5 * π ^ 2 * zeta3 - 41 * π ^ 4 / 30 + 132 * zeta5 - 36 * zeta3 + 14 * π ^ 2 := by
  obtain ⟨hi, h⟩ := hplCertTestP2.integral_eq hplCertTestP2_check
    fun _ => hplCertTestP2_density
  refine ⟨hi, h.trans ?_⟩
  simp only [hplCertTestP2]
  hpl_cert_simp
  ring

end QED.ThreeLoopE
