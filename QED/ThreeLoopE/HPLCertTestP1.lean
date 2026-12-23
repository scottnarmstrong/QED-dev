/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4P1OuterHPL
public import QED.Polylog.HPLCert
import Mathlib.Tactic.FieldSimp

/-!
# Test of the reflective HPL evaluator: a weight-four integral

The integral of `i4P1HPLDensity` over `(0, 1)` through
`QED.Polylog.HPL.HplCert.integral_eq`. The primitive was found offline by integration by parts; the
kernel checks it. Integrability is proved, not assumed.
-/

@[expose] public section

open Real Set MeasureTheory QED.Polylog QED.Polylog.HPL

namespace QED.ThreeLoopE

open Letter

/-- The certificate. -/
def hplCertTestP1 : HplCert where
  density := [
    ⟨[(3, ⟨1, 1⟩)], [3, -1], 0, 1, 0, []⟩,
    ⟨[(5, ⟨-2, 0⟩)], [1], 0, 1, 0, []⟩,
    ⟨[(1, ⟨6, 0⟩)], [1], 0, 1, 0, [[zero, zero]]⟩,
    ⟨[(1, ⟨6, 0⟩)], [1], 0, 1, 0, [[zero, zero, zero]]⟩,
    ⟨[(1, ⟨4, 0⟩)], [-2, 1], 1, 1, 0, [[zero, zero, negOne]]⟩,
    ⟨[(1, ⟨-6, 0⟩)], [1, 1], 0, 1, 0, [[zero, negOne]]⟩,
    ⟨[(1, ⟨2, 0⟩)], [1, -5], 1, 1, 0, [[zero, negOne, zero]]⟩,
    ⟨[(1, ⟨8, 0⟩)], [1, 1], 1, 1, 0, [[zero, negOne, negOne]]⟩,
    ⟨[(1, ⟨-6, 0⟩)], [1], 1, 0, 0, [[zero, one, zero]]⟩,
    ⟨[(1, ⟨3, 0⟩)], [1, 2, 1], 2, 0, 0, [[negOne, zero]]⟩,
    ⟨[(1, ⟨-6, 0⟩)], [1, 2, 1], 2, 0, 0, [[negOne, negOne]]⟩,
    ⟨[(3, ⟨-1, 2⟩)], [1, 1], 1, 1, 0, [[one]]⟩,
    ⟨[(1, ⟨3, 0⟩)], [-1, 0, 1], 2, 0, 0, [[one, zero]]⟩,
    ⟨[(1, ⟨-2, 0⟩)], [1, 1], 1, 1, 0, [[one, zero, zero]]⟩,
    ⟨[(1, ⟨4, 0⟩)], [1, 1], 1, 1, 0, [[one, zero, negOne]]⟩]
  prim := [
    ⟨[(3, ⟨1, 1⟩)], [0, 1], 0, 0, 0, []⟩,
    ⟨[(3, ⟨1, 0⟩), (5, ⟨-2, 0⟩)], [1], 0, 0, 0, [one]⟩,
    ⟨[(3, ⟨-1, 2⟩)], [1], 0, 0, 0, [zero, one]⟩,
    ⟨[(1, ⟨6, 0⟩)], [-1, 1], 0, 0, 0, [zero, negOne]⟩,
    ⟨[(1, ⟨3, 0⟩)], [1, -2, 1], 1, 0, 0, [one, zero]⟩,
    ⟨[(3, ⟨-2, 2⟩)], [1], 0, 0, 0, [one, one]⟩,
    ⟨[(1, ⟨3, 0⟩)], [-1, 0, 1], 1, 0, 0, [negOne, zero]⟩,
    ⟨[(1, ⟨6, 0⟩)], [1, 0, -1], 1, 0, 0, [negOne, negOne]⟩,
    ⟨[(1, ⟨6, 0⟩)], [1], 0, 0, 0, [zero, negOne, zero]⟩,
    ⟨[(1, ⟨-12, 0⟩)], [1], 0, 0, 0, [zero, negOne, negOne]⟩,
    ⟨[(1, ⟨6, 0⟩)], [1], 0, 0, 0, [one, zero, zero]⟩,
    ⟨[(1, ⟨-12, 0⟩)], [1], 0, 0, 0, [one, zero, negOne]⟩,
    ⟨[(1, ⟨-8, 0⟩)], [1], 0, 0, 0, [zero, zero, zero, negOne]⟩,
    ⟨[(1, ⟨-6, 0⟩)], [1], 0, 0, 0, [zero, zero, one, zero]⟩,
    ⟨[(1, ⟨2, 0⟩)], [1], 0, 0, 0, [zero, zero, negOne, zero]⟩,
    ⟨[(1, ⟨8, 0⟩)], [1], 0, 0, 0, [zero, zero, negOne, negOne]⟩,
    ⟨[(1, ⟨-2, 0⟩)], [1], 0, 0, 0, [zero, one, zero, zero]⟩,
    ⟨[(1, ⟨4, 0⟩)], [1], 0, 0, 0, [zero, one, zero, negOne]⟩,
    ⟨[(1, ⟨6, 0⟩)], [1], 0, 0, 0, [one, zero, zero, zero]⟩,
    ⟨[(1, ⟨-4, 0⟩)], [1], 0, 0, 0, [one, zero, zero, negOne]⟩,
    ⟨[(1, ⟨-8, 0⟩)], [1], 0, 0, 0, [one, zero, negOne, zero]⟩,
    ⟨[(1, ⟨16, 0⟩)], [1], 0, 0, 0, [one, zero, negOne, negOne]⟩,
    ⟨[(1, ⟨-4, 0⟩)], [1], 0, 0, 0, [one, one, zero, zero]⟩,
    ⟨[(1, ⟨8, 0⟩)], [1], 0, 0, 0, [one, one, zero, negOne]⟩]
  value := [(3, ⟨1, 1⟩), (5, ⟨3, 0⟩), (9, ⟨-7, 59⟩)]

theorem hplCertTestP1_check : hplCertTestP1.check = true := by decide +kernel

theorem hplCertTestP1_density {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    i4P1HPLDensity x = hplCertDensity hplCertTestP1.density x := by
  have h0 := hx.1.ne'
  have h1 : 1 - x ≠ 0 := (sub_pos.2 hx.2).ne'
  have h2 : x - 1 = -(1 - x) := by ring
  simp only [i4P1HPLDensity, hplCertTestP1, h2]
  hpl_cert_dens
  field_simp
  ring

/-- The integral, with integrability. -/
theorem hplCertTestP1_integral : IntegrableOn i4P1HPLDensity (Ioo 0 1) ∧
    ∫ x in Ioo (0 : ℝ) 1, i4P1HPLDensity x =
      3 * zeta3 - 7 * π ^ 4 / 60 + π ^ 2 / 2 := by
  obtain ⟨hi, h⟩ := hplCertTestP1.integral_eq hplCertTestP1_check
    fun _ => hplCertTestP1_density
  refine ⟨hi, h.trans ?_⟩
  simp only [hplCertTestP1]
  hpl_cert_simp
  ring

end QED.ThreeLoopE
