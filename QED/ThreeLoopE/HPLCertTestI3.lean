/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.HPLCert
public import QED.Polylog.LiN
import QED.Polylog.HPLLowWeight
import Mathlib.Tactic.FieldSimp

/-!
# Test of the reflective HPL evaluator: the last integral of the master I₃

The one-variable integral of weight five to which the offline route for `deriv setDI3F 0` reduces
the open value of the set (e) master I₃, stated with logarithms and dilogarithms. This file does not
prove that reduction. The density is entered as products of words; the checker shuffles them.
-/

@[expose] public section

open Real Set MeasureTheory QED.Polylog QED.Polylog.HPL

namespace QED.ThreeLoopE

open Letter

/-- The last integrand of the offline route for the first derivative of the master I₃. -/
noncomputable def hplCertTestI3Fun (z : ℝ) : ℝ :=
  2 * (Li 2 z + log z * log (1 - z)) * (8 * (Li 2 z + log z * log (1 - z))
      + 12 * (Li 2 (-z) + log z * log (1 + z)) - π ^ 2 / 3 - 5 * log z ^ 2) / z
    + log z ^ 2 * (2 * log z * (log (1 - z) + log (1 + z)) / z
      + (3 * log z ^ 2 - 4 * Li 2 (-z) - π ^ 2 / 3 - 4 * log z) / (1 - z))

/-- The certificate. -/
def hplCertTestI3 : HplCert where
  density := [
    ⟨[(1, ⟨16, 0⟩)], [1], 1, 0, 0, [[one, zero], [one, zero]]⟩,
    ⟨[(1, ⟨-24, 0⟩)], [1], 1, 0, 0, [[one, zero], [negOne, zero]]⟩,
    ⟨[(3, ⟨2, 2⟩)], [1], 1, 0, 0, [[one, zero]]⟩,
    ⟨[(1, ⟨20, 0⟩)], [1], 1, 0, 0, [[one, zero], [zero, zero]]⟩,
    ⟨[(1, ⟨-4, 0⟩)], [1], 1, 0, 0, [[zero, zero], [zero], [one]]⟩,
    ⟨[(1, ⟨4, 0⟩)], [1], 1, 0, 0, [[zero, zero], [zero], [negOne]]⟩,
    ⟨[(1, ⟨12, 0⟩)], [1], 0, 1, 0, [[zero, zero], [zero, zero]]⟩,
    ⟨[(1, ⟨8, 0⟩)], [1], 0, 1, 0, [[zero, zero], [zero, negOne]]⟩,
    ⟨[(3, ⟨-2, 2⟩)], [1], 0, 1, 0, [[zero, zero]]⟩,
    ⟨[(1, ⟨-8, 0⟩)], [1], 0, 1, 0, [[zero, zero], [zero]]⟩]
  prim := [
    ⟨[(3, ⟨2, 2⟩)], [1], 0, 0, 0, [zero, one, zero]⟩,
    ⟨[(3, ⟨-2, 2⟩)], [1], 0, 0, 0, [one, zero, zero]⟩,
    ⟨[(1, ⟨-24, 0⟩)], [1], 0, 0, 0, [one, zero, zero, zero]⟩,
    ⟨[(1, ⟨-12, 0⟩)], [1], 0, 0, 0, [zero, zero, zero, zero, one]⟩,
    ⟨[(1, ⟨12, 0⟩)], [1], 0, 0, 0, [zero, zero, zero, zero, negOne]⟩,
    ⟨[(1, ⟨8, 0⟩)], [1], 0, 0, 0, [zero, zero, zero, one, zero]⟩,
    ⟨[(1, ⟨12, 0⟩)], [1], 0, 0, 0, [zero, zero, zero, negOne, zero]⟩,
    ⟨[(1, ⟨28, 0⟩)], [1], 0, 0, 0, [zero, zero, one, zero, zero]⟩,
    ⟨[(1, ⟨12, 0⟩)], [1], 0, 0, 0, [zero, zero, negOne, zero, zero]⟩,
    ⟨[(1, ⟨48, 0⟩)], [1], 0, 0, 0, [zero, one, zero, zero, zero]⟩,
    ⟨[(1, ⟨32, 0⟩)], [1], 0, 0, 0, [zero, one, zero, one, zero]⟩,
    ⟨[(1, ⟨-24, 0⟩)], [1], 0, 0, 0, [zero, one, zero, negOne, zero]⟩,
    ⟨[(1, ⟨64, 0⟩)], [1], 0, 0, 0, [zero, one, one, zero, zero]⟩,
    ⟨[(1, ⟨-48, 0⟩)], [1], 0, 0, 0, [zero, one, negOne, zero, zero]⟩,
    ⟨[(1, ⟨12, 0⟩)], [1], 0, 0, 0, [zero, negOne, zero, zero, zero]⟩,
    ⟨[(1, ⟨-24, 0⟩)], [1], 0, 0, 0, [zero, negOne, zero, one, zero]⟩,
    ⟨[(1, ⟨-48, 0⟩)], [1], 0, 0, 0, [zero, negOne, one, zero, zero]⟩,
    ⟨[(1, ⟨72, 0⟩)], [1], 0, 0, 0, [one, zero, zero, zero, zero]⟩,
    ⟨[(1, ⟨24, 0⟩)], [1], 0, 0, 0, [one, zero, zero, zero, negOne]⟩,
    ⟨[(1, ⟨16, 0⟩)], [1], 0, 0, 0, [one, zero, zero, negOne, zero]⟩,
    ⟨[(1, ⟨8, 0⟩)], [1], 0, 0, 0, [one, zero, negOne, zero, zero]⟩]
  value := [(7, ⟨78, 0⟩), (9, ⟨4, 14⟩), (15, ⟨-28, 2⟩)]

theorem hplCertTestI3_check : hplCertTestI3.check = true := by decide +kernel

theorem hplCertTestI3_density {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    hplCertTestI3Fun x = hplCertDensity hplCertTestI3.density x := by
  have h0 := hx.1.ne'
  have h1 : 1 - x ≠ 0 := (sub_pos.2 hx.2).ne'
  simp only [hplCertTestI3Fun, hplCertTestI3]
  hpl_cert_dens
  simp only [hpl_zero, hpl_one hx, hpl_negOne hx, hpl_zero_zero, hpl_one_zero hx,
    hpl_negOne_zero hx, hpl_zero_negOne hx]
  field_simp
  ring

/-- The value of the integral, with integrability. -/
theorem hplCertTestI3_integral : IntegrableOn hplCertTestI3Fun (Ioo 0 1) ∧
    ∫ x in Ioo (0 : ℝ) 1, hplCertTestI3Fun x =
      4 * π ^ 4 / 15 + 78 * zeta5 - 28 / 3 * π ^ 2 * zeta3 := by
  obtain ⟨hi, h⟩ := hplCertTestI3.integral_eq hplCertTestI3_check fun _ => hplCertTestI3_density
  refine ⟨hi, h.trans ?_⟩
  simp only [hplCertTestI3]
  hpl_cert_simp
  ring

end QED.ThreeLoopE
