/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.HPLCalculus
public import QED.Polylog.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Set (e), master I₄: the linear harmonic-polylogarithm primitive

The map `z = x / (1 + x)` sends the three letters of the integrated
linear ray to the harmonic alphabet. Partial fractions and integration
by parts reduce the primitive to words of length at most four.
-/

@[expose] public section

open Set Real QED.Polylog QED.Polylog.HPL

namespace QED.ThreeLoopE

open Letter

/-- The linear final-coordinate density expressed in the harmonic alphabet. -/
noncomputable def i4P1HPLDensity (x : ℝ) : ℝ :=
  (π ^ 2 * x + 4 * zeta3 - 3 * π ^ 2) / (2 * (x - 1))
    + (-6 / (x - 1)) * hpl [zero, zero] x
    + (-6 / (x - 1)) * hpl [zero, zero, zero] x
    + (-4 * (x - 2) / (x * (x - 1))) * hpl [zero, zero, negOne] x
    + (6 * (x + 1) / (x - 1)) * hpl [zero, negOne] x
    + (2 * (5 * x - 1) / (x * (x - 1))) * hpl [zero, negOne, zero] x
    + (-8 * (x + 1) / (x * (x - 1))) * hpl [zero, negOne, negOne] x
    + (-6 / x) * hpl [zero, one, zero] x
    + (3 * (x + 1) ^ 2 / x ^ 2) * hpl [negOne, zero] x
    + (-6 * (x + 1) ^ 2 / x ^ 2) * hpl [negOne, negOne] x
    + (π ^ 2 * (x + 1) / (3 * x * (x - 1))) * hpl [one] x
    + (3 * (x - 1) * (x + 1) / x ^ 2) * hpl [one, zero] x
    + (2 * (x + 1) / (x * (x - 1))) * hpl [one, zero, zero] x
    + (-4 * (x + 1) / (x * (x - 1))) * hpl [one, zero, negOne] x

/-- A primitive of the linear final-coordinate density. -/
noncomputable def i4P1HPLPrim (x : ℝ) : ℝ :=
  (π ^ 2 / 2) * x
    + (-8) * hpl [zero, zero, zero, negOne] x
    + (2) * hpl [zero, zero, negOne, zero] x
    + (8) * hpl [zero, zero, negOne, negOne] x
    + (-6) * hpl [zero, zero, one, zero] x
    + (6 * (x - 1)) * hpl [zero, negOne] x
    + (6) * hpl [zero, negOne, zero] x
    + (-12) * hpl [zero, negOne, negOne] x
    + (-π ^ 2 / 3) * hpl [zero, one] x
    + (-2) * hpl [zero, one, zero, zero] x
    + (4) * hpl [zero, one, zero, negOne] x
    + (3 * (x - x⁻¹)) * hpl [negOne, zero] x
    + (-6 * (x - x⁻¹)) * hpl [negOne, negOne] x
    + (-2 * zeta3 + π ^ 2) * hpl [one] x
    + (3 * (x - 2 + x⁻¹)) * hpl [one, zero] x
    + (6) * hpl [one, zero, zero] x
    + (6) * hpl [one, zero, zero, zero] x
    + (-4) * hpl [one, zero, zero, negOne] x
    + (-12) * hpl [one, zero, negOne] x
    + (-8) * hpl [one, zero, negOne, zero] x
    + (16) * hpl [one, zero, negOne, negOne] x
    + (-2 * π ^ 2 / 3) * hpl [one, one] x
    + (-4) * hpl [one, one, zero, zero] x
    + (8) * hpl [one, one, zero, negOne] x

theorem i4_hasDerivAt_p1_hpl_prim {x : ℝ} (hx : x ∈ Ioo 0 1) :
    HasDerivAt i4P1HPLPrim (i4P1HPLDensity x) x := by
  have hx0 := hx.1.ne'
  have hx1 : x - 1 ≠ 0 := sub_ne_zero.mpr hx.2.ne
  have hx1' : 1 - x ≠ 0 := (sub_pos.mpr hx.2).ne'
  have hxN : 1 + x ≠ 0 := (add_pos zero_lt_one hx.1).ne'
  have hI := hasDerivAt_id' x
  have hInv := hI.inv hx0
  have h₀ := hI.const_mul (π ^ 2 / 2)
  have h1 := (hasDerivAt_hpl_cons zero [zero, zero, negOne] hx).const_mul (-8)
  have h2 := (hasDerivAt_hpl_cons zero [zero, negOne, zero] hx).const_mul (2)
  have h3 := (hasDerivAt_hpl_cons zero [zero, negOne, negOne] hx).const_mul (8)
  have h4 := (hasDerivAt_hpl_cons zero [zero, one, zero] hx).const_mul (-6)
  have h5 := ((hI.sub_const 1).const_mul 6).mul (hasDerivAt_hpl_cons zero [negOne] hx)
  have h6 := (hasDerivAt_hpl_cons zero [negOne, zero] hx).const_mul (6)
  have h7 := (hasDerivAt_hpl_cons zero [negOne, negOne] hx).const_mul (-12)
  have h8 := (hasDerivAt_hpl_cons zero [one] hx).const_mul (-π ^ 2 / 3)
  have h9 := (hasDerivAt_hpl_cons zero [one, zero, zero] hx).const_mul (-2)
  have h10 := (hasDerivAt_hpl_cons zero [one, zero, negOne] hx).const_mul (4)
  have h11 := ((hI.sub hInv).const_mul 3).mul (hasDerivAt_hpl_cons negOne [zero] hx)
  have h12 := ((hI.sub hInv).const_mul (-6)).mul (hasDerivAt_hpl_cons negOne [negOne] hx)
  have h13 := (hasDerivAt_hpl_cons one [] hx).const_mul (-2 * zeta3 + π ^ 2)
  have h14 := (((hI.sub_const 2).add hInv).const_mul 3).mul (hasDerivAt_hpl_cons one [zero] hx)
  have h15 := (hasDerivAt_hpl_cons one [zero, zero] hx).const_mul (6)
  have h16 := (hasDerivAt_hpl_cons one [zero, zero, zero] hx).const_mul (6)
  have h17 := (hasDerivAt_hpl_cons one [zero, zero, negOne] hx).const_mul (-4)
  have h18 := (hasDerivAt_hpl_cons one [zero, negOne] hx).const_mul (-12)
  have h19 := (hasDerivAt_hpl_cons one [zero, negOne, zero] hx).const_mul (-8)
  have h20 := (hasDerivAt_hpl_cons one [zero, negOne, negOne] hx).const_mul (16)
  have h21 := (hasDerivAt_hpl_cons one [one] hx).const_mul (-2 * π ^ 2 / 3)
  have h22 := (hasDerivAt_hpl_cons one [one, zero, zero] hx).const_mul (-4)
  have h23 := (hasDerivAt_hpl_cons one [one, zero, negOne] hx).const_mul (8)
  have H5 := (((((h₀).add h1).add h2).add h3).add h4).add h5
  have H10 := (((((H5).add h6).add h7).add h8).add h9).add h10
  have H15 := (((((H10).add h11).add h12).add h13).add h14).add h15
  have H20 := (((((H15).add h16).add h17).add h18).add h19).add h20
  have h := (((H20).add h21).add h22).add h23
  refine h.congr_deriv ?_
  simp only [i4P1HPLDensity, hpl_nil, kernel_zero, kernel_one, kernel_negOne,
    mul_one, Pi.add_apply, Pi.sub_apply, Pi.inv_apply]
  field_simp [hx0, hx1, hx1', hxN]
  ring

end QED.ThreeLoopE

end
