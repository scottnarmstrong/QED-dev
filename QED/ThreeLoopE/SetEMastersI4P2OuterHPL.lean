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
# Set (e), master I₄: the quadratic harmonic-polylogarithm primitive

The rational coefficients in the final-coordinate primitive are
linear combinations of the coordinate, its reciprocal, and a
constant. Differentiating gives a sum of harmonic polylogarithms
of weight at most four.
-/

@[expose] public section

open Set Real QED.Polylog QED.Polylog.HPL

namespace QED.ThreeLoopE

open Letter

/-- Coefficients of a weighted HPL with a Laurent polynomial of degrees minus one to one. -/
abbrev I4HPLTerm := ℝ × ℝ × ℝ × List Letter

/-- The list of harmonic terms in the primitive of the quadratic final-coordinate density. -/
noncomputable def i4P2HPLTerms : List I4HPLTerm :=
  [
    (18 * zeta3 + 14 * π ^ 2, 0, 0, []),
    (18, 0, 0, [zero, zero]),
    (0, -48, 0, [zero, zero, zero, zero, negOne]),
    (0, 12, 0, [zero, zero, zero, negOne]),
    (0, -20, 0, [zero, zero, zero, negOne, zero]),
    (0, 40, 0, [zero, zero, zero, negOne, negOne]),
    (0, -12, 0, [zero, zero, zero, one, zero]),
    (42, 4 * π ^ 2 / 3 + 20, 0, [zero, zero, negOne]),
    (0, 36, 0, [zero, zero, negOne, zero]),
    (0, -16, 0, [zero, zero, negOne, zero, zero]),
    (0, 68, 0, [zero, zero, negOne, zero, negOne]),
    (0, -12, 0, [zero, zero, negOne, negOne]),
    (0, 20, 0, [zero, zero, negOne, negOne, zero]),
    (0, -88, 0, [zero, zero, negOne, negOne, negOne]),
    (0, -28 * π ^ 2 / 3, 0, [zero, zero, one]),
    (0, -12, 0, [zero, zero, one, zero]),
    (0, -8, 0, [zero, zero, one, zero, zero]),
    (0, -80, 0, [zero, zero, one, zero, negOne]),
    (0, -96, 0, [zero, zero, one, one, zero]),
    (150, -150 + 2 * π ^ 2, 0, [zero, negOne]),
    (12, 84, -18, [zero, negOne, zero]),
    (0, -60, 0, [zero, negOne, zero, negOne]),
    (-24, -168, 36, [zero, negOne, negOne]),
    (0, -60, 0, [zero, negOne, negOne, zero]),
    (0, 120, 0, [zero, negOne, negOne, negOne]),
    (0, 4 * zeta3 - 2 * π ^ 2, 0, [zero, one]),
    (30, -48, 18, [zero, one, zero]),
    (0, -12, 0, [zero, one, zero, zero]),
    (0, -12, 0, [zero, one, zero, zero, zero]),
    (0, 8, 0, [zero, one, zero, zero, negOne]),
    (0, 24, 0, [zero, one, zero, negOne]),
    (0, 16, 0, [zero, one, zero, negOne, zero]),
    (0, -32, 0, [zero, one, zero, negOne, negOne]),
    (0, 4 * π ^ 2 / 3, 0, [zero, one, one]),
    (0, 8, 0, [zero, one, one, zero, zero]),
    (0, -16, 0, [zero, one, one, zero, negOne]),
    (π ^ 2, 0, -π ^ 2, [negOne]),
    (66, -18, -84, [negOne, zero]),
    (-30, 0, 30, [negOne, zero, negOne]),
    (-150, 0, 150, [negOne, negOne]),
    (-30, 0, 30, [negOne, negOne, zero]),
    (60, 0, -60, [negOne, negOne, negOne]),
    (4 * π ^ 2, -12 * zeta3 - 16 * π ^ 2 / 3 + 19 * π ^ 4 / 90, 4 * π ^ 2, [one]),
    (84, -48 * zeta3 - 168, 84, [one, zero]),
    (0, 2 * π ^ 2 / 3 + 16, 0, [one, zero, zero]),
    (0, 36, 0, [one, zero, zero, zero]),
    (0, 28, 0, [one, zero, zero, zero, zero]),
    (0, 12, 0, [one, zero, zero, zero, negOne]),
    (0, -24, 0, [one, zero, zero, negOne]),
    (0, -52, 0, [one, zero, zero, negOne, zero]),
    (0, 56, 0, [one, zero, zero, negOne, negOne]),
    (0, 72, 0, [one, zero, zero, one, zero]),
    (48, -128 + 32 * π ^ 2 / 3, 48, [one, zero, negOne]),
    (0, -48, 0, [one, zero, negOne, zero]),
    (0, -32, 0, [one, zero, negOne, zero, zero]),
    (0, 88, 0, [one, zero, negOne, zero, negOne]),
    (0, 96, 0, [one, zero, negOne, negOne]),
    (0, 88, 0, [one, zero, negOne, negOne, zero]),
    (0, -176, 0, [one, zero, negOne, negOne, negOne]),
    (0, 4 * π ^ 2 / 3, 0, [one, zero, one]),
    (0, 8, 0, [one, zero, one, zero, zero]),
    (0, -16, 0, [one, zero, one, zero, negOne]),
    (0, 8 * zeta3 - 4 * π ^ 2, 0, [one, one]),
    (48, -96, 48, [one, one, zero]),
    (0, -24, 0, [one, one, zero, zero]),
    (0, -24, 0, [one, one, zero, zero, zero]),
    (0, 16, 0, [one, one, zero, zero, negOne]),
    (0, 48, 0, [one, one, zero, negOne]),
    (0, 32, 0, [one, one, zero, negOne, zero]),
    (0, -64, 0, [one, one, zero, negOne, negOne]),
    (0, 8 * π ^ 2 / 3, 0, [one, one, one]),
    (0, 16, 0, [one, one, one, zero, zero]),
    (0, -32, 0, [one, one, one, zero, negOne])
  ]

/-- A primitive of the quadratic final-coordinate density. -/
noncomputable def i4P2HPLPrim (x : ℝ) : ℝ :=
  (i4P2HPLTerms.map fun (a, b, c, w) => (a * x + b + c * x⁻¹) * hpl w x).sum

/-- The quadratic final-coordinate density expressed in the harmonic alphabet. -/
noncomputable def i4P2HPLDensity (x : ℝ) : ℝ :=
    ((1620 * x ^ 2 * zeta3 + 990 * π ^ 2 * x ^ 2 - 540 * x * zeta3 - 960 * π ^ 2 * x - 19 * π ^ 4 *
        x - 270 * π ^ 2) / (90 * x * (x - 1))) * hpl [] x
    + (48 * zeta3 / (x - 1)) * hpl [zero] x
    + (2 * (27 * x - 51 - π ^ 2) / (3 * (x - 1))) * hpl [zero, zero] x
    + (-36 / (x - 1)) * hpl [zero, zero, zero] x
    + (-28 / (x - 1)) * hpl [zero, zero, zero, zero] x
    + (-12 * (5 * x - 4) / (x * (x - 1))) * hpl [zero, zero, zero, negOne] x
    + (6 * (7 * x ^ 2 - x - 2) / (x * (x - 1))) * hpl [zero, zero, negOne] x
    + (4 * (8 * x + 5) / (x * (x - 1))) * hpl [zero, zero, negOne, zero] x
    + (-8 * (2 * x + 5) / (x * (x - 1))) * hpl [zero, zero, negOne, negOne] x
    + (-12 * (7 * x - 1) / (x * (x - 1))) * hpl [zero, zero, one, zero] x
    + (2 * (171 * x ^ 2 - 14 * π ^ 2 * x + 24 * x - 147 - 2 * π ^ 2) / (3 * x * (x - 1))) * hpl
        [zero, negOne] x
    + (6 * (2 * x ^ 3 + 12 * x ^ 2 - 3 * x - 3) / (x ^ 2 * (x - 1))) * hpl [zero, negOne, zero] x
    + (16 * (x + 1) / (x * (x - 1))) * hpl [zero, negOne, zero, zero] x
    + (-4 * (5 * x + 17) / (x * (x - 1))) * hpl [zero, negOne, zero, negOne] x
    + (-12 * (x + 1) * (x + 3) * (2 * x - 1) / (x ^ 2 * (x - 1))) * hpl [zero, negOne, negOne] x
    + (-4 * (17 * x + 5) / (x * (x - 1))) * hpl [zero, negOne, negOne, zero] x
    + (88 * (x + 1) / (x * (x - 1))) * hpl [zero, negOne, negOne, negOne] x
    + (-4 * π ^ 2 * (8 * x - 7) / (3 * x * (x - 1))) * hpl [zero, one] x
    + (6 * (x - 1) * (5 * x + 3) / x ^ 2) * hpl [zero, one, zero] x
    + (-8 * (2 * x - 1) / (x * (x - 1))) * hpl [zero, one, zero, zero] x
    + (-16 * (4 * x - 5) / (x * (x - 1))) * hpl [zero, one, zero, negOne] x
    + (-96 / x) * hpl [zero, one, one, zero] x
    + (π ^ 2 * (x + 1) ^ 2 / x ^ 2) * hpl [negOne] x
    + (6 * (x + 1) * (8 * x + 11) / x ^ 2) * hpl [negOne, zero] x
    + (-30 * (x + 1) ^ 2 / x ^ 2) * hpl [negOne, zero, negOne] x
    + (-114 * (x + 1) ^ 2 / x ^ 2) * hpl [negOne, negOne] x
    + (-30 * (x + 1) ^ 2 / x ^ 2) * hpl [negOne, negOne, zero] x
    + (60 * (x + 1) ^ 2 / x ^ 2) * hpl [negOne, negOne, negOne] x
    + (2 * (x + 1) * (2 * π ^ 2 * x ^ 2 - 2 * x * zeta3 - 3 * π ^ 2 * x + 2 * π ^ 2) / (x ^ 2 * (x -
        1))) * hpl [one] x
    + (66 * (x - 1) * (x + 1) / x ^ 2) * hpl [one, zero] x
    + (12 * (x + 1) / (x * (x - 1))) * hpl [one, zero, zero] x
    + (12 * (x + 1) / (x * (x - 1))) * hpl [one, zero, zero, zero] x
    + (-8 * (x + 1) / (x * (x - 1))) * hpl [one, zero, zero, negOne] x
    + (24 * (x - 2) * (x + 1) * (2 * x - 1) / (x ^ 2 * (x - 1))) * hpl [one, zero, negOne] x
    + (-16 * (x + 1) / (x * (x - 1))) * hpl [one, zero, negOne, zero] x
    + (32 * (x + 1) / (x * (x - 1))) * hpl [one, zero, negOne, negOne] x
    + (-4 * π ^ 2 * (x + 1) / (3 * x * (x - 1))) * hpl [one, one] x
    + (48 * (x - 1) * (x + 1) / x ^ 2) * hpl [one, one, zero] x
    + (-8 * (x + 1) / (x * (x - 1))) * hpl [one, one, zero, zero] x
    + (16 * (x + 1) / (x * (x - 1))) * hpl [one, one, zero, negOne] x

private noncomputable def i4_p2_hpl_term_deriv (t : I4HPLTerm) (x : ℝ) : ℝ :=
  let (a, b, c, w) := t
  (a - c / x ^ 2) * hpl w x + (a * x + b + c * x⁻¹) *
    (match w with
      | [] => 0
      | e :: v => e.kernel x * hpl v x)

private theorem i4_deriv_p2_hpl_term (t : I4HPLTerm) {x : ℝ} (hx : x ∈ Ioo 0 1) :
    HasDerivAt (fun u =>
      let (a, b, c, w) := t
      (a * u + b + c * u⁻¹) * hpl w u)
      (i4_p2_hpl_term_deriv t x) x := by
  obtain ⟨a, b, c, w⟩ := t
  have hI := hasDerivAt_id' x
  have hX : HasDerivAt (fun u => a * u + b + c * u⁻¹) (a - c / x ^ 2) x := by
    have h := ((hI.const_mul a).add_const b).add ((hI.inv hx.1.ne').const_mul c)
    exact h.congr_deriv (by ring)
  cases w with
  | nil =>
    have hW : HasDerivAt (hpl []) 0 x := by
      rw [show hpl [] = fun _ => 1 from funext hpl_nil]
      exact hasDerivAt_const _ _
    exact hX.mul hW
  | cons p w => exact hX.mul (hasDerivAt_hpl_cons p w hx)

private theorem i4_deriv_p2_hpl_terms (L : List I4HPLTerm) {x : ℝ} (hx : x ∈ Ioo 0 1) :
    HasDerivAt (fun u =>
      (L.map fun (a, b, c, w) => (a * u + b + c * u⁻¹) * hpl w u).sum)
      (L.map fun v => i4_p2_hpl_term_deriv v x).sum x := by
  induction L with
  | nil => exact hasDerivAt_const x 0
  | cons a t ih => exact (i4_deriv_p2_hpl_term a hx).add ih

theorem i4_hasDerivAt_p2_hpl_prim {x : ℝ} (hx : x ∈ Ioo 0 1) :
    HasDerivAt i4P2HPLPrim (i4P2HPLDensity x) x := by
  refine (i4_deriv_p2_hpl_terms i4P2HPLTerms hx).congr_deriv ?_
  have hx1 : x - 1 ≠ 0 := sub_ne_zero.mpr hx.2.ne
  have hx1' : 1 - x ≠ 0 := (sub_pos.mpr hx.2).ne'
  have hxN : 1 + x ≠ 0 := (add_pos zero_lt_one hx.1).ne'
  simp only [i4P2HPLTerms, i4_p2_hpl_term_deriv, i4P2HPLDensity, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, hpl_nil, kernel_zero, kernel_one, kernel_negOne]
  field_simp [hx.1.ne', hx1, hx1', hxN]
  ring

end QED.ThreeLoopE

end
