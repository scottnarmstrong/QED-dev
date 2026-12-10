/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4P1OuterFiniteRay
public import QED.ThreeLoopE.SetEMastersI4P1OuterLogSquareFinite

/-!
# Set (e), master I₄: weighted scalar finite parts

Taking the constant coefficient commutes with the sums and products in
the primitive polynomials. Projecting each atom leaves the scalar
affine-quotient formulas used to evaluate a ray.
-/

@[expose] public section

open Real Polynomial

namespace QED.ThreeLoopE

theorem i4_outer_weighted_sum_coeff_zero {α : Type*} (L : List α) (c : α → ℝ)
    (p : α → Polynomial ℝ) :
    ((L.map fun a => C (c a) * p a).sum).coeff 0 =
      (L.map fun a => c a * (p a).coeff 0).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [List.map_cons, List.sum_cons, coeff_add, mul_coeff_zero,
      coeff_C_zero, ih]

/-- The finite dilogarithm value from the order and leading coefficient of its argument. -/
noncomputable def i4OuterArgumentFinite (a : I4OuterArg) (z e s : ℝ) : ℝ :=
  let u := i4OuterArgData a z
  let n := i4OuterLocalOrder u.2 e
  let v := i4OuterLocalUnit u.1 u.2 e s 0
  if n < 0 then
    (if 0 < v then π ^ 2 / 3 else -π ^ 2 / 6) - (1 / 2) * log v ^ 2
  else i4RealDilog (0 ^ n * v)

theorem i4_outer_argument_finite (a : I4OuterArg) (z e s : ℝ) :
    (i4OuterArgumentPolynomial a z e s).coeff 0 = i4OuterArgumentFinite a z e s := by
  by_cases hn : i4OuterLocalOrder (i4OuterArgData a z).2 e < 0
  · simp only [i4OuterArgumentPolynomial, i4OuterArgumentFinite, i4OuterDilogFactorPolynomial,
      i4OuterLogFactorPolynomial, ite_eq_left hn, coeff_sub, mul_coeff_zero, coeff_C_zero,
      i4_outer_pow_coeff_zero, coeff_add, coeff_X_zero, mul_zero, add_zero]
  · simp only [i4OuterArgumentPolynomial, i4OuterArgumentFinite, i4OuterDilogFactorPolynomial,
      ite_eq_right hn, coeff_C_zero]

/-- The finite part of an affine-log sum integrated against a polynomial divided by a pole. -/
noncomputable def i4OuterLogSumPolyFinite (n : Bool) (c₀ : ℝ) (v : List (ℝ × ℝ))
    (b e s : ℝ) : ℝ :=
  c₀ * (i4OuterPolyOverPolePolynomial n b e s).coeff 0 +
    (v.map fun q => q.1 * (i4OuterLogPolyOverPolePolynomial n q.2 b e s).coeff 0).sum

private theorem i4_outer_logsum_poly_finite (n : Bool) (c₀ : ℝ) (v : List (ℝ × ℝ)) (b e s : ℝ) :
    (i4OuterLogSumPolyPolynomial n c₀ v b e s).coeff 0 = i4OuterLogSumPolyFinite n c₀ v b e s := by
  simp only [i4OuterLogSumPolyPolynomial, i4OuterLogSumPolyFinite, coeff_add, mul_coeff_zero,
    coeff_C_zero, i4_outer_weighted_sum_coeff_zero]

/-- The finite part of a log product sum integrated over a pole. -/
noncomputable def i4OuterLogTimesFinite (c₀ : ℝ) (v : List (ℝ × ℝ)) (a b e s : ℝ) : ℝ :=
  c₀ * (i4OuterLogPolePolynomial a b e s).coeff 0 +
    (v.map fun q => q.1 * i4OuterLogProductPoleFinite a q.2 b e s).sum

private theorem i4_outer_logtimes_finite (c₀ : ℝ) (v : List (ℝ × ℝ)) (a b e s : ℝ)
    (hs : s = 1 ∨ s = -1) :
    (i4OuterLogTimesPolynomial c₀ v a b e s).coeff 0 = i4OuterLogTimesFinite c₀ v a b e s := by
  simp only [i4OuterLogTimesPolynomial, i4OuterLogTimesFinite, coeff_add, mul_coeff_zero,
    coeff_C_zero, i4_outer_weighted_sum_coeff_zero, i4_outer_log_product_pole_finite _ _ _ _ _ hs]

/-- Finite part of the polynomial-weight dilogarithm primitive. -/
noncomputable def i4OuterDilogPolyFinite (n : Bool) (a : I4OuterArg) (z e s : ℝ) : ℝ :=
  let u := i4OuterFactorPowers (i4OuterArgData a z).2
  let v := i4OuterFactorPowers (i4OuterCompData a z).2
  let c₀ := log (i4OuterCompData a z).1
  i4OuterPolyPrim n e * i4OuterArgumentFinite a z e s +
    (u.map fun q => q.1 * i4OuterLogSumPolyFinite n c₀ v q.2 e s).sum

private theorem i4_outer_dilog_poly_finite (n : Bool) (a : I4OuterArg) (z e s : ℝ) :
    (i4OuterDilogPolyPolynomial n a z e s).coeff 0 = i4OuterDilogPolyFinite n a z e s := by
  simp only [i4OuterDilogPolyPolynomial, i4OuterDilogPolyFinite, coeff_add, mul_coeff_zero,
    coeff_C_zero, i4_outer_weighted_sum_coeff_zero, i4_outer_argument_finite,
    i4_outer_logsum_poly_finite]

/-- Finite part of the simple-pole dilogarithm primitive. -/
noncomputable def i4OuterDilogPoleFinite (a : I4OuterArg) (z b e s : ℝ) : ℝ :=
  let u := i4OuterFactorPowers (i4OuterArgData a z).2
  let v := i4OuterFactorPowers (i4OuterCompData a z).2
  let c₀ := log (i4OuterCompData a z).1
  log (e - b) * i4OuterArgumentFinite a z e s +
    (u.map fun q => q.1 * i4OuterLogTimesFinite c₀ v b q.2 e s).sum

private theorem i4_outer_dilog_pole_finite (a : I4OuterArg) (z b e s : ℝ)
    (hs : s = 1 ∨ s = -1) :
    (i4OuterDilogPolePolynomial a z b e s).coeff 0 = i4OuterDilogPoleFinite a z b e s := by
  simp only [i4OuterDilogPolePolynomial, i4OuterDilogPoleFinite, coeff_add, mul_coeff_zero,
    i4_outer_weighted_sum_coeff_zero, i4_outer_argument_finite, i4_outer_affine_log_finite _ _ _ hs,
    i4_outer_logtimes_finite _ _ _ _ _ _ hs]

/-- Select the scalar finite part of a weighted atom of the reciprocal primitive. -/
noncomputable def i4OuterAtomFinite (w : I4OuterWeight) (a : I4OuterAtom)
    (z e s : ℝ) : ℝ :=
  match w, a with
  | .poly n, .unit => i4OuterPolyPrim n e
  | .poly n, .log r => (i4OuterLogPolyPolynomial n (r.value z) e s).coeff 0
  | .poly n, .logProduct r q =>
    (i4OuterLogProductPolyPolynomial n (r.value z) (q.value z) e s).coeff 0
  | .poly n, .dilog a => i4OuterDilogPolyFinite n a z e s
  | .pole p, .unit => log (e - p.value z)
  | .pole p, .log r => (i4OuterLogPolePolynomial (r.value z) (p.value z) e s).coeff 0
  | .pole p, .logProduct r q => i4OuterLogProductPoleFinite (r.value z) (q.value z) (p.value z) e s
  | .pole p, .dilog a => i4OuterDilogPoleFinite a z (p.value z) e s

theorem i4_outer_atom_finite (w : I4OuterWeight) (a : I4OuterAtom)
    (z e s : ℝ) (hs : s = 1 ∨ s = -1) :
    (i4OuterAtomPolynomial w a z e s).coeff 0 = i4OuterAtomFinite w a z e s := by
  cases w <;> cases a <;> simp only [i4OuterAtomPolynomial, i4OuterAtomFinite, coeff_C_zero,
    i4_outer_dilog_poly_finite, i4_outer_affine_log_finite _ _ _ hs,
    i4_outer_log_product_pole_finite _ _ _ _ _ hs, i4_outer_dilog_pole_finite _ _ _ _ _ hs]

theorem i4_p1_outer_prim_finite (j : I4OuterSector) (z e s : ℝ)
    (hs : s = 1 ∨ s = -1) :
    (i4P1OuterPrimPolynomial j z e s).coeff 0 =
      ((i4P1OuterTerms j z).map fun (c, w, a) => c * i4OuterAtomFinite w a z e s).sum := by
  unfold i4P1OuterPrimPolynomial
  change (((i4P1OuterTerms j z).map (fun q : ℝ × I4OuterWeight × I4OuterAtom =>
    C q.1 * i4OuterAtomPolynomial q.2.1 q.2.2 z e s)).sum).coeff 0 = _
  rw [i4_outer_weighted_sum_coeff_zero]
  simp only [i4_outer_atom_finite _ _ z e s hs]

end QED.ThreeLoopE

end
