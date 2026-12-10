/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4OuterExactElementary

/-!
# Set (e), master I₄: polynomially weighted finite parts

The scalar formulas obtained by polynomial division and integration
by parts are assembled from the elementary finite parts.
-/

@[expose] public section

open Polynomial

namespace QED.ThreeLoopE

/-- Finite part of an elementary polynomial primitive over a pole. -/
def i4ExactPolyOverPoleValue (n : Bool) (k e : I4ExactRational) : Option I4ExactFiniteValue := do
  let L ← i4ExactEndpointLog k e
  let K := I4ExactFiniteValue.rational k
  let E := I4ExactFiniteValue.rational e
  if n then
    return .mul (.constant (1 / 2)) (.add (.add (.mul (.constant (1 / 2)) (.pow E 2)) (.mul K E))
      (.mul (.pow K 2) L))
  else return .add E (.mul K L)

theorem i4_exact_poly_over_pole_value_sound {y : ℝ} (hy : 0 < y)
    {n : Bool} {k e s : I4ExactRational} {F : I4ExactFiniteValue}
    (hs : s.value y = 1 ∨ s.value y = -1) (h : i4ExactPolyOverPoleValue n k e = some F) :
    (i4OuterPolyOverPolePolynomial n (k.value y) (e.value y) (s.value y)).coeff 0 =
      F.value y := by
  obtain ⟨L, hL, h⟩ := Option.bind_eq_some_iff.mp h
  have hL' := i4_exact_endpoint_log_sound hy hL
  cases n
  · have h' : some _ = some F := h
    rw [← Option.some.inj h']
    simp [i4OuterPolyOverPolePolynomial, coeff_add, mul_coeff_zero, coeff_C_zero,
      i4_outer_affine_log_finite _ _ _ hs, hL', I4ExactFiniteValue.value]
  · have h' : some _ = some F := h
    rw [← Option.some.inj h']
    simp [i4OuterPolyOverPolePolynomial, coeff_add, mul_coeff_zero, coeff_C_zero,
      i4_outer_pow_coeff_zero,
      i4_outer_affine_log_finite _ _ _ hs, hL', I4ExactFiniteValue.value,
      I4ExactFiniteValue.constant, i4_exact_rational_value_constant]
    ring

/-- Finite part of an affine logarithm with a polynomial primitive over a pole. -/
def i4ExactLogPolyOverPoleValue (n : Bool) (a k e s : I4ExactRational) :
    Option I4ExactFiniteValue := do
  let L ← i4ExactLogPolyValue false a e
  let R ← i4ExactLogPoleValue a k e s
  let K := I4ExactFiniteValue.rational k
  if n then
    let M ← i4ExactLogPolyValue true a e
    return .mul (.constant (1 / 2)) (.add (.add M (.mul K L)) (.mul (.pow K 2) R))
  else return .add L (.mul K R)

theorem i4_exact_log_poly_over_pole_value_sound {y : ℝ} (hy : 0 < y)
    {n : Bool} {a k e s : I4ExactRational} {F : I4ExactFiniteValue}
    (hs : s.value y = 1 ∨ s.value y = -1) (h : i4ExactLogPolyOverPoleValue n a k e s = some F) :
    (i4OuterLogPolyOverPolePolynomial n (a.value y) (k.value y) (e.value y) (s.value y)).coeff 0 =
      F.value y := by
  obtain ⟨L, hL, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨R, hR, h⟩ := Option.bind_eq_some_iff.mp h
  have hL' := i4_exact_log_poly_value_sound hy hs hL
  have hR' := i4_exact_log_pole_value_sound hy hs hR
  cases n
  · have h' : some _ = some F := h
    rw [← Option.some.inj h']
    simp [i4OuterLogPolyOverPolePolynomial, coeff_add, mul_coeff_zero, coeff_C_zero,
      hL', hR', I4ExactFiniteValue.value]
  · obtain ⟨M, hM, h⟩ := Option.bind_eq_some_iff.mp h
    have hM' := i4_exact_log_poly_value_sound hy hs hM
    rw [← Option.some.inj h]
    simp [i4OuterLogPolyOverPolePolynomial, coeff_add, mul_coeff_zero, coeff_C_zero,
      i4_outer_pow_coeff_zero,
      hL', hR', hM', I4ExactFiniteValue.value, I4ExactFiniteValue.constant,
      i4_exact_rational_value_constant]

/-- Finite part of two affine logarithms with polynomial weight. -/
def i4ExactLogProductPolyValue (n : Bool) (a b e s : I4ExactRational) :
    Option I4ExactFiniteValue := do
  let A ← i4ExactEndpointLog a e
  let B ← i4ExactEndpointLog b e
  let L ← i4ExactLogPolyOverPoleValue n a b e s
  let R ← i4ExactLogPolyOverPoleValue n b a e s
  return .sub (.sub (.mul (.mul (i4ExactPolyPrimValue n e) A) B) L) R

theorem i4_exact_log_product_poly_value_sound {y : ℝ} (hy : 0 < y)
    {n : Bool} {a b e s : I4ExactRational} {F : I4ExactFiniteValue}
    (hs : s.value y = 1 ∨ s.value y = -1) (h : i4ExactLogProductPolyValue n a b e s = some F) :
    (i4OuterLogProductPolyPolynomial n (a.value y) (b.value y) (e.value y) (s.value y)).coeff 0 =
      F.value y := by
  obtain ⟨A, hA, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨B, hB, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨L, hL, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨R, hR, h⟩ := Option.bind_eq_some_iff.mp h
  rw [← Option.some.inj h]
  simp only [i4OuterLogProductPolyPolynomial, coeff_sub, mul_coeff_zero, coeff_C_zero,
    i4_outer_affine_log_finite _ _ _ hs, i4_exact_poly_prim_value_sound,
    i4_exact_endpoint_log_sound hy hA, i4_exact_endpoint_log_sound hy hB,
    i4_exact_log_poly_over_pole_value_sound hy hs hL,
    i4_exact_log_poly_over_pole_value_sound hy hs hR, I4ExactFiniteValue.value]

end QED.ThreeLoopE

end
