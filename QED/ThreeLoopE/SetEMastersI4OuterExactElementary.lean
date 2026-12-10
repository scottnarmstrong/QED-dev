/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4OuterExactLogProduct

/-!
# Set (e), master I₄: elementary finite parts

The affine logarithm and the single logarithm over a pole supply
the endpoint formulas for the polynomially weighted P1 atoms.
-/

@[expose] public section

open Real Polynomial

namespace QED.ThreeLoopE

/-- Finite logarithm with a unit endpoint direction. -/
def i4ExactEndpointLog (a e : I4ExactRational) : Option I4ExactFiniteValue := do
  let d ← e.subChecked a
  return .logarithm d

theorem i4_exact_endpoint_log_sound {y : ℝ} (hy : 0 < y)
    {a e : I4ExactRational} {F : I4ExactFiniteValue} (h : i4ExactEndpointLog a e = some F) :
    log (e.value y - a.value y) = F.value y := by
  obtain ⟨d, hd, h⟩ := Option.bind_eq_some_iff.mp h
  rw [← Option.some.inj h]
  exact congrArg log (i4_exact_rational_sub_checked_value hy hd).symm

/-- Finite part of one affine logarithm integrated over a simple pole. -/
def i4ExactLogPoleValue (a k e s : I4ExactRational) : Option I4ExactFiniteValue := do
  let d ← a.subChecked k
  let o ← d.sign
  let L ← i4ExactEndpointLog k e
  if o = .eq then return .mul (.constant (1 / 2)) (.pow L 2) else
    let D ← i4ExactRatioDilogValue k.neg (.constant 1) d (.constant 0) e s
    return .sub (.mul (.logarithm d) L) D

theorem i4_exact_log_pole_value_sound {y : ℝ} (hy : 0 < y)
    {a k e s : I4ExactRational} {F : I4ExactFiniteValue}
    (hs : s.value y = 1 ∨ s.value y = -1) (h : i4ExactLogPoleValue a k e s = some F) :
    (i4OuterLogPolePolynomial (a.value y) (k.value y) (e.value y) (s.value y)).coeff 0 =
      F.value y := by
  obtain ⟨d, hd, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨o, ho, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨L, hL, h⟩ := Option.bind_eq_some_iff.mp h
  have hd' := i4_exact_rational_sub_checked_value hy hd
  have ho' : a.value y = k.value y ↔ o = .eq := by
    rw [← sub_eq_zero, ← hd', i4_exact_rational_sign_eq_zero hy ho]
  have hL' := i4_exact_endpoint_log_sound hy hL
  by_cases ho₀ : o = .eq
  · rw [ite_eq_left ho₀] at h
    simp only [i4OuterLogPolePolynomial, ite_eq_left (ho'.2 ho₀), mul_coeff_zero,
      coeff_C_zero, i4_outer_pow_coeff_zero, i4_outer_affine_log_finite _ _ _ hs, hL']
    rw [← Option.some.inj h]
    simp [I4ExactFiniteValue.value, I4ExactFiniteValue.constant, i4_exact_rational_value_constant]
  · rw [ite_eq_right ho₀] at h
    obtain ⟨D, hD, h⟩ := Option.bind_eq_some_iff.mp h
    have hD' := i4_exact_ratio_dilog_value_sound hy hD
    simp only [i4_exact_rational_value_neg, i4_exact_rational_value_constant,
      Rat.cast_one, Rat.cast_zero, hd'] at hD'
    have hD'' : (i4OuterRatioDilogPolynomial (-k.value y) 1 (a.value y - k.value y)
        0 (e.value y) (s.value y)).coeff 0 = D.value y :=
      (i4_outer_ratio_dilog_finite _ _ _ _ _ _).trans hD'
    simp only [i4OuterLogPolePolynomial, ite_eq_right (ho₀ ∘ ho'.1), coeff_sub,
      mul_coeff_zero, coeff_C_zero, i4_outer_affine_log_finite _ _ _ hs,
      hL', hD'']
    rw [← Option.some.inj h]
    simp only [I4ExactFiniteValue.value, hd', ← neg_sub (a.value y), log_neg_eq_log]

/-- The arithmetic expression for the value of the elementary polynomial primitive. -/
def i4ExactPolyPrimValue (n : Bool) (e : I4ExactRational) : I4ExactFiniteValue :=
  if n then .mul (.constant (1 / 2)) (.pow (.rational e) 2) else .rational e

theorem i4_exact_poly_prim_value_sound (n : Bool) (y : ℝ) (e : I4ExactRational) :
    i4OuterPolyPrim n (e.value y) = (i4ExactPolyPrimValue n e).value y := by
  cases n <;> simp [i4OuterPolyPrim, i4ExactPolyPrimValue, I4ExactFiniteValue.value,
    I4ExactFiniteValue.constant, i4_exact_rational_value_constant]
  ring

/-- Finite part of a logarithm with polynomial weight. -/
def i4ExactLogPolyValue (n : Bool) (a e : I4ExactRational) : Option I4ExactFiniteValue := do
  let L ← i4ExactEndpointLog a e
  let A := I4ExactFiniteValue.rational a
  let E := I4ExactFiniteValue.rational e
  if n then
    return .sub (.mul (.mul (.constant (1 / 2)) (.sub (.pow E 2) (.pow A 2))) L)
      (.add (.mul (.constant (1 / 4)) (.pow E 2))
        (.mul (.constant (1 / 2)) (.mul A E)))
  else return .sub (.mul (.sub E A) L) E

theorem i4_exact_log_poly_value_sound {y : ℝ} (hy : 0 < y)
    {n : Bool} {a e s : I4ExactRational} {F : I4ExactFiniteValue}
    (hs : s.value y = 1 ∨ s.value y = -1) (h : i4ExactLogPolyValue n a e = some F) :
    (i4OuterLogPolyPolynomial n (a.value y) (e.value y) (s.value y)).coeff 0 =
      F.value y := by
  obtain ⟨L, hL, h⟩ := Option.bind_eq_some_iff.mp h
  have hL' := i4_exact_endpoint_log_sound hy hL
  cases n
  · have h' : some _ = some F := h
    rw [← Option.some.inj h']
    simp [i4OuterLogPolyPolynomial, coeff_sub, mul_coeff_zero, coeff_C_zero,
      i4_outer_affine_log_finite _ _ _ hs, hL', I4ExactFiniteValue.value]
  · have h' : some _ = some F := h
    rw [← Option.some.inj h']
    simp [i4OuterLogPolyPolynomial, coeff_sub, mul_coeff_zero, coeff_C_zero,
      i4_outer_affine_log_finite _ _ _ hs, hL', I4ExactFiniteValue.value,
      I4ExactFiniteValue.constant, i4_exact_rational_value_constant]
    ring

end QED.ThreeLoopE

end
