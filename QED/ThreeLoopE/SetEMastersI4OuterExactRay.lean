/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4OuterExactTerms
public import QED.ThreeLoopE.SetEMastersI4P1OuterMappedRay

/-!
# Set (e), master I₄: finite-part certificate for the mapped ray

On the positive chart a checked expression computes all eight
one-sided endpoint values of the four reciprocal intervals.
The signed sum gives the mapped ray, including its Jacobian.
-/

@[expose] public section

open Polynomial

namespace QED.ThreeLoopE

/-- Finite expression at the selected end and side of one reciprocal interval. -/
def i4ExactP1EndpointValue (j : I4OuterSector) (e : I4OuterRoot) (positiveSide : Bool) :
    I4ExactFiniteValue :=
  (i4ExactP1Endpoint j (i4ExactOuterRoot e) (.constant (if positiveSide then 1 else -1))).getD
    (.constant 0)

private theorem i4_exact_p1_endpoint_value_sound {y : ℝ} (hy : 0 < y)
    (j : I4OuterSector) (e : I4OuterRoot) (p : Bool)
    (h : (i4ExactP1Endpoint j (i4ExactOuterRoot e)
      (.constant (if p then 1 else -1))).isSome = true) :
    (i4P1OuterPrimPolynomial j (y / (1 + 2 * y)) (e.value (y / (1 + 2 * y)))
      (if p then 1 else -1)).coeff 0 = (i4ExactP1EndpointValue j e p).value y := by
  have he := i4_exact_outer_root_value hy e
  have hs : (I4ExactRational.constant (if p then 1 else -1)).value y =
      (if p then 1 else -1) := by
    cases p <;> simp [i4_exact_rational_value_constant]
  have hs' : (I4ExactRational.constant (if p then 1 else -1)).value y = 1 ∨
      (I4ExactRational.constant (if p then 1 else -1)).value y = -1 := by
    rw [hs]
    cases p
    · exact Or.inr rfl
    · exact Or.inl rfl
  have h' := (Option.getD_of_ne_none (Option.ne_none_iff_isSome.mpr h)
    (I4ExactFiniteValue.constant 0)).symm
  have H := i4_exact_p1_endpoint_sound hy j hs' h'
  rw [he, hs] at H
  exact H

/-- The two endpoint expressions in the orientation of the integral. -/
def i4ExactP1SectorValue (j : I4OuterSector) (a b : I4OuterRoot) : I4ExactFiniteValue :=
  .sub (i4ExactP1EndpointValue j b false) (i4ExactP1EndpointValue j a true)

/-- The mapped P1 ray in the positive coordinate, after scalar endpoint evaluation. -/
def i4ExactP1MappedValue : I4ExactFiniteValue :=
  .mul (.rational ⟨[1, 2, 1], [1, 4, 4]⟩)
    (.add (.add (.add (i4ExactP1SectorValue .low .zero .prod)
      (i4ExactP1SectorValue .low .prod .left)) (i4ExactP1SectorValue .mid .left .right))
      (i4ExactP1SectorValue .high .right .one))

private theorem endpoint_low_zero :
    (i4ExactP1Endpoint .low (i4ExactOuterRoot .zero) (.constant 1)).isSome = true := by
  decide +kernel

private theorem endpoint_low_prod_minus :
    (i4ExactP1Endpoint .low (i4ExactOuterRoot .prod) (.constant (-1))).isSome = true := by
  decide +kernel

private theorem endpoint_low_prod_plus :
    (i4ExactP1Endpoint .low (i4ExactOuterRoot .prod) (.constant 1)).isSome = true := by
  decide +kernel

private theorem endpoint_low_left :
    (i4ExactP1Endpoint .low (i4ExactOuterRoot .left) (.constant (-1))).isSome = true := by
  decide +kernel

private theorem endpoint_mid_left :
    (i4ExactP1Endpoint .mid (i4ExactOuterRoot .left) (.constant 1)).isSome = true := by
  decide +kernel

private theorem endpoint_mid_right :
    (i4ExactP1Endpoint .mid (i4ExactOuterRoot .right) (.constant (-1))).isSome = true := by
  decide +kernel

private theorem endpoint_high_right :
    (i4ExactP1Endpoint .high (i4ExactOuterRoot .right) (.constant 1)).isSome = true := by
  decide +kernel

private theorem endpoint_high_one :
    (i4ExactP1Endpoint .high (i4ExactOuterRoot .one) (.constant (-1))).isSome = true := by
  decide +kernel

theorem i4_exact_p1_mapped_value_sound {y : ℝ} (hy : 0 < y) :
    i4P1MappedRay (y / (1 + y)) = i4ExactP1MappedValue.value y := by
  have h₁ : 1 + y ≠ 0 := by positivity
  have h₂ : 1 + 2 * y ≠ 0 := by positivity
  have hZ : i4OuterHalfMap (y / (1 + y)) = y / (1 + 2 * y) := by
    have h₃ : 1 + y / (1 + y) ≠ 0 := by positivity
    unfold i4OuterHalfMap
    field_simp [h₁, h₂, h₃]
    ring
  have hJ : (1 + y / (1 + y))⁻¹ ^ 2 =
      (⟨[1, 2, 1], [1, 4, 4]⟩ : I4ExactRational).value y := by
    have h₃ : 1 + y / (1 + y) ≠ 0 := by positivity
    have h₄ : 1 + y * (4 + y * 4) = (1 + 2 * y) ^ 2 := by ring
    simp [I4ExactRational.value, I4ExactPolynomial.value, h₄]
    field_simp [h₁, h₂, h₃]
    ring
  have h (j : I4OuterSector) (e : I4OuterRoot) (p : Bool)
      (he : (i4ExactP1Endpoint j (i4ExactOuterRoot e)
        (.constant (if p then 1 else -1))).isSome = true) :
      (i4P1OuterPrimPolynomial j (y / (1 + 2 * y))
        (e.value (y / (1 + 2 * y))) (if p then 1 else -1)).coeff 0 =
          (i4ExactP1EndpointValue j e p).value y :=
    i4_exact_p1_endpoint_value_sound hy j e p he
  rw [i4P1MappedRay, hZ, hJ]
  simp only [i4ExactP1MappedValue, i4ExactP1SectorValue, I4ExactFiniteValue.value,
    i4P1OuterFiniteRay, i4P1OuterFiniteDifference]
  have h0 := h .low .zero true endpoint_low_zero
  have h1 := h .low .prod false endpoint_low_prod_minus
  have h2 := h .low .prod true endpoint_low_prod_plus
  have h3 := h .low .left false endpoint_low_left
  have h4 := h .mid .left true endpoint_mid_left
  have h5 := h .mid .right false endpoint_mid_right
  have h6 := h .high .right true endpoint_high_right
  have h7 := h .high .one false endpoint_high_one
  simp only [I4OuterRoot.value, ite_true, Bool.false_eq_true, ite_false] at h0 h1 h2 h3 h4 h5 h6 h7
  rw [h0, h1, h2, h3, h4, h5, h6, h7]

end QED.ThreeLoopE

end
