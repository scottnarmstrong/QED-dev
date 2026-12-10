/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Basic.Real.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Ring

/-!
# Set (e), master I₄: exact polynomial certificates for branch tests

Coefficient lists give executable rational polynomial arithmetic. In
the positive coordinate, coefficient signs certify the signs of the
real polynomial values used in the reciprocal endpoint branches.
-/

@[expose] public section

namespace QED.ThreeLoopE

/-- Rational coefficients of a polynomial in increasing order of degree. -/
abbrev I4ExactPolynomial := List ℚ

/-- Evaluate rational coefficients by Horner's rule. -/
noncomputable def I4ExactPolynomial.value (x : ℝ) : I4ExactPolynomial → ℝ
  | [] => 0
  | a :: p => (a : ℝ) + x * I4ExactPolynomial.value x p

/-- Add two finite rational coefficient lists. -/
def I4ExactPolynomial.add : I4ExactPolynomial → I4ExactPolynomial → I4ExactPolynomial
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: I4ExactPolynomial.add p q

/-- Multiply each rational coefficient by the same scalar. -/
def I4ExactPolynomial.scale (a : ℚ) (p : I4ExactPolynomial) : I4ExactPolynomial :=
  p.map (a * ·)

/-- Multiply two polynomials by recursive convolution. -/
def I4ExactPolynomial.mul : I4ExactPolynomial → I4ExactPolynomial → I4ExactPolynomial
  | [], _ => []
  | a :: p, q => I4ExactPolynomial.add (I4ExactPolynomial.scale a q)
    (0 :: I4ExactPolynomial.mul p q)

/-- Remove trailing zero coefficients from a polynomial. -/
def I4ExactPolynomial.trim : I4ExactPolynomial → I4ExactPolynomial
  | [] => []
  | a :: w =>
    match I4ExactPolynomial.trim w with
    | [] => if a = 0 then [] else [a]
    | b :: w => a :: b :: w

theorem i4_exact_poly_value_add (x : ℝ) (p q : I4ExactPolynomial) :
    I4ExactPolynomial.value x (I4ExactPolynomial.add p q) =
      I4ExactPolynomial.value x p + I4ExactPolynomial.value x q := by
  induction p generalizing q with
  | nil => simp [I4ExactPolynomial.add, I4ExactPolynomial.value]
  | cons a p ih =>
    cases q with
    | nil => simp [I4ExactPolynomial.add, I4ExactPolynomial.value]
    | cons b q =>
      simp only [I4ExactPolynomial.add, I4ExactPolynomial.value, Rat.cast_add, ih]
      ring

theorem i4_exact_poly_value_scale (x : ℝ) (a : ℚ) (p : I4ExactPolynomial) :
    I4ExactPolynomial.value x (I4ExactPolynomial.scale a p) =
      (a : ℝ) * I4ExactPolynomial.value x p := by
  induction p with
  | nil => simp [I4ExactPolynomial.scale, I4ExactPolynomial.value]
  | cons b p ih =>
    change ((a * b : ℚ) : ℝ) + x * I4ExactPolynomial.value x (I4ExactPolynomial.scale a p) =
      (a : ℝ) * ((b : ℝ) + x * I4ExactPolynomial.value x p)
    rw [ih, Rat.cast_mul]
    ring

theorem i4_exact_poly_value_mul (x : ℝ) (p q : I4ExactPolynomial) :
    I4ExactPolynomial.value x (I4ExactPolynomial.mul p q) =
      I4ExactPolynomial.value x p * I4ExactPolynomial.value x q := by
  induction p with
  | nil => simp [I4ExactPolynomial.mul, I4ExactPolynomial.value]
  | cons a p ih =>
    simp only [I4ExactPolynomial.mul, i4_exact_poly_value_add, i4_exact_poly_value_scale,
      I4ExactPolynomial.value, Rat.cast_zero, zero_add, ih]
    ring

theorem i4_exact_poly_value_trim (x : ℝ) (p : I4ExactPolynomial) :
    I4ExactPolynomial.value x (I4ExactPolynomial.trim p) = I4ExactPolynomial.value x p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    cases h : I4ExactPolynomial.trim p with
    | nil =>
      simp only [h, I4ExactPolynomial.value] at ih
      simp only [I4ExactPolynomial.trim, h, I4ExactPolynomial.value, ← ih, mul_zero, add_zero]
      split
      · simp_all [I4ExactPolynomial.value]
      · simp [I4ExactPolynomial.value]
    | cons b q => simp [I4ExactPolynomial.trim, I4ExactPolynomial.value, ← ih, h]

/-- Every coefficient is nonnegative. -/
def I4ExactPolynomial.nonnegative (p : I4ExactPolynomial) : Bool :=
  p.all fun a => decide (0 ≤ a)

/-- Every coefficient is nonnegative and at least one is positive. -/
def I4ExactPolynomial.positive (p : I4ExactPolynomial) : Bool :=
  I4ExactPolynomial.nonnegative p && p.any fun a => decide (0 < a)

theorem i4_exact_poly_value_nonnegative {x : ℝ} (hx : 0 ≤ x) {p : I4ExactPolynomial}
    (hp : I4ExactPolynomial.nonnegative p = true) :
    0 ≤ I4ExactPolynomial.value x p := by
  induction p with
  | nil => exact le_rfl
  | cons a p ih =>
    have h : 0 ≤ a ∧ I4ExactPolynomial.nonnegative p = true := by
      simpa only [I4ExactPolynomial.nonnegative, List.all_cons, Bool.and_eq_true,
        decide_eq_true_eq] using hp
    exact add_nonneg (Rat.cast_nonneg.mpr h.1) (mul_nonneg hx (ih h.2))

theorem i4_exact_poly_value_positive {x : ℝ} (hx : 0 < x) {p : I4ExactPolynomial}
    (hp : I4ExactPolynomial.positive p = true) :
    0 < I4ExactPolynomial.value x p := by
  induction p with
  | nil => simp [I4ExactPolynomial.positive] at hp
  | cons a p ih =>
    have h : 0 ≤ a ∧ I4ExactPolynomial.nonnegative p = true ∧
        (0 < a ∨ (p.any fun c => decide (0 < c)) = true) := by
      simpa only [I4ExactPolynomial.positive, I4ExactPolynomial.nonnegative, List.all_cons,
        List.any_cons, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, and_assoc] using hp
    rcases h.2.2 with ha | hp
    · exact add_pos_of_pos_of_nonneg (Rat.cast_pos.mpr ha)
        (mul_nonneg hx.le (i4_exact_poly_value_nonnegative hx.le h.2.1))
    · exact add_pos_of_nonneg_of_pos (Rat.cast_nonneg.mpr h.1)
        (mul_pos hx (ih (by simp [I4ExactPolynomial.positive, h.2.1, hp])))

end QED.ThreeLoopE

end
