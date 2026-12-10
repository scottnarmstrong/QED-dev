/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4OuterExactPolynomial
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Ring

/-!
# Set (e), master I₄: rational identities on the positive chart

A ratio of rational coefficient lists admits executable equality and
sign tests. Their real interpretations justify the branch decisions
for the finite parts of the primitive.
-/

@[expose] public section

namespace QED.ThreeLoopE

/-- Rational coefficients for the numerator and denominator of a rational function. -/
structure I4ExactRational where
  numerator : I4ExactPolynomial
  denominator : I4ExactPolynomial

namespace I4ExactRational

/-- Evaluate the rational function in the positive coordinate. -/
noncomputable def value (f : I4ExactRational) (y : ℝ) : ℝ :=
  I4ExactPolynomial.value y f.numerator / I4ExactPolynomial.value y f.denominator

/-- A constant rational function. -/
def constant (q : ℚ) : I4ExactRational := ⟨[q], [1]⟩

/-- The unit coordinate as a rational function of the positive coordinate. -/
def unitCoordinate : I4ExactRational := ⟨[0, 1], [1, 1]⟩

/-- Addition of exact rational functions. -/
def add (f g : I4ExactRational) : I4ExactRational :=
  ⟨I4ExactPolynomial.trim (I4ExactPolynomial.add
    (I4ExactPolynomial.mul f.numerator g.denominator)
    (I4ExactPolynomial.mul g.numerator f.denominator)),
    I4ExactPolynomial.trim (I4ExactPolynomial.mul f.denominator g.denominator)⟩

/-- Negation of an exact rational function. -/
def neg (f : I4ExactRational) : I4ExactRational :=
  ⟨I4ExactPolynomial.scale (-1) f.numerator, f.denominator⟩

/-- Subtraction of exact rational functions. -/
def sub (f g : I4ExactRational) : I4ExactRational := f.add g.neg

/-- Multiplication of exact rational functions. -/
def mul (f g : I4ExactRational) : I4ExactRational :=
  ⟨I4ExactPolynomial.trim (I4ExactPolynomial.mul f.numerator g.numerator),
    I4ExactPolynomial.trim (I4ExactPolynomial.mul f.denominator g.denominator)⟩

/-- Test whether the numerator lists only zero coefficients. -/
def zeroTest (f : I4ExactRational) : Bool := (I4ExactPolynomial.trim f.numerator).isEmpty

/-- Reciprocal of an exact rational function, with zero evaluated as zero. -/
def inverse (f : I4ExactRational) : I4ExactRational :=
  if f.zeroTest then constant 0 else ⟨f.denominator, f.numerator⟩

/-- Division of exact rational functions. -/
def div (f g : I4ExactRational) : I4ExactRational := f.mul g.inverse

/-- Test whether the denominator has strictly constant sign. -/
def denominatorTest (f : I4ExactRational) : Bool :=
  I4ExactPolynomial.positive f.denominator ||
    I4ExactPolynomial.positive (I4ExactPolynomial.scale (-1) f.denominator)

/-- Test whether both numerator and denominator have the same strict sign. -/
def positiveTest (f : I4ExactRational) : Bool :=
  (I4ExactPolynomial.positive f.numerator && I4ExactPolynomial.positive f.denominator) ||
    (I4ExactPolynomial.positive (I4ExactPolynomial.scale (-1) f.numerator) &&
      I4ExactPolynomial.positive (I4ExactPolynomial.scale (-1) f.denominator))

/-- Test whether the rational function is strictly negative. -/
def negativeTest (f : I4ExactRational) : Bool := f.neg.positiveTest

/-- Equality test by the two cross products of coefficient lists. -/
def equalTest (f g : I4ExactRational) : Bool :=
  I4ExactPolynomial.trim (I4ExactPolynomial.mul f.numerator g.denominator) ==
    I4ExactPolynomial.trim (I4ExactPolynomial.mul g.numerator f.denominator)

end I4ExactRational

theorem i4_exact_rational_value_constant (q : ℚ) (y : ℝ) :
    (I4ExactRational.constant q).value y = q := by
  simp [I4ExactRational.constant, I4ExactRational.value, I4ExactPolynomial.value]

theorem i4_exact_rational_value_unit_coordinate (y : ℝ) :
    I4ExactRational.unitCoordinate.value y = y / (1 + y) := by
  simp [I4ExactRational.unitCoordinate, I4ExactRational.value, I4ExactPolynomial.value]

private theorem i4_exact_poly_value_negative {y : ℝ} (hy : 0 < y) {p : I4ExactPolynomial}
    (h : I4ExactPolynomial.positive (I4ExactPolynomial.scale (-1) p) = true) :
    I4ExactPolynomial.value y p < 0 := by
  have hp := i4_exact_poly_value_positive hy h
  rwa [i4_exact_poly_value_scale, Rat.cast_neg, Rat.cast_one, neg_one_mul, neg_pos] at hp

theorem i4_exact_rational_denominator_ne {y : ℝ} (hy : 0 < y) {f : I4ExactRational}
    (h : f.denominatorTest = true) : I4ExactPolynomial.value y f.denominator ≠ 0 := by
  simp only [I4ExactRational.denominatorTest, Bool.or_eq_true] at h
  exact h.elim (fun h => (i4_exact_poly_value_positive hy h).ne')
    (fun h => (i4_exact_poly_value_negative hy h).ne)

theorem i4_exact_rational_value_add {y : ℝ} (hy : 0 < y) {f g : I4ExactRational}
    (hf : f.denominatorTest = true) (hg : g.denominatorTest = true) :
    (f.add g).value y = f.value y + g.value y := by
  simp only [I4ExactRational.value, I4ExactRational.add, i4_exact_poly_value_trim,
    i4_exact_poly_value_add, i4_exact_poly_value_mul]
  rw [div_add_div _ _ (i4_exact_rational_denominator_ne hy hf)
    (i4_exact_rational_denominator_ne hy hg)]
  ring

theorem i4_exact_rational_value_neg (f : I4ExactRational) (y : ℝ) :
    f.neg.value y = -f.value y := by
  simp only [I4ExactRational.neg, I4ExactRational.value, i4_exact_poly_value_scale,
    Rat.cast_neg, Rat.cast_one, neg_one_mul, neg_div]

theorem i4_exact_rational_value_sub {y : ℝ} (hy : 0 < y) {f g : I4ExactRational}
    (hf : f.denominatorTest = true) (hg : g.denominatorTest = true) :
    (f.sub g).value y = f.value y - g.value y := by
  have hgn : g.neg.denominatorTest = true := hg
  rw [I4ExactRational.sub, i4_exact_rational_value_add hy hf hgn,
    i4_exact_rational_value_neg, sub_eq_add_neg]

theorem i4_exact_rational_value_mul (f g : I4ExactRational) (y : ℝ) :
    (f.mul g).value y = f.value y * g.value y := by
  simp only [I4ExactRational.value, I4ExactRational.mul, i4_exact_poly_value_trim,
    i4_exact_poly_value_mul, div_mul_div_comm]

theorem i4_exact_rational_value_zero (f : I4ExactRational) (y : ℝ)
    (h : f.zeroTest = true) : f.value y = 0 := by
  have he : I4ExactPolynomial.trim f.numerator = [] := List.isEmpty_iff.mp h
  rw [I4ExactRational.value, ← i4_exact_poly_value_trim y f.numerator, he]
  exact zero_div _

theorem i4_exact_rational_value_inv (f : I4ExactRational) (y : ℝ) :
    f.inverse.value y = (f.value y)⁻¹ := by
  unfold I4ExactRational.inverse
  split
  · rename_i h
    rw [i4_exact_rational_value_constant, i4_exact_rational_value_zero f y h, inv_zero]
    exact Rat.cast_zero
  · exact (inv_div ..).symm

theorem i4_exact_rational_value_div (f g : I4ExactRational) (y : ℝ) :
    (f.div g).value y = f.value y / g.value y := by
  rw [I4ExactRational.div, i4_exact_rational_value_mul, i4_exact_rational_value_inv, div_eq_mul_inv]

theorem i4_exact_rational_value_positive {y : ℝ} (hy : 0 < y) {f : I4ExactRational}
    (h : f.positiveTest = true) : 0 < f.value y := by
  simp only [I4ExactRational.positiveTest, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact div_pos (i4_exact_poly_value_positive hy h₁) (i4_exact_poly_value_positive hy h₂)
  · exact div_pos_of_neg_of_neg (i4_exact_poly_value_negative hy h₁)
      (i4_exact_poly_value_negative hy h₂)

theorem i4_exact_rational_value_negative {y : ℝ} (hy : 0 < y) {f : I4ExactRational}
    (h : f.negativeTest = true) : f.value y < 0 := by
  have hp := i4_exact_rational_value_positive hy (f := f.neg) h
  rwa [i4_exact_rational_value_neg, neg_pos] at hp

theorem i4_exact_rational_value_eq {y : ℝ} (hy : 0 < y) {f g : I4ExactRational}
    (hf : f.denominatorTest = true) (hg : g.denominatorTest = true)
    (h : f.equalTest g = true) : f.value y = g.value y := by
  have h' := congrArg (I4ExactPolynomial.value y) (beq_iff_eq.mp h)
  simp only [i4_exact_poly_value_trim, i4_exact_poly_value_mul] at h'
  exact (div_eq_div_iff (i4_exact_rational_denominator_ne hy hf)
    (i4_exact_rational_denominator_ne hy hg)).2 h'

end QED.ThreeLoopE

end
