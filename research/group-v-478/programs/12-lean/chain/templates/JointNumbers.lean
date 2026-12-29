/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Passage.RowLegHead
meta import QED.FourLoop.GroupV.Rows.JointText

/-!
# The numbers of the joint of the two rows of @@NAME@@ at `t = 1`

A program has written these numbers, and `stored_singular_terms`, `stored_polynomial_tree`
(`QED.FourLoop.GroupV.Rows.JointText`) only read them. The row below one has @@N_below@@ functions, the row
above one @@N_above@@.

* `termsBelow`, `termsAbove`: the singular terms of the two rows at `t = 1`, by functions and terms,
  with the denominators `denominatorBelow`, `denominatorAbove`;
* `partsBelow`, `partsAbove`: the first Taylor coefficients at `t = 1` of the parts of these terms
  without logarithm and without root, one list for each function;
* `solution`: the row `y` of the joint in powers of `t - 1`, with the denominator
  `solutionDenominator`, one list for each of the @@NF@@ functions of the path.

The other numbers are the factors and bounds of the test (`JointNumbers`).
-/

@[expose] public section

set_option linter.style.longLine false

namespace QED.FourLoop.GroupV.@@NS@@.JointAtOne

stored_singular_terms termsBelow "@@terms_below@@"

stored_singular_terms termsAbove "@@terms_above@@"

stored_polynomial_tree partsBelow "@@parts_below@@"

stored_polynomial_tree partsAbove "@@parts_above@@"

stored_polynomial_tree solution "@@solution@@"

/-- The denominator of the singular terms of the row below one. -/
def denominatorBelow : ℕ := @@denominatorBelow@@

/-- The denominator of the singular terms of the row above one. -/
def denominatorAbove : ℕ := @@denominatorAbove@@

/-- The denominator of the row `y`. -/
def solutionDenominator : ℕ := @@solutionDenominator@@

/-- A common denominator of the matrix of the functions of the row below one. -/
def matrixDenominatorBelow : ℕ := @@matrixDenominatorBelow@@

/-- A common denominator of the matrix of the functions of the row above one. -/
def matrixDenominatorAbove : ℕ := @@matrixDenominatorAbove@@

/-- The common denominator of all terms of the joint. -/
def commonDenominator : ℕ := @@commonDenominator@@

/-- The factor of the finite part of the row below one. -/
def factorBelow : ℕ := @@factorBelow@@

/-- The factor of the finite part of the row above one. -/
def factorAbove : ℕ := @@factorAbove@@

/-- The factor of the row `y`. -/
def solutionFactor : ℕ := @@solutionFactor@@

/-- A bound of the sum of the absolute values of the coefficients in each list of `solution`. -/
def solutionBound : ℕ := @@solutionBound@@

/-- A bound of the coefficients in the test. -/
def coefficientBound : ℕ := @@coefficientBound@@

/-- The number at which the test computes the sums over the path system. -/
def base : ℕ := @@base@@

end QED.FourLoop.GroupV.@@NS@@.JointAtOne
