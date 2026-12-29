/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Rows.BoundTest
public import QED.FourLoop.GroupV.SetThree.RowBelow.FunctionMatrix
public import QED.FourLoop.GroupV.SetThree.RowBelow.Numbers
public import QED.FourLoop.GroupV.SetThree.RowBelow.PathBounds
public import QED.FourLoop.GroupV.SetThree.RowBelow.System

/-!
# The bounds and the errors of the row for `0 < t < 1`

The functions of the row are the combinations of the functions of the path with the matrix
`functionMatrix`. The theorems `legBounds0`, `legBounds1`, … test the bounds of the functions of
the row on each leg, which follow from the bounds of the functions of the path
(`legBoundTest_sound`, in `QED.FourLoop.GroupV.Rows.BoundTest`), with the larger end `u / v` of
the leg. `errorBound` is a bound of the sum of all errors of the row.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.SetThree.RowBelow

open QED.FourLoop.Passage QED.FourLoop.Passage.Leg QED.FourLoop.GroupV.Rows

/-- The bounds of the functions of the path without the powers of `t`. -/
noncomputable def pathBoundsZero : ITree (ℕ × ℕ) := pathBounds.map fun p => (p.1, 0)

/-- The matrix has a factor `t` in the columns of the functions with a bound `a * t`. -/
theorem dropFactorTest_pathBounds : dropFactorTest pathBounds functionMatrix = true := by
  decide +kernel

/-- The bounds of the functions of the row on the leg 0. -/
theorem legBounds0 : legBoundTest pathBoundsZero 3 16 (2 ^ boundExponent)
    (dropFactor pathBounds functionMatrix) functionBounds0 = true := by
  decide +kernel

/-- The bounds of the functions of the row on the leg 1. -/
theorem legBounds1 : legBoundTest pathBoundsZero 19 32 (2 ^ boundExponent)
    (dropFactor pathBounds functionMatrix) functionBounds1 = true := by
  decide +kernel

/-- The bounds of the functions of the row on the leg 2. -/
theorem legBounds2 : legBoundTest pathBoundsZero 13 16 (2 ^ boundExponent)
    (dropFactor pathBounds functionMatrix) functionBounds2 = true := by
  decide +kernel

/-- The bounds of the functions of the row on the leg 3. -/
theorem legBounds3 : legBoundTest pathBoundsZero 15 16 (2 ^ boundExponent)
    (dropFactor pathBounds functionMatrix) functionBounds3 = true := by
  decide +kernel

/-- The bounds of the functions of the row on the leg 4. -/
theorem legBounds4 : legBoundTest pathBoundsZero 1 1 (2 ^ boundExponent)
    (dropFactor pathBounds functionMatrix) functionBounds4 = true := by
  decide +kernel

/-- A bound of the sum of the errors of the row, up to the end of its last leg. -/
def errorBound : ℚ := 1380489 / 10 ^ 52

/-- **The sum of the errors of the row.** -/
theorem errorUpToRat_le_errorBound : errorUpToRat (numbersRow 5 points functionBounds farExponents
    residualBounds pointErrors errorExponent boundExponent) size 4 ≤ errorBound :=
  errorUpToRat_le (by decide +kernel) (by decide +kernel)

end QED.FourLoop.GroupV.SetThree.RowBelow
