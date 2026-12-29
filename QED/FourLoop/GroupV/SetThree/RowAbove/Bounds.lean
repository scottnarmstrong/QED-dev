/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Rows.BoundTest
public import QED.FourLoop.GroupV.SetThree.RowAbove.FunctionMatrix
public import QED.FourLoop.GroupV.SetThree.RowAbove.Numbers
public import QED.FourLoop.GroupV.SetThree.RowAbove.PathBounds
public import QED.FourLoop.GroupV.SetThree.RowAbove.System

/-!
# The bounds and the errors of the row for `t > 1`

The functions of the row are the combinations of the functions of the path with the matrix
`functionMatrix`. The theorems `legBounds0`, `legBounds1`, … test the bounds of the functions of
the row on each leg, which follow from the bounds of the functions of the path
(`legBoundTest_sound`, `farBoundTest_sound`, in `QED.FourLoop.GroupV.Rows.BoundTest`), with the
larger end `u / v` of the leg, and `t = 1` on the last leg, where the bounds are multiplied by
powers of `t`. `errorBound` is a bound of the sum of all errors of the row.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.SetThree.RowAbove

open QED.FourLoop.Passage QED.FourLoop.Passage.Leg QED.FourLoop.GroupV.Rows

/-- The bounds of the functions of the row on the leg 0. -/
theorem legBounds0 : legBoundTest pathBounds 19 16 (2 ^ boundExponent)
    functionMatrix functionBounds0 = true := by
  decide +kernel

/-- The bounds of the functions of the row on the leg 1. -/
theorem legBounds1 : legBoundTest pathBounds 3 2 (2 ^ boundExponent)
    functionMatrix functionBounds1 = true := by
  decide +kernel

/-- The bounds of the functions of the row on the leg 2. -/
theorem legBounds2 : legBoundTest pathBounds 11 4 (2 ^ boundExponent)
    functionMatrix functionBounds2 = true := by
  decide +kernel

/-- The bounds of the functions of the row on the leg 3. -/
theorem legBounds3 : legBoundTest pathBounds 13 2 (2 ^ boundExponent)
    functionMatrix functionBounds3 = true := by
  decide +kernel

/-- The bounds of the functions of the row on the leg 4. -/
theorem legBounds4 : legBoundTest pathBounds 18 1 (2 ^ boundExponent)
    functionMatrix functionBounds4 = true := by
  decide +kernel

/-- The bounds of the functions of the row on the leg 5. -/
theorem legBounds5 : legBoundTest pathBounds 48 1 (2 ^ boundExponent)
    functionMatrix functionBounds5 = true := by
  decide +kernel

/-- The bounds of the functions of the row on the leg 6. -/
theorem legBounds6 : legBoundTest pathBounds 1 1 (2 ^ boundExponent)
    functionMatrix functionBounds6 = true := by
  decide +kernel

/-- The matrix does not depend on `t`. -/
theorem isConstant_functionMatrix : isConstant functionMatrix = true := by decide +kernel

/-- The powers of `t` in the bounds of the functions of the row on the last leg. -/
theorem farExponents_ok : farExponentTest pathBounds functionMatrix farExponents = true := by
  decide +kernel

/-- A bound of the sum of the errors of the row. -/
def errorBound : ℚ := 4116 / 10 ^ 52

/-- **The sum of the errors of the row.** -/
theorem totalQ_le_errorBound : (numbersRow 6 points functionBounds farExponents
    residualBounds pointErrors errorExponent boundExponent).totalQ size ≤ errorBound :=
  totalQ_le (by decide +kernel) (by decide +kernel)

end QED.FourLoop.GroupV.SetThree.RowAbove
