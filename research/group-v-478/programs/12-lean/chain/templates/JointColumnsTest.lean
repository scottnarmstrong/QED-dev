/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

@@if numbers@@
public import QED.FourLoop.GroupV.Rows.JointTest
public import QED.FourLoop.GroupV.@@NS@@.JointAtOne.Numbers
public import QED.FourLoop.GroupV.@@NS@@.JointAtOne.Weights
public import QED.FourLoop.GroupV.@@NS@@.PathSystem
public import QED.FourLoop.GroupV.@@NS@@.RowAbove.FunctionMatrix
public import QED.FourLoop.GroupV.@@NS@@.RowBelow.FunctionMatrix
@@else@@
@@imports@@
@@fi@@

/-!
@@if whole@@
# The equation of the joint of @@NAME@@ at `t = 1`: the tests

`columnTest` is the equation of the joint for each function of the path, as a test of numbers. The
kernel computes it for @@block@@ functions at a time. The other theorems are the conditions on the stored
numbers. That the lists `partsBelow` and `partsAbove` belong to the two rows is a separate test.
@@fi@@
@@if only_numbers@@
# The equation of the joint of @@NAME@@ at `t = 1`: the numbers of the tests

`numbers` puts together the stored numbers of the joint, and the theorems are the conditions on
them. The equation for the functions of the path is tested in @@TESTS@@.
That the lists `partsBelow` and `partsAbove` belong to the two rows is a separate test.
@@fi@@
@@if only_tests@@
# The equation of the joint of @@NAME@@ at `t = 1`: the functions @@first@@ to @@last@@

The kernel computes the equation for @@block@@ functions of the path at a time. The theorem
`columnTest` puts all these tests together.
@@fi@@
@@if only_theorem@@
# The equation of the joint of @@NAME@@ at `t = 1`

`columnTest` is the equation of the joint for each function of the path, as a test of numbers. The
kernel computes it in @@TESTS@@.
@@fi@@
-/

@[expose] public section

namespace QED.FourLoop.GroupV.@@NS@@.JointAtOne

open QED.FourLoop.Passage QED.FourLoop.Passage.Leg QED.FourLoop.GroupV.Rows

noncomputable section

@@if numbers@@
/-- The numbers of the test. The pole order is @@K@@, and the polynomials have less than @@len@@
coefficients. -/
def numbers : JointNumbers where
  K := @@K@@
  len := @@len@@
  Y := solution
  pA := partsBelow
  pB := partsAbove
  ws := weights
  dA := matrixDenominatorBelow
  dB := matrixDenominatorAbove
  uA := factorBelow
  uB := factorAbove
  uY := solutionFactor
  M := commonDenominator
  B := base
  H := coefficientBound
  m := solutionBound

/-- The denominators of the weights divide the common denominator. -/
theorem denominatorsDivide_weights : denominatorsDivide numbers.M numbers.ws = true := by
  decide +kernel

/-- The path system has @@NF@@ columns. -/
theorem length_pathSystem : pathSystem.all.length = @@NF@@ := by decide +kernel

/-- In each column of the path system the numbers of the functions increase and are below @@NF@@. -/
theorem entriesTest_pathSystem : (pathSystem.all.all fun c =>
    and (incr c.ent 0) (c.ent.all fun p => Nat.blt p.1 @@NF@@)) = true := by decide +kernel

/-- The bound of the coefficients of the row `y`. -/
theorem absSum_solution : solution.all (fun l => Nat.ble (absSum l) solutionBound) = true := by
  decide +kernel

@@fi@@
@@if tests_here@@
@@tests@@

@@fi@@
@@if theorem@@
/-- **The equation of the joint**, for all functions of the path. -/
theorem columnTest (i : ℕ) (hi : i < @@NF@@) :
    numbers.columnTest (solution.map (packedValues base)) i (pathSystem.all.getD i default)
      (RowBelow.functionMatrix.columns.getD i []) (RowAbove.functionMatrix.columns.getD i []) =
        true := by
  have h : i < pathSystem.all.length := length_pathSystem ▸ hi
@@cases@@

@@fi@@
end

end QED.FourLoop.GroupV.@@NS@@.JointAtOne
