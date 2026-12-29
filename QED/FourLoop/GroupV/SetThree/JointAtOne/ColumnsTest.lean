/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Rows.JointTest
public import QED.FourLoop.GroupV.SetThree.JointAtOne.Numbers
public import QED.FourLoop.GroupV.SetThree.JointAtOne.Weights
public import QED.FourLoop.GroupV.SetThree.PathSystem
public import QED.FourLoop.GroupV.SetThree.RowAbove.FunctionMatrix
public import QED.FourLoop.GroupV.SetThree.RowBelow.FunctionMatrix

/-!
# The equation of the joint of set 3 at `t = 1`: the tests

`columnTest` is the equation of the joint for each function of the path, as a test of numbers. The
kernel computes it for 30 functions at a time. The other theorems are the conditions on the stored
numbers. That the lists `partsBelow` and `partsAbove` belong to the two rows is a separate test.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.SetThree.JointAtOne

open QED.FourLoop.Passage QED.FourLoop.Passage.Leg QED.FourLoop.GroupV.Rows

noncomputable section

/-- The numbers of the test. The pole order is 5, and the polynomials have less than 32
coefficients. -/
def numbers : JointNumbers where
  K := 5
  len := 32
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

/-- The path system has 358 columns. -/
theorem length_pathSystem : pathSystem.all.length = 358 := by decide +kernel

/-- In each column of the path system the numbers of the functions increase and are below 358. -/
theorem entriesTest_pathSystem : (pathSystem.all.all fun c =>
    and (incr c.ent 0) (c.ent.all fun p => Nat.blt p.1 358)) = true := by decide +kernel

/-- The bound of the coefficients of the row `y`. -/
theorem absSum_solution : solution.all (fun l => Nat.ble (absSum l) solutionBound) = true := by
  decide +kernel

/-- The functions 0 to 29. -/
private theorem columns0 : withPacked base solution (fun U => numbers.columnsTest U
    ((pathSystem.all.drop 0).take 30) (RowBelow.functionMatrix.columns.drop 0)
    (RowAbove.functionMatrix.columns.drop 0) 0) = true := by decide +kernel

/-- The functions 30 to 59. -/
private theorem columns1 : withPacked base solution (fun U => numbers.columnsTest U
    ((pathSystem.all.drop 30).take 30) (RowBelow.functionMatrix.columns.drop 30)
    (RowAbove.functionMatrix.columns.drop 30) 30) = true := by decide +kernel

/-- The functions 60 to 89. -/
private theorem columns2 : withPacked base solution (fun U => numbers.columnsTest U
    ((pathSystem.all.drop 60).take 30) (RowBelow.functionMatrix.columns.drop 60)
    (RowAbove.functionMatrix.columns.drop 60) 60) = true := by decide +kernel

/-- The functions 90 to 119. -/
private theorem columns3 : withPacked base solution (fun U => numbers.columnsTest U
    ((pathSystem.all.drop 90).take 30) (RowBelow.functionMatrix.columns.drop 90)
    (RowAbove.functionMatrix.columns.drop 90) 90) = true := by decide +kernel

/-- The functions 120 to 149. -/
private theorem columns4 : withPacked base solution (fun U => numbers.columnsTest U
    ((pathSystem.all.drop 120).take 30) (RowBelow.functionMatrix.columns.drop 120)
    (RowAbove.functionMatrix.columns.drop 120) 120) = true := by decide +kernel

/-- The functions 150 to 179. -/
private theorem columns5 : withPacked base solution (fun U => numbers.columnsTest U
    ((pathSystem.all.drop 150).take 30) (RowBelow.functionMatrix.columns.drop 150)
    (RowAbove.functionMatrix.columns.drop 150) 150) = true := by decide +kernel

/-- The functions 180 to 209. -/
private theorem columns6 : withPacked base solution (fun U => numbers.columnsTest U
    ((pathSystem.all.drop 180).take 30) (RowBelow.functionMatrix.columns.drop 180)
    (RowAbove.functionMatrix.columns.drop 180) 180) = true := by decide +kernel

/-- The functions 210 to 239. -/
private theorem columns7 : withPacked base solution (fun U => numbers.columnsTest U
    ((pathSystem.all.drop 210).take 30) (RowBelow.functionMatrix.columns.drop 210)
    (RowAbove.functionMatrix.columns.drop 210) 210) = true := by decide +kernel

/-- The functions 240 to 269. -/
private theorem columns8 : withPacked base solution (fun U => numbers.columnsTest U
    ((pathSystem.all.drop 240).take 30) (RowBelow.functionMatrix.columns.drop 240)
    (RowAbove.functionMatrix.columns.drop 240) 240) = true := by decide +kernel

/-- The functions 270 to 299. -/
private theorem columns9 : withPacked base solution (fun U => numbers.columnsTest U
    ((pathSystem.all.drop 270).take 30) (RowBelow.functionMatrix.columns.drop 270)
    (RowAbove.functionMatrix.columns.drop 270) 270) = true := by decide +kernel

/-- The functions 300 to 329. -/
private theorem columns10 : withPacked base solution (fun U => numbers.columnsTest U
    ((pathSystem.all.drop 300).take 30) (RowBelow.functionMatrix.columns.drop 300)
    (RowAbove.functionMatrix.columns.drop 300) 300) = true := by decide +kernel

/-- The functions 330 to 357. -/
private theorem columns11 : withPacked base solution (fun U => numbers.columnsTest U
    ((pathSystem.all.drop 330).take 28) (RowBelow.functionMatrix.columns.drop 330)
    (RowAbove.functionMatrix.columns.drop 330) 330) = true := by decide +kernel

/-- **The equation of the joint**, for all functions of the path. -/
theorem columnTest (i : ℕ) (hi : i < 358) :
    numbers.columnTest (solution.map (packedValues base)) i (pathSystem.all.getD i default)
      (RowBelow.functionMatrix.columns.getD i []) (RowAbove.functionMatrix.columns.getD i []) =
        true := by
  have h : i < pathSystem.all.length := length_pathSystem ▸ hi
  rcases lt_or_ge i 30 with h' | h'
  · exact numbers.block_sound columns0 (by omega) (by omega) h
  rcases lt_or_ge i 60 with h' | h'
  · exact numbers.block_sound columns1 (by omega) (by omega) h
  rcases lt_or_ge i 90 with h' | h'
  · exact numbers.block_sound columns2 (by omega) (by omega) h
  rcases lt_or_ge i 120 with h' | h'
  · exact numbers.block_sound columns3 (by omega) (by omega) h
  rcases lt_or_ge i 150 with h' | h'
  · exact numbers.block_sound columns4 (by omega) (by omega) h
  rcases lt_or_ge i 180 with h' | h'
  · exact numbers.block_sound columns5 (by omega) (by omega) h
  rcases lt_or_ge i 210 with h' | h'
  · exact numbers.block_sound columns6 (by omega) (by omega) h
  rcases lt_or_ge i 240 with h' | h'
  · exact numbers.block_sound columns7 (by omega) (by omega) h
  rcases lt_or_ge i 270 with h' | h'
  · exact numbers.block_sound columns8 (by omega) (by omega) h
  rcases lt_or_ge i 300 with h' | h'
  · exact numbers.block_sound columns9 (by omega) (by omega) h
  rcases lt_or_ge i 330 with h' | h'
  · exact numbers.block_sound columns10 (by omega) (by omega) h
  exact numbers.block_sound columns11 (by omega) (by omega) h

end

end QED.FourLoop.GroupV.SetThree.JointAtOne
