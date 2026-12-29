/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SetThree.Path.Rows04Part0

/-!
# Inserted values in rows of the path of set 3: the tests

The tests for the rows 63, 501, 502, 503, 504 and 505 in the groups 56 to 68: in each group of
columns the sum of the coefficients times the values of the labels is a multiple of the stored row.
The names of the tests are explained in `InsertedRows.lean`.
-/

@[expose] public section

open QED.Algebra.RatCert.Replay QED.FourLoop.GroupV.Path

namespace QED.FourLoop.GroupV.SetThree.Path.Rows04

-- one theorem after the other: each gives its memory back before the next one starts
set_option Elab.async false

/-- The stored values and the rows in the columns of the group 56. -/
theorem group56 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 56 = true := by decide +kernel

/-- The stored values and the rows in the columns of the group 57. -/
theorem group57 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 57 = true := by decide +kernel

/-- The stored values and the rows in the columns of the group 58. -/
theorem group58 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 58 = true := by decide +kernel

/-- The stored values and the rows in the columns of the group 59. -/
theorem group59 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 59 = true := by decide +kernel

/-- The stored values and the rows in the columns of the group 60. -/
theorem group60 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 60 = true := by decide +kernel

/-- The stored values and the rows in the columns of the group 61. -/
theorem group61 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 61 = true := by decide +kernel

/-- The stored values and the rows in the columns of the group 62. -/
theorem group62 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 62 = true := by decide +kernel

/-- The stored values and the rows in the columns of the group 63. -/
theorem group63 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 63 = true := by decide +kernel

/-- The stored values and the rows in the columns of the group 64. -/
theorem group64 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 64 = true := by decide +kernel

/-- The stored values and the rows in the columns of the group 65. -/
theorem group65 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 65 = true := by decide +kernel

/-- The stored values and the rows in the columns of the group 66. -/
theorem group66 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 66 = true := by decide +kernel

/-- The stored values and the rows in the columns of the group 67. -/
theorem group67 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 67 = true := by decide +kernel

/-- The stored values and the rows in the columns of the group 68. -/
theorem group68 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 68 = true := by decide +kernel

end QED.FourLoop.GroupV.SetThree.Path.Rows04

end
