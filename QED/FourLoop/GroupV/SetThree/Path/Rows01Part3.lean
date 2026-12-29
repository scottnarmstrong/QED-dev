/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SetThree.Path.Rows01Part0
public import QED.FourLoop.GroupV.Path.ChosenParts

/-!
# Inserted values in rows of the path of set 3: the tests

The tests for 116 rows, from 6 to 685 in the groups 69 to 87: in each group of columns the sum of
the coefficients times the values of the labels is a multiple of the stored row. The names of the
tests are explained in `InsertedRows.lean`.
-/

@[expose] public section

open QED.Algebra.RatCert.Replay QED.FourLoop.GroupV.Path

namespace QED.FourLoop.GroupV.SetThree.Path.Rows01

-- one theorem after the other: each gives its memory back before the next one starts
set_option Elab.async false

/-- The stored values and the rows in the columns of the group 69. -/
theorem group69 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 69 = true := by decide +kernel

/-- The stored values and the rows in the columns of the group 70. -/
theorem group70 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 70 = true := by decide +kernel

/-- The stored values in the columns of the group 71. -/
theorem labels71 : countIn Common.factors params 71 labelTree (labelChoice 71) 2053 = true := by
    decide +kernel

/-- The rows 0 to 53 of the list in the columns of the group 71. -/
theorem rows71_0 : rowsIn Common.factors RowFactors.factors params 71 (chosenRows.take 54) 3862 =
    true := by decide +kernel

/-- The rows 54 to 115 of the list in the columns of the group 71. -/
theorem rows71_1 : rowsIn Common.factors RowFactors.factors params 71 (chosenRows.drop 54) 3797 =
    true := by decide +kernel

/-- The stored values and the rows in the columns of the group 71. -/
theorem group71 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 71 = true := chosenInGroup_of_parts labels71 (rowsIn_append 54 rows71_0
    rows71_1) (by decide +kernel)

/-- The stored values and the rows in the columns of the group 72. -/
theorem group72 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 72 = true := by decide +kernel

/-- The stored values and the rows in the columns of the group 73. -/
theorem group73 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 73 = true := by decide +kernel

/-- The stored values and the rows in the columns of the group 74. -/
theorem group74 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 74 = true := by decide +kernel

/-- The stored values and the rows in the columns of the group 75. -/
theorem group75 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 75 = true := by decide +kernel

/-- The stored values and the rows in the columns of the group 76. -/
theorem group76 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 76 = true := by decide +kernel

/-- The stored values and the rows in the columns of the group 77. -/
theorem group77 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 77 = true := by decide +kernel

/-- The stored values and the rows in the columns of the group 78. -/
theorem group78 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 78 = true := by decide +kernel

/-- The stored values and the rows in the columns of the group 79. -/
theorem group79 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 79 = true := by decide +kernel

/-- The stored values and the rows in the columns of the group 80. -/
theorem group80 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 80 = true := by decide +kernel

/-- The stored values and the rows in the columns of the group 81. -/
theorem group81 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 81 = true := by decide +kernel

/-- The stored values and the rows in the columns of the group 82. -/
theorem group82 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 82 = true := by decide +kernel

/-- The stored values and the rows in the columns of the group 83. -/
theorem group83 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 83 = true := by decide +kernel

/-- The stored values and the rows in the columns of the group 84. -/
theorem group84 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 84 = true := by decide +kernel

/-- The stored values in the columns of the group 85. -/
theorem labels85 : countIn Common.factors params 85 labelTree (labelChoice 85) 1462 = true := by
    decide +kernel

/-- The rows 0 to 50 of the list in the columns of the group 85. -/
theorem rows85_0 : rowsIn Common.factors RowFactors.factors params 85 (chosenRows.take 51) 2864 =
    true := by decide +kernel

/-- The rows 51 to 115 of the list in the columns of the group 85. -/
theorem rows85_1 : rowsIn Common.factors RowFactors.factors params 85 (chosenRows.drop 51) 2551 =
    true := by decide +kernel

/-- The stored values and the rows in the columns of the group 85. -/
theorem group85 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 85 = true := chosenInGroup_of_parts labels85 (rowsIn_append 51 rows85_0
    rows85_1) (by decide +kernel)

/-- The stored values in the columns of the group 86. -/
theorem labels86 : countIn Common.factors params 86 labelTree (labelChoice 86) 1465 = true := by
    decide +kernel

/-- The rows 0 to 50 of the list in the columns of the group 86. -/
theorem rows86_0 : rowsIn Common.factors RowFactors.factors params 86 (chosenRows.take 51) 2873 =
    true := by decide +kernel

/-- The rows 51 to 115 of the list in the columns of the group 86. -/
theorem rows86_1 : rowsIn Common.factors RowFactors.factors params 86 (chosenRows.drop 51) 2553 =
    true := by decide +kernel

/-- The stored values and the rows in the columns of the group 86. -/
theorem group86 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 86 = true := chosenInGroup_of_parts labels86 (rowsIn_append 51 rows86_0
    rows86_1) (by decide +kernel)

/-- The stored values in the columns of the group 87. -/
theorem labels87 : countIn Common.factors params 87 labelTree (labelChoice 87) 1465 = true := by
    decide +kernel

/-- The rows 0 to 50 of the list in the columns of the group 87. -/
theorem rows87_0 : rowsIn Common.factors RowFactors.factors params 87 (chosenRows.take 51) 2873 =
    true := by decide +kernel

/-- The rows 51 to 115 of the list in the columns of the group 87. -/
theorem rows87_1 : rowsIn Common.factors RowFactors.factors params 87 (chosenRows.drop 51) 2553 =
    true := by decide +kernel

/-- The stored values and the rows in the columns of the group 87. -/
theorem group87 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 87 = true := chosenInGroup_of_parts labels87 (rowsIn_append 51 rows87_0
    rows87_1) (by decide +kernel)

end QED.FourLoop.GroupV.SetThree.Path.Rows01

end
