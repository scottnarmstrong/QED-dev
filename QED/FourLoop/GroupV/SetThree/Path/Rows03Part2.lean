/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SetThree.Path.Rows03Part0
public import QED.FourLoop.GroupV.Path.ChosenParts

/-!
# Inserted values in rows of the path of set 3: the tests

The tests for 55 rows, from 7 to 619 in the groups 40 to 64: in each group of columns the sum of the
coefficients times the values of the labels is a multiple of the stored row. The names of the tests
are explained in `InsertedRows.lean`.
-/

@[expose] public section

open QED.Algebra.RatCert.Replay QED.FourLoop.GroupV.Path

namespace QED.FourLoop.GroupV.SetThree.Path.Rows03

-- one theorem after the other: each gives its memory back before the next one starts
set_option Elab.async false

/-- The stored values in the columns of the group 40. -/
theorem labels40 : countIn Common.factors params 40 labelTree (labelChoice 40) 1342 = true := by
    decide +kernel

/-- The rows 0 to 54 of the list in the columns of the group 40. -/
theorem rows40_0 : rowsIn Common.factors RowFactors.factors params 40 chosenRows 9043 = true := by
    decide +kernel

/-- The stored values and the rows in the columns of the group 40. -/
theorem group40 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 40 = true := chosenInGroup_of_parts labels40 rows40_0 (by decide +kernel)

/-- The stored values and the rows in the columns of the group 41. -/
theorem group41 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 41 = true := by decide +kernel

/-- The stored values and the rows in the columns of the group 42. -/
theorem group42 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 42 = true := by decide +kernel

/-- The stored values and the rows in the columns of the group 43. -/
theorem group43 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 43 = true := by decide +kernel

/-- The stored values and the rows in the columns of the group 44. -/
theorem group44 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 44 = true := by decide +kernel

/-- The stored values and the rows in the columns of the group 45. -/
theorem group45 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 45 = true := by decide +kernel

/-- The stored values and the rows in the columns of the group 46. -/
theorem group46 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 46 = true := by decide +kernel

/-- The stored values and the rows in the columns of the group 47. -/
theorem group47 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 47 = true := by decide +kernel

/-- The stored values and the rows in the columns of the group 48. -/
theorem group48 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 48 = true := by decide +kernel

/-- The stored values and the rows in the columns of the group 49. -/
theorem group49 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 49 = true := by decide +kernel

/-- The stored values and the rows in the columns of the group 50. -/
theorem group50 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 50 = true := by decide +kernel

/-- The stored values in the columns of the group 51. -/
theorem labels51 : countIn Common.factors params 51 labelTree (labelChoice 51) 1411 = true := by
    decide +kernel

/-- The rows 0 to 54 of the list in the columns of the group 51. -/
theorem rows51_0 : rowsIn Common.factors RowFactors.factors params 51 chosenRows 9736 = true := by
    decide +kernel

/-- The stored values and the rows in the columns of the group 51. -/
theorem group51 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 51 = true := chosenInGroup_of_parts labels51 rows51_0 (by decide +kernel)

/-- The stored values and the rows in the columns of the group 52. -/
theorem group52 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 52 = true := by decide +kernel

/-- The stored values and the rows in the columns of the group 53. -/
theorem group53 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 53 = true := by decide +kernel

/-- The stored values and the rows in the columns of the group 54. -/
theorem group54 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 54 = true := by decide +kernel

/-- The stored values and the rows in the columns of the group 55. -/
theorem group55 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 55 = true := by decide +kernel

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

/-- The stored values in the columns of the group 63. -/
theorem labels63 : countIn Common.factors params 63 labelTree (labelChoice 63) 1343 = true := by
    decide +kernel

/-- The rows 0 to 14 of the list in the columns of the group 63. -/
theorem rows63_0 : rowsIn Common.factors RowFactors.factors params 63 (chosenRows.take 15) 4558 =
    true := by decide +kernel

/-- The rows 15 to 54 of the list in the columns of the group 63. -/
theorem rows63_1 : rowsIn Common.factors RowFactors.factors params 63 (chosenRows.drop 15) 4490 =
    true := by decide +kernel

/-- The stored values and the rows in the columns of the group 63. -/
theorem group63 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 63 = true := chosenInGroup_of_parts labels63 (rowsIn_append 15 rows63_0
    rows63_1) (by decide +kernel)

/-- The stored values in the columns of the group 64. -/
theorem labels64 : countIn Common.factors params 64 labelTree (labelChoice 64) 1343 = true := by
    decide +kernel

/-- The rows 0 to 14 of the list in the columns of the group 64. -/
theorem rows64_0 : rowsIn Common.factors RowFactors.factors params 64 (chosenRows.take 15) 4558 =
    true := by decide +kernel

/-- The rows 15 to 54 of the list in the columns of the group 64. -/
theorem rows64_1 : rowsIn Common.factors RowFactors.factors params 64 (chosenRows.drop 15) 4490 =
    true := by decide +kernel

/-- The stored values and the rows in the columns of the group 64. -/
theorem group64 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 64 = true := chosenInGroup_of_parts labels64 (rowsIn_append 15 rows64_0
    rows64_1) (by decide +kernel)

end QED.FourLoop.GroupV.SetThree.Path.Rows03

end
