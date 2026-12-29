/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SetThree.Path.Rows02Part0

/-!
# Inserted values in rows of the path of set 3: the tests

The tests for 590 rows, from 1 to 795 in the groups 36 to 69: in each group of columns the sum of
the coefficients times the values of the labels is a multiple of the stored row. The names of the
tests are explained in `InsertedRows.lean`.
-/

@[expose] public section

open QED.Algebra.RatCert.Replay QED.FourLoop.GroupV.Path

namespace QED.FourLoop.GroupV.SetThree.Path.Rows02

-- one theorem after the other: each gives its memory back before the next one starts
set_option Elab.async false

/-- The stored values and the rows in the columns of the group 36. -/
theorem group36 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 36 = true := by decide +kernel

/-- The stored values and the rows in the columns of the group 37. -/
theorem group37 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 37 = true := by decide +kernel

/-- The stored values and the rows in the columns of the group 38. -/
theorem group38 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 38 = true := by decide +kernel

/-- The stored values and the rows in the columns of the group 39. -/
theorem group39 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 39 = true := by decide +kernel

/-- The stored values and the rows in the columns of the group 40. -/
theorem group40 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 40 = true := by decide +kernel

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

/-- The stored values and the rows in the columns of the group 51. -/
theorem group51 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 51 = true := by decide +kernel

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

/-- The stored values and the rows in the columns of the group 69. -/
theorem group69 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 69 = true := by decide +kernel

end QED.FourLoop.GroupV.SetThree.Path.Rows02

end
