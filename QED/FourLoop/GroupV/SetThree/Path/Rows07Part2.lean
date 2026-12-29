/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SetThree.Path.Rows07Part0
public import QED.FourLoop.GroupV.Path.CutGroupsSound

/-!
# Inserted values in rows of the path of set 3: the tests

The tests for the rows 2, 3, 439, 440, 441 and 442 in the groups 38 to 91: in each group of columns
the sum of the coefficients times the values of the labels is a multiple of the stored row. The
names of the tests are explained in `InsertedRows.lean`.
-/

@[expose] public section

open QED.Algebra.RatCert.Replay QED.FourLoop.GroupV.Path

namespace QED.FourLoop.GroupV.SetThree.Path.Rows07

-- one theorem after the other: each gives its memory back before the next one starts
set_option Elab.async false

/-- The stored values and the rows in the columns of the group 38. -/
theorem group38 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 38 = true := chosenInGroup_of_cut chosen shape (by decide +kernel)

/-- The stored values and the rows in the columns of the group 39. -/
theorem group39 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 39 = true := chosenInGroup_of_cut chosen shape (by decide +kernel)

/-- The stored values and the rows in the columns of the group 40. -/
theorem group40 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 40 = true := chosenInGroup_of_cut chosen shape (by decide +kernel)

/-- The stored values and the rows in the columns of the group 41. -/
theorem group41 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 41 = true := chosenInGroup_of_cut chosen shape (by decide +kernel)

/-- The stored values and the rows in the columns of the group 42. -/
theorem group42 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 42 = true := chosenInGroup_of_cut chosen shape (by decide +kernel)

/-- The stored values and the rows in the columns of the group 43. -/
theorem group43 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 43 = true := chosenInGroup_of_cut chosen shape (by decide +kernel)

/-- The stored values and the rows in the columns of the group 44. -/
theorem group44 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 44 = true := chosenInGroup_of_cut chosen shape (by decide +kernel)

/-- The stored values and the rows in the columns of the group 45. -/
theorem group45 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 45 = true := chosenInGroup_of_cut chosen shape (by decide +kernel)

/-- The stored values and the rows in the columns of the group 46. -/
theorem group46 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 46 = true := chosenInGroup_of_cut chosen shape (by decide +kernel)

/-- The stored values and the rows in the columns of the group 47. -/
theorem group47 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 47 = true := chosenInGroup_of_cut chosen shape (by decide +kernel)

/-- The stored values and the rows in the columns of the group 48. -/
theorem group48 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 48 = true := chosenInGroup_of_cut chosen shape (by decide +kernel)

/-- The stored values and the rows in the columns of the group 49. -/
theorem group49 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 49 = true := chosenInGroup_of_cut chosen shape (by decide +kernel)

/-- The stored values and the rows in the columns of the group 50. -/
theorem group50 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 50 = true := chosenInGroup_of_cut chosen shape (by decide +kernel)

/-- The stored values and the rows in the columns of the group 51. -/
theorem group51 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 51 = true := chosenInGroup_of_cut chosen shape (by decide +kernel)

/-- The stored values and the rows in the columns of the group 52. -/
theorem group52 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 52 = true := chosenInGroup_of_cut chosen shape (by decide +kernel)

/-- The stored values and the rows in the columns of the group 53. -/
theorem group53 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 53 = true := chosenInGroup_of_cut chosen shape (by decide +kernel)

/-- The stored values and the rows in the columns of the group 54. -/
theorem group54 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 54 = true := chosenInGroup_of_cut chosen shape (by decide +kernel)

/-- The stored values and the rows in the columns of the group 55. -/
theorem group55 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 55 = true := chosenInGroup_of_cut chosen shape (by decide +kernel)

/-- The stored values and the rows in the columns of the group 56. -/
theorem group56 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 56 = true := chosenInGroup_of_cut chosen shape (by decide +kernel)

/-- The stored values and the rows in the columns of the group 57. -/
theorem group57 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 57 = true := chosenInGroup_of_cut chosen shape (by decide +kernel)

/-- The stored values and the rows in the columns of the group 58. -/
theorem group58 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 58 = true := chosenInGroup_of_cut chosen shape (by decide +kernel)

/-- The stored values and the rows in the columns of the group 59. -/
theorem group59 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 59 = true := chosenInGroup_of_cut chosen shape (by decide +kernel)

/-- The stored values and the rows in the columns of the group 60. -/
theorem group60 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 60 = true := chosenInGroup_of_cut chosen shape (by decide +kernel)

/-- The stored values and the rows in the columns of the group 61. -/
theorem group61 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 61 = true := chosenInGroup_of_cut chosen shape (by decide +kernel)

/-- The stored values and the rows in the columns of the group 62. -/
theorem group62 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 62 = true := chosenInGroup_of_cut chosen shape (by decide +kernel)

/-- The stored values and the rows in the columns of the group 63. -/
theorem group63 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 63 = true := chosenInGroup_of_cut chosen shape (by decide +kernel)

/-- The stored values and the rows in the columns of the group 64. -/
theorem group64 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 64 = true := chosenInGroup_of_cut chosen shape (by decide +kernel)

/-- The stored values and the rows in the columns of the group 65. -/
theorem group65 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 65 = true := chosenInGroup_of_cut chosen shape (by decide +kernel)

/-- The stored values and the rows in the columns of the group 66. -/
theorem group66 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 66 = true := chosenInGroup_of_cut chosen shape (by decide +kernel)

/-- The stored values and the rows in the columns of the group 67. -/
theorem group67 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 67 = true := chosenInGroup_of_cut chosen shape (by decide +kernel)

/-- The stored values and the rows in the columns of the group 68. -/
theorem group68 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 68 = true := chosenInGroup_of_cut chosen shape (by decide +kernel)

/-- The stored values and the rows in the columns of the group 69. -/
theorem group69 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 69 = true := chosenInGroup_of_cut chosen shape (by decide +kernel)

/-- The stored values and the rows in the columns of the group 70. -/
theorem group70 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 70 = true := chosenInGroup_of_cut chosen shape (by decide +kernel)

/-- The stored values and the rows in the columns of the group 71. -/
theorem group71 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 71 = true := chosenInGroup_of_cut chosen shape (by decide +kernel)

/-- The stored values and the rows in the columns of the group 72. -/
theorem group72 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 72 = true := chosenInGroup_of_cut chosen shape (by decide +kernel)

/-- The stored values and the rows in the columns of the group 73. -/
theorem group73 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 73 = true := chosenInGroup_of_cut chosen shape (by decide +kernel)

/-- The stored values and the rows in the columns of the group 74. -/
theorem group74 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 74 = true := chosenInGroup_of_cut chosen shape (by decide +kernel)

/-- The stored values and the rows in the columns of the group 75. -/
theorem group75 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 75 = true := chosenInGroup_of_cut chosen shape (by decide +kernel)

/-- The stored values and the rows in the columns of the group 76. -/
theorem group76 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 76 = true := chosenInGroup_of_cut chosen shape (by decide +kernel)

/-- The stored values and the rows in the columns of the group 77. -/
theorem group77 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 77 = true := chosenInGroup_of_cut chosen shape (by decide +kernel)

/-- The stored values and the rows in the columns of the group 78. -/
theorem group78 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 78 = true := chosenInGroup_of_cut chosen shape (by decide +kernel)

/-- The stored values and the rows in the columns of the group 79. -/
theorem group79 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 79 = true := chosenInGroup_of_cut chosen shape (by decide +kernel)

/-- The stored values and the rows in the columns of the group 80. -/
theorem group80 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 80 = true := chosenInGroup_of_cut chosen shape (by decide +kernel)

/-- The stored values and the rows in the columns of the group 81. -/
theorem group81 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 81 = true := chosenInGroup_of_cut chosen shape (by decide +kernel)

/-- The stored values and the rows in the columns of the group 82. -/
theorem group82 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 82 = true := chosenInGroup_of_cut chosen shape (by decide +kernel)

/-- The stored values and the rows in the columns of the group 83. -/
theorem group83 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 83 = true := chosenInGroup_of_cut chosen shape (by decide +kernel)

/-- The stored values and the rows in the columns of the group 84. -/
theorem group84 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 84 = true := chosenInGroup_of_cut chosen shape (by decide +kernel)

/-- The stored values and the rows in the columns of the group 85. -/
theorem group85 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 85 = true := chosenInGroup_of_cut chosen shape (by decide +kernel)

/-- The stored values and the rows in the columns of the group 86. -/
theorem group86 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 86 = true := chosenInGroup_of_cut chosen shape (by decide +kernel)

/-- The stored values and the rows in the columns of the group 87. -/
theorem group87 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 87 = true := chosenInGroup_of_cut chosen shape (by decide +kernel)

/-- The stored values and the rows in the columns of the group 88. -/
theorem group88 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 88 = true := chosenInGroup_of_cut chosen shape (by decide +kernel)

/-- The stored values and the rows in the columns of the group 89. -/
theorem group89 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 89 = true := chosenInGroup_of_cut chosen shape (by decide +kernel)

/-- The stored values and the rows in the columns of the group 90. -/
theorem group90 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 90 = true := chosenInGroup_of_cut chosen shape (by decide +kernel)

/-- The stored values and the rows in the columns of the group 91. -/
theorem group91 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 91 = true := chosenInGroup_of_cut chosen shape (by decide +kernel)

end QED.FourLoop.GroupV.SetThree.Path.Rows07

end
