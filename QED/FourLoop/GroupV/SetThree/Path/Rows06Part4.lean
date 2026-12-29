/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SetThree.Path.Rows06Part0
public import QED.FourLoop.GroupV.Path.CutGroupsSound

/-!
# Inserted values in rows of the path of set 3: the tests

The tests for 12 rows, from 55 to 496 in the groups 91 to 99: in each group of columns the sum of
the coefficients times the values of the labels is a multiple of the stored row. The names of the
tests are explained in `InsertedRows.lean`.
-/

@[expose] public section

open QED.Algebra.RatCert.Replay QED.FourLoop.GroupV.Path

namespace QED.FourLoop.GroupV.SetThree.Path.Rows06

-- one theorem after the other: each gives its memory back before the next one starts
set_option Elab.async false

/-- The stored values and the rows in the columns of the group 91. -/
theorem group91 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 91 = true := chosenInGroup_of_cut chosen shape (by decide +kernel)

/-- The stored values and the rows in the columns of the group 92. -/
theorem group92 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 92 = true := chosenInGroup_of_cut chosen shape (by decide +kernel)

/-- The stored values and the rows in the columns of the group 93. -/
theorem group93 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 93 = true := chosenInGroup_of_cut chosen shape (by decide +kernel)

/-- The stored values and the rows in the columns of the group 94. -/
theorem group94 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 94 = true := chosenInGroup_of_cut chosen shape (by decide +kernel)

/-- The stored values and the rows in the columns of the group 95. -/
theorem group95 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 95 = true := chosenInGroup_of_cut chosen shape (by decide +kernel)

/-- The stored values and the rows in the columns of the group 96. -/
theorem group96 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 96 = true := chosenInGroup_of_cut chosen shape (by decide +kernel)

/-- The stored values and the rows in the columns of the group 97. -/
theorem group97 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 97 = true := chosenInGroup_of_cut chosen shape (by decide +kernel)

/-- The stored values and the rows in the columns of the group 98. -/
theorem group98 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 98 = true := chosenInGroup_of_cut chosen shape (by decide +kernel)

/-- The stored values and the rows in the columns of the group 99. -/
theorem group99 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 99 = true := chosenInGroup_of_cut chosen shape (by decide +kernel)

end QED.FourLoop.GroupV.SetThree.Path.Rows06

end
