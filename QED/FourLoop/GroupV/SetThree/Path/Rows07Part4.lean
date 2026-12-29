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

The tests for the rows 2, 3, 439, 440, 441 and 442 in the groups 126 to 131: in each group of
columns the sum of the coefficients times the values of the labels is a multiple of the stored row.
The names of the tests are explained in `InsertedRows.lean`.
-/

@[expose] public section

open QED.Algebra.RatCert.Replay QED.FourLoop.GroupV.Path

namespace QED.FourLoop.GroupV.SetThree.Path.Rows07

-- one theorem after the other: each gives its memory back before the next one starts
set_option Elab.async false

/-- The stored values and the rows in the columns of the group 126. -/
theorem group126 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 126 = true := chosenInGroup_of_cut chosen shape (by decide +kernel)

/-- The stored values and the rows in the columns of the group 127. -/
theorem group127 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 127 = true := chosenInGroup_of_cut chosen shape (by decide +kernel)

/-- The stored values and the rows in the columns of the group 128. -/
theorem group128 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 128 = true := chosenInGroup_of_cut chosen shape (by decide +kernel)

/-- The stored values and the rows in the columns of the group 129. -/
theorem group129 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 129 = true := chosenInGroup_of_cut chosen shape (by decide +kernel)

/-- The stored values and the rows in the columns of the group 130. -/
theorem group130 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 130 = true := chosenInGroup_of_cut chosen shape (by decide +kernel)

/-- The stored values and the rows in the columns of the group 131. -/
theorem group131 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 131 = true := chosenInGroup_of_cut chosen shape (by decide +kernel)

end QED.FourLoop.GroupV.SetThree.Path.Rows07

end
