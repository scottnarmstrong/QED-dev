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

The tests for the rows 2, 3, 439, 440, 441 and 442 in the groups 132 to 132: in each group of
columns the sum of the coefficients times the values of the labels is a multiple of the stored row.
The names of the tests are explained in `InsertedRows.lean`.
-/

@[expose] public section

open QED.Algebra.RatCert.Replay QED.FourLoop.GroupV.Path

namespace QED.FourLoop.GroupV.SetThree.Path.Rows07

-- one theorem after the other: each gives its memory back before the next one starts
set_option Elab.async false

/-- The stored values and the rows in the columns of the group 132. -/
theorem group132 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 132 = true := chosenInGroup_of_cut chosen shape (by decide +kernel)

end QED.FourLoop.GroupV.SetThree.Path.Rows07

end
