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

The tests for 12 rows, from 55 to 496 in the groups 29 to 51: in each group of columns the sum of
the coefficients times the values of the labels is a multiple of the stored row. The names of the
tests are explained in `InsertedRows.lean`.
-/

@[expose] public section

open QED.Algebra.RatCert.Replay QED.FourLoop.GroupV.Path

namespace QED.FourLoop.GroupV.SetThree.Path.Rows06

-- one theorem after the other: each gives its memory back before the next one starts
set_option Elab.async false

/-- The stored values and the rows in the columns of the group 29. -/
theorem group29 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 29 = true := chosenInGroup_of_cut chosen shape (by decide +kernel)

/-- The stored values and the rows in the columns of the group 30. -/
theorem group30 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 30 = true := chosenInGroup_of_cut chosen shape (by decide +kernel)

/-- The stored values and the rows in the columns of the group 31. -/
theorem group31 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 31 = true := chosenInGroup_of_cut chosen shape (by decide +kernel)

/-- The stored values and the rows in the columns of the group 32. -/
theorem group32 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 32 = true := chosenInGroup_of_cut chosen shape (by decide +kernel)

/-- The stored values and the rows in the columns of the group 33. -/
theorem group33 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 33 = true := chosenInGroup_of_cut chosen shape (by decide +kernel)

/-- The stored values and the rows in the columns of the group 34. -/
theorem group34 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 34 = true := chosenInGroup_of_cut chosen shape (by decide +kernel)

/-- The stored values and the rows in the columns of the group 35. -/
theorem group35 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 35 = true := chosenInGroup_of_cut chosen shape (by decide +kernel)

/-- The stored values and the rows in the columns of the group 36. -/
theorem group36 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 36 = true := chosenInGroup_of_cut chosen shape (by decide +kernel)

/-- The stored values and the rows in the columns of the group 37. -/
theorem group37 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 37 = true := chosenInGroup_of_cut chosen shape (by decide +kernel)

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

end QED.FourLoop.GroupV.SetThree.Path.Rows06

end
