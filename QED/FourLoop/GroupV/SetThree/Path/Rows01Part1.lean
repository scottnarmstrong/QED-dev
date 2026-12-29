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

The tests for 116 rows, from 6 to 685 in the groups 0 to 28: in each group of columns the sum of the
coefficients times the values of the labels is a multiple of the stored row. The names of the tests
are explained in `InsertedRows.lean`.
-/

@[expose] public section

open QED.Algebra.RatCert.Replay QED.FourLoop.GroupV.Path

namespace QED.FourLoop.GroupV.SetThree.Path.Rows01

-- one theorem after the other: each gives its memory back before the next one starts
set_option Elab.async false

/-- The stored values and the rows in the columns of the group 0. -/
theorem group00 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 0 = true := by decide +kernel

/-- The stored values and the rows in the columns of the group 1. -/
theorem group01 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 1 = true := by decide +kernel

/-- The stored values and the rows in the columns of the group 2. -/
theorem group02 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 2 = true := by decide +kernel

/-- The stored values and the rows in the columns of the group 3. -/
theorem group03 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 3 = true := by decide +kernel

/-- The stored values and the rows in the columns of the group 4. -/
theorem group04 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 4 = true := by decide +kernel

/-- The stored values and the rows in the columns of the group 5. -/
theorem group05 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 5 = true := by decide +kernel

/-- The stored values and the rows in the columns of the group 6. -/
theorem group06 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 6 = true := by decide +kernel

/-- The stored values and the rows in the columns of the group 7. -/
theorem group07 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 7 = true := by decide +kernel

/-- The stored values and the rows in the columns of the group 8. -/
theorem group08 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 8 = true := by decide +kernel

/-- The stored values and the rows in the columns of the group 9. -/
theorem group09 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 9 = true := by decide +kernel

/-- The stored values and the rows in the columns of the group 10. -/
theorem group10 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 10 = true := by decide +kernel

/-- The stored values and the rows in the columns of the group 11. -/
theorem group11 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 11 = true := by decide +kernel

/-- The stored values and the rows in the columns of the group 12. -/
theorem group12 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 12 = true := by decide +kernel

/-- The stored values and the rows in the columns of the group 13. -/
theorem group13 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 13 = true := by decide +kernel

/-- The stored values in the columns of the group 14. -/
theorem labels14 : countIn Common.factors params 14 labelTree (labelChoice 14) 2398 = true := by
    decide +kernel

/-- The rows 0 to 115 of the list in the columns of the group 14. -/
theorem rows14_0 : rowsIn Common.factors RowFactors.factors params 14 chosenRows 8888 = true := by
    decide +kernel

/-- The stored values and the rows in the columns of the group 14. -/
theorem group14 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 14 = true := chosenInGroup_of_parts labels14 rows14_0 (by decide +kernel)

/-- The stored values and the rows in the columns of the group 15. -/
theorem group15 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 15 = true := by decide +kernel

/-- The stored values and the rows in the columns of the group 16. -/
theorem group16 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 16 = true := by decide +kernel

/-- The stored values and the rows in the columns of the group 17. -/
theorem group17 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 17 = true := by decide +kernel

/-- The stored values in the columns of the group 18. -/
theorem labels18 : countIn Common.factors params 18 labelTree (labelChoice 18) 2223 = true := by
    decide +kernel

/-- The rows 0 to 115 of the list in the columns of the group 18. -/
theorem rows18_0 : rowsIn Common.factors RowFactors.factors params 18 chosenRows 8066 = true := by
    decide +kernel

/-- The stored values and the rows in the columns of the group 18. -/
theorem group18 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 18 = true := chosenInGroup_of_parts labels18 rows18_0 (by decide +kernel)

/-- The stored values and the rows in the columns of the group 19. -/
theorem group19 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 19 = true := by decide +kernel

/-- The stored values and the rows in the columns of the group 20. -/
theorem group20 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 20 = true := by decide +kernel

/-- The stored values and the rows in the columns of the group 21. -/
theorem group21 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 21 = true := by decide +kernel

/-- The stored values in the columns of the group 22. -/
theorem labels22 : countIn Common.factors params 22 labelTree (labelChoice 22) 2401 = true := by
    decide +kernel

/-- The rows 0 to 115 of the list in the columns of the group 22. -/
theorem rows22_0 : rowsIn Common.factors RowFactors.factors params 22 chosenRows 8914 = true := by
    decide +kernel

/-- The stored values and the rows in the columns of the group 22. -/
theorem group22 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 22 = true := chosenInGroup_of_parts labels22 rows22_0 (by decide +kernel)

/-- The stored values and the rows in the columns of the group 23. -/
theorem group23 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 23 = true := by decide +kernel

/-- The stored values and the rows in the columns of the group 24. -/
theorem group24 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 24 = true := by decide +kernel

/-- The stored values and the rows in the columns of the group 25. -/
theorem group25 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 25 = true := by decide +kernel

/-- The stored values and the rows in the columns of the group 26. -/
theorem group26 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 26 = true := by decide +kernel

/-- The stored values in the columns of the group 27. -/
theorem labels27 : countIn Common.factors params 27 labelTree (labelChoice 27) 2404 = true := by
    decide +kernel

/-- The rows 0 to 115 of the list in the columns of the group 27. -/
theorem rows27_0 : rowsIn Common.factors RowFactors.factors params 27 chosenRows 8918 = true := by
    decide +kernel

/-- The stored values and the rows in the columns of the group 27. -/
theorem group27 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 27 = true := chosenInGroup_of_parts labels27 rows27_0 (by decide +kernel)

/-- The stored values and the rows in the columns of the group 28. -/
theorem group28 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 28 = true := by decide +kernel

end QED.FourLoop.GroupV.SetThree.Path.Rows01

end
