/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SetThree.Path.Rows04Part0

/-!
# Inserted values in rows of the path of set 3: the tests

The tests for the rows 63, 501, 502, 503, 504 and 505 in the groups 0 to 55: in each group of
columns the sum of the coefficients times the values of the labels is a multiple of the stored row.
The names of the tests are explained in `InsertedRows.lean`.
-/

@[expose] public section

open QED.Algebra.RatCert.Replay QED.FourLoop.GroupV.Path

namespace QED.FourLoop.GroupV.SetThree.Path.Rows04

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

/-- The stored values and the rows in the columns of the group 14. -/
theorem group14 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 14 = true := by decide +kernel

/-- The stored values and the rows in the columns of the group 15. -/
theorem group15 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 15 = true := by decide +kernel

/-- The stored values and the rows in the columns of the group 16. -/
theorem group16 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 16 = true := by decide +kernel

/-- The stored values and the rows in the columns of the group 17. -/
theorem group17 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 17 = true := by decide +kernel

/-- The stored values and the rows in the columns of the group 18. -/
theorem group18 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 18 = true := by decide +kernel

/-- The stored values and the rows in the columns of the group 19. -/
theorem group19 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 19 = true := by decide +kernel

/-- The stored values and the rows in the columns of the group 20. -/
theorem group20 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 20 = true := by decide +kernel

/-- The stored values and the rows in the columns of the group 21. -/
theorem group21 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 21 = true := by decide +kernel

/-- The stored values and the rows in the columns of the group 22. -/
theorem group22 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 22 = true := by decide +kernel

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

/-- The stored values and the rows in the columns of the group 27. -/
theorem group27 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 27 = true := by decide +kernel

/-- The stored values and the rows in the columns of the group 28. -/
theorem group28 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 28 = true := by decide +kernel

/-- The stored values and the rows in the columns of the group 29. -/
theorem group29 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 29 = true := by decide +kernel

/-- The stored values and the rows in the columns of the group 30. -/
theorem group30 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 30 = true := by decide +kernel

/-- The stored values and the rows in the columns of the group 31. -/
theorem group31 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 31 = true := by decide +kernel

/-- The stored values and the rows in the columns of the group 32. -/
theorem group32 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 32 = true := by decide +kernel

/-- The stored values and the rows in the columns of the group 33. -/
theorem group33 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 33 = true := by decide +kernel

/-- The stored values and the rows in the columns of the group 34. -/
theorem group34 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 34 = true := by decide +kernel

/-- The stored values and the rows in the columns of the group 35. -/
theorem group35 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 35 = true := by decide +kernel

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

end QED.FourLoop.GroupV.SetThree.Path.Rows04

end
