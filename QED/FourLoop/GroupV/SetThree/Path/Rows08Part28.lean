/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SetThree.Path.Rows08Part0
public import QED.FourLoop.GroupV.SetThree.Path.Rows08Part9
public import QED.FourLoop.GroupV.SetThree.Path.Rows08Part10
public import QED.FourLoop.GroupV.SetThree.Path.Rows08Part11
public import QED.FourLoop.GroupV.SetThree.Path.Rows08Part12
public import QED.FourLoop.GroupV.SetThree.Path.Rows08Part15
public import QED.FourLoop.GroupV.SetThree.Path.Rows08Part16
public import QED.FourLoop.GroupV.SetThree.Path.Rows08Part17
public import QED.FourLoop.GroupV.SetThree.Path.Rows08Part18
public import QED.FourLoop.GroupV.SetThree.Path.Rows08Part19
public import QED.FourLoop.GroupV.SetThree.Path.Rows08Part20
public import QED.FourLoop.GroupV.SetThree.Path.Rows08Part21
public import QED.FourLoop.GroupV.SetThree.Path.Rows08Part22
public import QED.FourLoop.GroupV.SetThree.Path.Rows08Part23
public import QED.FourLoop.GroupV.SetThree.Path.Rows08Part24
public import QED.FourLoop.GroupV.SetThree.Path.Rows08Part25
public import QED.FourLoop.GroupV.SetThree.Path.Rows08Part26
public import QED.FourLoop.GroupV.SetThree.Path.Rows08Part27
public import QED.FourLoop.GroupV.Path.PartialSums
public import QED.FourLoop.GroupV.Path.LargeBlocks

/-!
# Inserted values in rows of the path of set 3: the divided groups

The parts of these groups of columns lie in several files. Here the stored sums of the parts are
added: in each group the sum of the coefficients times the values of the labels is a multiple of
the stored row, for the rows 0, 375, 376, 379 and 438. The names of the tests are explained in
`InsertedRows.lean`.
-/

@[expose] public section

open QED.Algebra.RatCert.Replay QED.FourLoop.GroupV.Path

namespace QED.FourLoop.GroupV.SetThree.Path.Rows08

-- one theorem after the other: each gives its memory back before the next one starts
set_option Elab.async false

/-- The sum of the row 0 in the columns of the group 140 is a multiple of the stored row. -/
theorem rest140_0 : rowRest Common.factors RowFactors.factors params 140 chosenRows.row0 657
    (Nat.add X140_0_0 X140_0_1) (Nat.add Y140_0_0 Y140_0_1) = true := by decide +kernel

/-- The row 0 in the columns of the group 140. -/
theorem row140_0 : rowsInCut Common.factors RowFactors.factors params 140 [chosenRows.row0] 657 =
    true := rowsInCut_of_partialSum (partialSum_node rfl part140_0.2.1 part140_1.2.1) rest140_0

/-- The row 0 as a part of the list of the rows. -/
theorem rows140_0 : rowsIn Common.factors RowFactors.factors params 140 (chosenRows.take 1) 657 =
    true := rowsIn_of_cut chosen shape (List.take_subset _ _) row140_0

/-- The sum of the row 375 in the columns of the group 140 is a multiple of the stored row. -/
theorem rest140_375 : rowRest Common.factors RowFactors.factors params 140 chosenRows.row375 689
    (Nat.add X140_375_0 X140_375_1) (Nat.add Y140_375_0 Y140_375_1) = true := rowRest_of_large (by
    decide +kernel)

/-- The row 375 in the columns of the group 140. -/
theorem row140_375 : rowsInCut Common.factors RowFactors.factors params 140 [chosenRows.row375] 689
    = true := rowsInCut_of_partialSum (partialSum_node rfl part140_0.2.2.1 part140_1.2.2.1)
    rest140_375

/-- The row 375 as a part of the list of the rows. -/
theorem rows140_1 : rowsIn Common.factors RowFactors.factors params 140 ((chosenRows.drop 1).take 1)
    689 = true := rowsIn_of_cut chosen shape (List.Subset.trans (List.take_subset _ _)
    (List.drop_subset _ _)) row140_375

/-- The sum of the row 376 in the columns of the group 140 is a multiple of the stored row. -/
theorem rest140_376 : rowRest Common.factors RowFactors.factors params 140 chosenRows.row376 688
    (Nat.add X140_376_0 X140_376_1) (Nat.add Y140_376_0 Y140_376_1) = true := by decide +kernel

/-- The row 376 in the columns of the group 140. -/
theorem row140_376 : rowsInCut Common.factors RowFactors.factors params 140 [chosenRows.row376] 688
    = true := rowsInCut_of_partialSum (partialSum_node rfl part140_0.2.2.2.1 part140_1.2.2.2.1)
    rest140_376

/-- The row 376 as a part of the list of the rows. -/
theorem rows140_2 : rowsIn Common.factors RowFactors.factors params 140 (((chosenRows.drop 1).drop
    1).take 1) 688 = true := rowsIn_of_cut chosen shape (List.Subset.trans (List.take_subset _ _)
    (List.Subset.trans (List.drop_subset _ _) (List.drop_subset _ _))) row140_376

/-- The sum of the row 379 in the columns of the group 140 is a multiple of the stored row. -/
theorem rest140_379 : rowRest Common.factors RowFactors.factors params 140 chosenRows.row379 634
    (Nat.add X140_379_0 X140_379_1) (Nat.add Y140_379_0 Y140_379_1) = true := by decide +kernel

/-- The row 379 in the columns of the group 140. -/
theorem row140_379 : rowsInCut Common.factors RowFactors.factors params 140 [chosenRows.row379] 634
    = true := rowsInCut_of_partialSum (partialSum_node rfl part140_0.2.2.2.2.1 part140_1.2.2.2.2.1)
    rest140_379

/-- The row 379 as a part of the list of the rows. -/
theorem rows140_3 : rowsIn Common.factors RowFactors.factors params 140 ((((chosenRows.drop 1).drop
    1).drop 1).take 1) 634 = true := rowsIn_of_cut chosen shape (List.Subset.trans (List.take_subset
    _ _) (List.Subset.trans (List.drop_subset _ _) (List.Subset.trans (List.drop_subset _ _)
    (List.drop_subset _ _)))) row140_379

/-- The sum of the row 438 in the columns of the group 140 is a multiple of the stored row. -/
theorem rest140_438 : rowRest Common.factors RowFactors.factors params 140 chosenRows.row438 657
    (Nat.add X140_438_0 X140_438_1) (Nat.add Y140_438_0 Y140_438_1) = true := by decide +kernel

/-- The row 438 in the columns of the group 140. -/
theorem row140_438 : rowsInCut Common.factors RowFactors.factors params 140 [chosenRows.row438] 657
    = true := rowsInCut_of_partialSum (partialSum_node rfl part140_0.2.2.2.2.2 part140_1.2.2.2.2.2)
    rest140_438

/-- The row 438 as a part of the list of the rows. -/
theorem rows140_4 : rowsIn Common.factors RowFactors.factors params 140 ((((chosenRows.drop 1).drop
    1).drop 1).drop 1) 657 = true := rowsIn_of_cut chosen shape (List.Subset.trans (List.drop_subset
    _ _) (List.Subset.trans (List.drop_subset _ _) (List.Subset.trans (List.drop_subset _ _)
    (List.drop_subset _ _)))) row140_438

/-- The stored values and the rows in the columns of the group 140. -/
theorem group140 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 140 = true := chosenInGroup_of_parts (countIn_node rfl (countIn_of_cut
    part140_0.1) (countIn_of_cut part140_1.1)) (rowsIn_append 1 rows140_0 (rowsIn_append 1 rows140_1
    (rowsIn_append 1 rows140_2 (rowsIn_append 1 rows140_3 rows140_4)))) (by decide +kernel)

/-- The sum of the row 0 in the columns of the group 154 is a multiple of the stored row. -/
theorem rest154_0 : rowRest Common.factors RowFactors.factors params 154 chosenRows.row0 610
    (Nat.add X154_0_0 X154_0_1) (Nat.add Y154_0_0 Y154_0_1) = true := by decide +kernel

/-- The row 0 in the columns of the group 154. -/
theorem row154_0 : rowsInCut Common.factors RowFactors.factors params 154 [chosenRows.row0] 610 =
    true := rowsInCut_of_partialSum (partialSum_node rfl part154_0.2.1 part154_1.2.1) rest154_0

/-- The row 0 as a part of the list of the rows. -/
theorem rows154_0 : rowsIn Common.factors RowFactors.factors params 154 (chosenRows.take 1) 610 =
    true := rowsIn_of_cut chosen shape (List.take_subset _ _) row154_0

/-- The sum of the row 375 in the columns of the group 154 is a multiple of the stored row. -/
theorem rest154_375 : rowRest Common.factors RowFactors.factors params 154 chosenRows.row375 728
    (Nat.add X154_375_0 X154_375_1) (Nat.add Y154_375_0 Y154_375_1) = true := rowRest_of_large (by
    decide +kernel)

/-- The row 375 in the columns of the group 154. -/
theorem row154_375 : rowsInCut Common.factors RowFactors.factors params 154 [chosenRows.row375] 728
    = true := rowsInCut_of_partialSum (partialSum_node rfl part154_0.2.2.1 part154_1.2.2.1)
    rest154_375

/-- The row 375 as a part of the list of the rows. -/
theorem rows154_1 : rowsIn Common.factors RowFactors.factors params 154 ((chosenRows.drop 1).take 1)
    728 = true := rowsIn_of_cut chosen shape (List.Subset.trans (List.take_subset _ _)
    (List.drop_subset _ _)) row154_375

/-- The sum of the row 376 in the columns of the group 154 is a multiple of the stored row. -/
theorem rest154_376 : rowRest Common.factors RowFactors.factors params 154 chosenRows.row376 669
    (Nat.add X154_376_0 X154_376_1) (Nat.add Y154_376_0 Y154_376_1) = true := by decide +kernel

/-- The row 376 in the columns of the group 154. -/
theorem row154_376 : rowsInCut Common.factors RowFactors.factors params 154 [chosenRows.row376] 669
    = true := rowsInCut_of_partialSum (partialSum_node rfl part154_0.2.2.2.1 part154_1.2.2.2.1)
    rest154_376

/-- The row 376 as a part of the list of the rows. -/
theorem rows154_2 : rowsIn Common.factors RowFactors.factors params 154 (((chosenRows.drop 1).drop
    1).take 1) 669 = true := rowsIn_of_cut chosen shape (List.Subset.trans (List.take_subset _ _)
    (List.Subset.trans (List.drop_subset _ _) (List.drop_subset _ _))) row154_376

/-- The sum of the row 379 in the columns of the group 154 is a multiple of the stored row. -/
theorem rest154_379 : rowRest Common.factors RowFactors.factors params 154 chosenRows.row379 587
    (Nat.add X154_379_0 X154_379_1) (Nat.add Y154_379_0 Y154_379_1) = true := by decide +kernel

/-- The row 379 in the columns of the group 154. -/
theorem row154_379 : rowsInCut Common.factors RowFactors.factors params 154 [chosenRows.row379] 587
    = true := rowsInCut_of_partialSum (partialSum_node rfl part154_0.2.2.2.2.1 part154_1.2.2.2.2.1)
    rest154_379

/-- The row 379 as a part of the list of the rows. -/
theorem rows154_3 : rowsIn Common.factors RowFactors.factors params 154 ((((chosenRows.drop 1).drop
    1).drop 1).take 1) 587 = true := rowsIn_of_cut chosen shape (List.Subset.trans (List.take_subset
    _ _) (List.Subset.trans (List.drop_subset _ _) (List.Subset.trans (List.drop_subset _ _)
    (List.drop_subset _ _)))) row154_379

/-- The sum of the row 438 in the columns of the group 154 is a multiple of the stored row. -/
theorem rest154_438 : rowRest Common.factors RowFactors.factors params 154 chosenRows.row438 610
    (Nat.add X154_438_0 X154_438_1) (Nat.add Y154_438_0 Y154_438_1) = true := by decide +kernel

/-- The row 438 in the columns of the group 154. -/
theorem row154_438 : rowsInCut Common.factors RowFactors.factors params 154 [chosenRows.row438] 610
    = true := rowsInCut_of_partialSum (partialSum_node rfl part154_0.2.2.2.2.2 part154_1.2.2.2.2.2)
    rest154_438

/-- The row 438 as a part of the list of the rows. -/
theorem rows154_4 : rowsIn Common.factors RowFactors.factors params 154 ((((chosenRows.drop 1).drop
    1).drop 1).drop 1) 610 = true := rowsIn_of_cut chosen shape (List.Subset.trans (List.drop_subset
    _ _) (List.Subset.trans (List.drop_subset _ _) (List.Subset.trans (List.drop_subset _ _)
    (List.drop_subset _ _)))) row154_438

/-- The stored values and the rows in the columns of the group 154. -/
theorem group154 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 154 = true := chosenInGroup_of_parts (countIn_node rfl (countIn_of_cut
    part154_0.1) (countIn_of_cut part154_1.1)) (rowsIn_append 1 rows154_0 (rowsIn_append 1 rows154_1
    (rowsIn_append 1 rows154_2 (rowsIn_append 1 rows154_3 rows154_4)))) (by decide +kernel)

/-- The sum of the row 0 in the columns of the group 159 is a multiple of the stored row. -/
theorem rest159_0 : rowRest Common.factors RowFactors.factors params 159 chosenRows.row0 1129
    (Nat.add X159_0_0 (Nat.add X159_0_1 X159_0_2)) (Nat.add Y159_0_0 (Nat.add Y159_0_1 Y159_0_2)) =
    true := by decide +kernel

/-- The row 0 in the columns of the group 159. -/
theorem row159_0 : rowsInCut Common.factors RowFactors.factors params 159 [chosenRows.row0] 1129 =
    true := rowsInCut_of_partialSum (partialSum_node rfl part159_0.2.1 (partialSum_node rfl
    part159_1.2.2.2.2.1 part159_2.2.2.2.2.1)) rest159_0

/-- The row 0 as a part of the list of the rows. -/
theorem rows159_0 : rowsIn Common.factors RowFactors.factors params 159 (chosenRows.take 1) 1129 =
    true := rowsIn_of_cut chosen shape (List.take_subset _ _) row159_0

/-- The sum of the row 375 in the columns of the group 159 is a multiple of the stored row. -/
theorem rest159_375 : rowRest Common.factors RowFactors.factors params 159 chosenRows.row375 1489
    (Nat.add X159_375_0 (Nat.add X159_375_1 X159_375_2)) (Nat.add Y159_375_0 (Nat.add Y159_375_1
    Y159_375_2)) = true := rowRest_of_large (by decide +kernel)

/-- The row 375 in the columns of the group 159. -/
theorem row159_375 : rowsInCut Common.factors RowFactors.factors params 159 [chosenRows.row375] 1489
    = true := rowsInCut_of_partialSum (partialSum_node rfl part159_0.2.2.1 (partialSum_node rfl
    part159_1.2.2.2.2.2.1 part159_2.2.2.2.2.2.1)) rest159_375

/-- The row 375 as a part of the list of the rows. -/
theorem rows159_1 : rowsIn Common.factors RowFactors.factors params 159 ((chosenRows.drop 1).take 1)
    1489 = true := rowsIn_of_cut chosen shape (List.Subset.trans (List.take_subset _ _)
    (List.drop_subset _ _)) row159_375

/-- The sum of the row 376 in the columns of the group 159 is a multiple of the stored row. -/
theorem rest159_376 : rowRest Common.factors RowFactors.factors params 159 chosenRows.row376 1234
    (Nat.add X159_376_0 (Nat.add X159_376_1 X159_376_2)) (Nat.add Y159_376_0 (Nat.add Y159_376_1
    Y159_376_2)) = true := by decide +kernel

/-- The row 376 in the columns of the group 159. -/
theorem row159_376 : rowsInCut Common.factors RowFactors.factors params 159 [chosenRows.row376] 1234
    = true := rowsInCut_of_partialSum (partialSum_node rfl part159_0.2.2.2.1 (partialSum_node rfl
    part159_1.2.2.2.2.2.2.1 part159_2.2.2.2.2.2.2.1)) rest159_376

/-- The row 376 as a part of the list of the rows. -/
theorem rows159_2 : rowsIn Common.factors RowFactors.factors params 159 (((chosenRows.drop 1).drop
    1).take 1) 1234 = true := rowsIn_of_cut chosen shape (List.Subset.trans (List.take_subset _ _)
    (List.Subset.trans (List.drop_subset _ _) (List.drop_subset _ _))) row159_376

/-- The sum of the row 379 in the columns of the group 159 is a multiple of the stored row. -/
theorem rest159_379 : rowRest Common.factors RowFactors.factors params 159 chosenRows.row379 1031
    (Nat.add X159_379_0 (Nat.add X159_379_1 X159_379_2)) (Nat.add Y159_379_0 (Nat.add Y159_379_1
    Y159_379_2)) = true := by decide +kernel

/-- The row 379 in the columns of the group 159. -/
theorem row159_379 : rowsInCut Common.factors RowFactors.factors params 159 [chosenRows.row379] 1031
    = true := rowsInCut_of_partialSum (partialSum_node rfl part159_0.2.2.2.2.1 (partialSum_node rfl
    part159_1.2.2.2.2.2.2.2.1 part159_2.2.2.2.2.2.2.2.1)) rest159_379

/-- The row 379 as a part of the list of the rows. -/
theorem rows159_3 : rowsIn Common.factors RowFactors.factors params 159 ((((chosenRows.drop 1).drop
    1).drop 1).take 1) 1031 = true := rowsIn_of_cut chosen shape (List.Subset.trans
    (List.take_subset _ _) (List.Subset.trans (List.drop_subset _ _) (List.Subset.trans
    (List.drop_subset _ _) (List.drop_subset _ _)))) row159_379

/-- The sum of the row 438 in the columns of the group 159 is a multiple of the stored row. -/
theorem rest159_438 : rowRest Common.factors RowFactors.factors params 159 chosenRows.row438 1162
    (Nat.add X159_438_0 (Nat.add X159_438_1 X159_438_2)) (Nat.add Y159_438_0 (Nat.add Y159_438_1
    Y159_438_2)) = true := by decide +kernel

/-- The row 438 in the columns of the group 159. -/
theorem row159_438 : rowsInCut Common.factors RowFactors.factors params 159 [chosenRows.row438] 1162
    = true := rowsInCut_of_partialSum (partialSum_node rfl part159_0.2.2.2.2.2 (partialSum_node rfl
    part159_1.2.2.2.2.2.2.2.2 part159_2.2.2.2.2.2.2.2.2)) rest159_438

/-- The row 438 as a part of the list of the rows. -/
theorem rows159_4 : rowsIn Common.factors RowFactors.factors params 159 ((((chosenRows.drop 1).drop
    1).drop 1).drop 1) 1162 = true := rowsIn_of_cut chosen shape (List.Subset.trans
    (List.drop_subset _ _) (List.Subset.trans (List.drop_subset _ _) (List.Subset.trans
    (List.drop_subset _ _) (List.drop_subset _ _)))) row159_438

/-- The stored values and the rows in the columns of the group 159. -/
theorem group159 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 159 = true := chosenInGroup_of_parts (countIn_node rfl (countIn_of_cut
    part159_0.1) (countIn_node rfl (countIn_of_cut part159_1.1) (countIn_node rfl (countIn_node rfl
    (countIn_node rfl (countIn_of_cut part159_1.2.1) (countIn_node rfl (countIn_of_cut
    part159_1.2.2.1) (countIn_node rfl (countIn_node rfl (countIn_of_cut part159_1.2.2.2.1)
    (countIn_of_cut part159_2.1)) (countIn_of_cut part159_2.2.1)))) (countIn_of_cut
    part159_2.2.2.1)) (countIn_of_cut part159_2.2.2.2.1)))) (rowsIn_append 1 rows159_0
    (rowsIn_append 1 rows159_1 (rowsIn_append 1 rows159_2 (rowsIn_append 1 rows159_3 rows159_4))))
    (by decide +kernel)

/-- The sum of the row 0 in the columns of the group 182 is a multiple of the stored row. -/
theorem rest182_0 : rowRest Common.factors RowFactors.factors params 182 chosenRows.row0 774
    (Nat.add X182_0_0 X182_0_1) (Nat.add Y182_0_0 Y182_0_1) = true := by decide +kernel

/-- The row 0 in the columns of the group 182. -/
theorem row182_0 : rowsInCut Common.factors RowFactors.factors params 182 [chosenRows.row0] 774 =
    true := rowsInCut_of_partialSum (partialSum_node rfl part182_0.2.1 part182_1.2.1) rest182_0

/-- The row 0 as a part of the list of the rows. -/
theorem rows182_0 : rowsIn Common.factors RowFactors.factors params 182 (chosenRows.take 1) 774 =
    true := rowsIn_of_cut chosen shape (List.take_subset _ _) row182_0

/-- The sum of the row 375 in the columns of the group 182 is a multiple of the stored row. -/
theorem rest182_375 : rowRest Common.factors RowFactors.factors params 182 chosenRows.row375 960
    (Nat.add X182_375_0 X182_375_1) (Nat.add Y182_375_0 Y182_375_1) = true := rowRest_of_large (by
    decide +kernel)

/-- The row 375 in the columns of the group 182. -/
theorem row182_375 : rowsInCut Common.factors RowFactors.factors params 182 [chosenRows.row375] 960
    = true := rowsInCut_of_partialSum (partialSum_node rfl part182_0.2.2.1 part182_1.2.2.1)
    rest182_375

/-- The row 375 as a part of the list of the rows. -/
theorem rows182_1 : rowsIn Common.factors RowFactors.factors params 182 ((chosenRows.drop 1).take 1)
    960 = true := rowsIn_of_cut chosen shape (List.Subset.trans (List.take_subset _ _)
    (List.drop_subset _ _)) row182_375

/-- The sum of the row 376 in the columns of the group 182 is a multiple of the stored row. -/
theorem rest182_376 : rowRest Common.factors RowFactors.factors params 182 chosenRows.row376 832
    (Nat.add X182_376_0 X182_376_1) (Nat.add Y182_376_0 Y182_376_1) = true := by decide +kernel

/-- The row 376 in the columns of the group 182. -/
theorem row182_376 : rowsInCut Common.factors RowFactors.factors params 182 [chosenRows.row376] 832
    = true := rowsInCut_of_partialSum (partialSum_node rfl part182_0.2.2.2.1 part182_1.2.2.2.1)
    rest182_376

/-- The row 376 as a part of the list of the rows. -/
theorem rows182_2 : rowsIn Common.factors RowFactors.factors params 182 (((chosenRows.drop 1).drop
    1).take 1) 832 = true := rowsIn_of_cut chosen shape (List.Subset.trans (List.take_subset _ _)
    (List.Subset.trans (List.drop_subset _ _) (List.drop_subset _ _))) row182_376

/-- The sum of the row 379 in the columns of the group 182 is a multiple of the stored row. -/
theorem rest182_379 : rowRest Common.factors RowFactors.factors params 182 chosenRows.row379 774
    (Nat.add X182_379_0 X182_379_1) (Nat.add Y182_379_0 Y182_379_1) = true := by decide +kernel

/-- The row 379 in the columns of the group 182. -/
theorem row182_379 : rowsInCut Common.factors RowFactors.factors params 182 [chosenRows.row379] 774
    = true := rowsInCut_of_partialSum (partialSum_node rfl part182_0.2.2.2.2.1 part182_1.2.2.2.2.1)
    rest182_379

/-- The row 379 as a part of the list of the rows. -/
theorem rows182_3 : rowsIn Common.factors RowFactors.factors params 182 ((((chosenRows.drop 1).drop
    1).drop 1).take 1) 774 = true := rowsIn_of_cut chosen shape (List.Subset.trans (List.take_subset
    _ _) (List.Subset.trans (List.drop_subset _ _) (List.Subset.trans (List.drop_subset _ _)
    (List.drop_subset _ _)))) row182_379

/-- The sum of the row 438 in the columns of the group 182 is a multiple of the stored row. -/
theorem rest182_438 : rowRest Common.factors RowFactors.factors params 182 chosenRows.row438 774
    (Nat.add X182_438_0 X182_438_1) (Nat.add Y182_438_0 Y182_438_1) = true := by decide +kernel

/-- The row 438 in the columns of the group 182. -/
theorem row182_438 : rowsInCut Common.factors RowFactors.factors params 182 [chosenRows.row438] 774
    = true := rowsInCut_of_partialSum (partialSum_node rfl part182_0.2.2.2.2.2 part182_1.2.2.2.2.2)
    rest182_438

/-- The row 438 as a part of the list of the rows. -/
theorem rows182_4 : rowsIn Common.factors RowFactors.factors params 182 ((((chosenRows.drop 1).drop
    1).drop 1).drop 1) 774 = true := rowsIn_of_cut chosen shape (List.Subset.trans (List.drop_subset
    _ _) (List.Subset.trans (List.drop_subset _ _) (List.Subset.trans (List.drop_subset _ _)
    (List.drop_subset _ _)))) row182_438

/-- The stored values and the rows in the columns of the group 182. -/
theorem group182 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 182 = true := chosenInGroup_of_parts (countIn_node rfl (countIn_of_cut
    part182_0.1) (countIn_of_cut part182_1.1)) (rowsIn_append 1 rows182_0 (rowsIn_append 1 rows182_1
    (rowsIn_append 1 rows182_2 (rowsIn_append 1 rows182_3 rows182_4)))) (by decide +kernel)

/-- The sum of the row 0 in the columns of the group 252 is a multiple of the stored row. -/
theorem rest252_0 : rowRest Common.factors RowFactors.factors params 252 chosenRows.row0 715
    (Nat.add X252_0_0 (Nat.add X252_0_1 X252_0_2)) (Nat.add Y252_0_0 (Nat.add Y252_0_1 Y252_0_2)) =
    true := by decide +kernel

/-- The row 0 in the columns of the group 252. -/
theorem row252_0 : rowsInCut Common.factors RowFactors.factors params 252 [chosenRows.row0] 715 =
    true := rowsInCut_of_partialSum (partialSum_node rfl part252_0.2.1 (partialSum_node rfl
    part252_1.2.2.2.2.1 part252_2.2.2.2.2.1)) rest252_0

/-- The row 0 as a part of the list of the rows. -/
theorem rows252_0 : rowsIn Common.factors RowFactors.factors params 252 (chosenRows.take 1) 715 =
    true := rowsIn_of_cut chosen shape (List.take_subset _ _) row252_0

/-- The sum of the row 375 in the columns of the group 252 is a multiple of the stored row. -/
theorem rest252_375 : rowRest Common.factors RowFactors.factors params 252 chosenRows.row375 860
    (Nat.add X252_375_0 (Nat.add X252_375_1 X252_375_2)) (Nat.add Y252_375_0 (Nat.add Y252_375_1
    Y252_375_2)) = true := rowRest_of_large (by decide +kernel)

/-- The row 375 in the columns of the group 252. -/
theorem row252_375 : rowsInCut Common.factors RowFactors.factors params 252 [chosenRows.row375] 860
    = true := rowsInCut_of_partialSum (partialSum_node rfl part252_0.2.2.1 (partialSum_node rfl
    part252_1.2.2.2.2.2.1 part252_2.2.2.2.2.2.1)) rest252_375

/-- The row 375 as a part of the list of the rows. -/
theorem rows252_1 : rowsIn Common.factors RowFactors.factors params 252 ((chosenRows.drop 1).take 1)
    860 = true := rowsIn_of_cut chosen shape (List.Subset.trans (List.take_subset _ _)
    (List.drop_subset _ _)) row252_375

/-- The sum of the row 376 in the columns of the group 252 is a multiple of the stored row. -/
theorem rest252_376 : rowRest Common.factors RowFactors.factors params 252 chosenRows.row376 708
    (Nat.add X252_376_0 (Nat.add X252_376_1 X252_376_2)) (Nat.add Y252_376_0 (Nat.add Y252_376_1
    Y252_376_2)) = true := by decide +kernel

/-- The row 376 in the columns of the group 252. -/
theorem row252_376 : rowsInCut Common.factors RowFactors.factors params 252 [chosenRows.row376] 708
    = true := rowsInCut_of_partialSum (partialSum_node rfl part252_0.2.2.2.1 (partialSum_node rfl
    part252_1.2.2.2.2.2.2.1 part252_2.2.2.2.2.2.2.1)) rest252_376

/-- The row 376 as a part of the list of the rows. -/
theorem rows252_2 : rowsIn Common.factors RowFactors.factors params 252 (((chosenRows.drop 1).drop
    1).take 1) 708 = true := rowsIn_of_cut chosen shape (List.Subset.trans (List.take_subset _ _)
    (List.Subset.trans (List.drop_subset _ _) (List.drop_subset _ _))) row252_376

/-- The sum of the row 379 in the columns of the group 252 is a multiple of the stored row. -/
theorem rest252_379 : rowRest Common.factors RowFactors.factors params 252 chosenRows.row379 682
    (Nat.add X252_379_0 (Nat.add X252_379_1 X252_379_2)) (Nat.add Y252_379_0 (Nat.add Y252_379_1
    Y252_379_2)) = true := by decide +kernel

/-- The row 379 in the columns of the group 252. -/
theorem row252_379 : rowsInCut Common.factors RowFactors.factors params 252 [chosenRows.row379] 682
    = true := rowsInCut_of_partialSum (partialSum_node rfl part252_0.2.2.2.2.1 (partialSum_node rfl
    part252_1.2.2.2.2.2.2.2.1 part252_2.2.2.2.2.2.2.2.1)) rest252_379

/-- The row 379 as a part of the list of the rows. -/
theorem rows252_3 : rowsIn Common.factors RowFactors.factors params 252 ((((chosenRows.drop 1).drop
    1).drop 1).take 1) 682 = true := rowsIn_of_cut chosen shape (List.Subset.trans (List.take_subset
    _ _) (List.Subset.trans (List.drop_subset _ _) (List.Subset.trans (List.drop_subset _ _)
    (List.drop_subset _ _)))) row252_379

/-- The sum of the row 438 in the columns of the group 252 is a multiple of the stored row. -/
theorem rest252_438 : rowRest Common.factors RowFactors.factors params 252 chosenRows.row438 716
    (Nat.add X252_438_0 (Nat.add X252_438_1 X252_438_2)) (Nat.add Y252_438_0 (Nat.add Y252_438_1
    Y252_438_2)) = true := by decide +kernel

/-- The row 438 in the columns of the group 252. -/
theorem row252_438 : rowsInCut Common.factors RowFactors.factors params 252 [chosenRows.row438] 716
    = true := rowsInCut_of_partialSum (partialSum_node rfl part252_0.2.2.2.2.2 (partialSum_node rfl
    part252_1.2.2.2.2.2.2.2.2 part252_2.2.2.2.2.2.2.2.2)) rest252_438

/-- The row 438 as a part of the list of the rows. -/
theorem rows252_4 : rowsIn Common.factors RowFactors.factors params 252 ((((chosenRows.drop 1).drop
    1).drop 1).drop 1) 716 = true := rowsIn_of_cut chosen shape (List.Subset.trans (List.drop_subset
    _ _) (List.Subset.trans (List.drop_subset _ _) (List.Subset.trans (List.drop_subset _ _)
    (List.drop_subset _ _)))) row252_438

/-- The stored values and the rows in the columns of the group 252. -/
theorem group252 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 252 = true := chosenInGroup_of_parts (countIn_node rfl (countIn_of_cut
    part252_0.1) (countIn_node rfl (countIn_of_cut part252_1.1) (countIn_node rfl (countIn_node rfl
    (countIn_node rfl (countIn_of_cut part252_1.2.1) (countIn_node rfl (countIn_of_cut
    part252_1.2.2.1) (countIn_node rfl (countIn_node rfl (countIn_of_cut part252_1.2.2.2.1)
    (countIn_of_cut part252_2.1)) (countIn_of_cut part252_2.2.1)))) (countIn_of_cut
    part252_2.2.2.1)) (countIn_of_cut part252_2.2.2.2.1)))) (rowsIn_append 1 rows252_0
    (rowsIn_append 1 rows252_1 (rowsIn_append 1 rows252_2 (rowsIn_append 1 rows252_3 rows252_4))))
    (by decide +kernel)

/-- The sum of the row 0 in the columns of the group 254 is a multiple of the stored row. -/
theorem rest254_0 : rowRest Common.factors RowFactors.factors params 254 chosenRows.row0 1779
    (Nat.add (Nat.add (Nat.add X254_0_0 X254_0_1) X254_0_2) (Nat.add X254_0_3 X254_0_4)) (Nat.add
    (Nat.add (Nat.add Y254_0_0 Y254_0_1) Y254_0_2) (Nat.add Y254_0_3 Y254_0_4)) = true :=
    by decide +kernel

/-- The row 0 in the columns of the group 254. -/
theorem row254_0 : rowsInCut Common.factors RowFactors.factors params 254 [chosenRows.row0] 1779 =
    true := rowsInCut_of_partialSum (partialSum_node rfl (partialSum_node rfl (partialSum_node rfl
    part254_0.2.2.2.2.1 part254_1.2.2.2.2.2.2.1) part254_2.2.2.2.2.1) (partialSum_node rfl
    part254_3.2.2.2.2.1 part254_4.2.2.2.2.1)) rest254_0

/-- The row 0 as a part of the list of the rows. -/
theorem rows254_0 : rowsIn Common.factors RowFactors.factors params 254 (chosenRows.take 1) 1779 =
    true := rowsIn_of_cut chosen shape (List.take_subset _ _) row254_0

/-- The sum of the row 375 in the columns of the group 254 is a multiple of the stored row. -/
theorem rest254_375 : rowRest Common.factors RowFactors.factors params 254 chosenRows.row375 2283
    (Nat.add (Nat.add (Nat.add X254_375_0 X254_375_1) X254_375_2) (Nat.add X254_375_3 X254_375_4))
    (Nat.add (Nat.add (Nat.add Y254_375_0 Y254_375_1) Y254_375_2) (Nat.add Y254_375_3 Y254_375_4)) =
    true := rowRest_of_large (by decide +kernel)

/-- The row 375 in the columns of the group 254. -/
theorem row254_375 : rowsInCut Common.factors RowFactors.factors params 254 [chosenRows.row375] 2283
    = true := rowsInCut_of_partialSum (partialSum_node rfl (partialSum_node rfl (partialSum_node rfl
    part254_0.2.2.2.2.2.1 part254_1.2.2.2.2.2.2.2.1) part254_2.2.2.2.2.2.1) (partialSum_node rfl
    part254_3.2.2.2.2.2.1 part254_4.2.2.2.2.2.1)) rest254_375

/-- The row 375 as a part of the list of the rows. -/
theorem rows254_1 : rowsIn Common.factors RowFactors.factors params 254 ((chosenRows.drop 1).take 1)
    2283 = true := rowsIn_of_cut chosen shape (List.Subset.trans (List.take_subset _ _)
    (List.drop_subset _ _)) row254_375

/-- The sum of the row 376 in the columns of the group 254 is a multiple of the stored row. -/
theorem rest254_376 : rowRest Common.factors RowFactors.factors params 254 chosenRows.row376 1952
    (Nat.add (Nat.add (Nat.add X254_376_0 X254_376_1) X254_376_2) (Nat.add X254_376_3 X254_376_4))
    (Nat.add (Nat.add (Nat.add Y254_376_0 Y254_376_1) Y254_376_2) (Nat.add Y254_376_3 Y254_376_4)) =
    true := by decide +kernel

/-- The row 376 in the columns of the group 254. -/
theorem row254_376 : rowsInCut Common.factors RowFactors.factors params 254 [chosenRows.row376] 1952
    = true := rowsInCut_of_partialSum (partialSum_node rfl (partialSum_node rfl (partialSum_node rfl
    part254_0.2.2.2.2.2.2.1 part254_1.2.2.2.2.2.2.2.2.1) part254_2.2.2.2.2.2.2.1) (partialSum_node
    rfl part254_3.2.2.2.2.2.2.1 part254_4.2.2.2.2.2.2.1)) rest254_376

/-- The row 376 as a part of the list of the rows. -/
theorem rows254_2 : rowsIn Common.factors RowFactors.factors params 254 (((chosenRows.drop 1).drop
    1).take 1) 1952 = true := rowsIn_of_cut chosen shape (List.Subset.trans (List.take_subset _ _)
    (List.Subset.trans (List.drop_subset _ _) (List.drop_subset _ _))) row254_376

/-- The sum of the row 379 in the columns of the group 254 is a multiple of the stored row. -/
theorem rest254_379 : rowRest Common.factors RowFactors.factors params 254 chosenRows.row379 1691
    (Nat.add (Nat.add (Nat.add X254_379_0 X254_379_1) X254_379_2) (Nat.add X254_379_3 X254_379_4))
    (Nat.add (Nat.add (Nat.add Y254_379_0 Y254_379_1) Y254_379_2) (Nat.add Y254_379_3 Y254_379_4)) =
    true := by decide +kernel

/-- The row 379 in the columns of the group 254. -/
theorem row254_379 : rowsInCut Common.factors RowFactors.factors params 254 [chosenRows.row379] 1691
    = true := rowsInCut_of_partialSum (partialSum_node rfl (partialSum_node rfl (partialSum_node rfl
    part254_0.2.2.2.2.2.2.2.1 part254_1.2.2.2.2.2.2.2.2.2.1) part254_2.2.2.2.2.2.2.2.1)
    (partialSum_node rfl part254_3.2.2.2.2.2.2.2.1 part254_4.2.2.2.2.2.2.2.1)) rest254_379

/-- The row 379 as a part of the list of the rows. -/
theorem rows254_3 : rowsIn Common.factors RowFactors.factors params 254 ((((chosenRows.drop 1).drop
    1).drop 1).take 1) 1691 = true := rowsIn_of_cut chosen shape (List.Subset.trans
    (List.take_subset _ _) (List.Subset.trans (List.drop_subset _ _) (List.Subset.trans
    (List.drop_subset _ _) (List.drop_subset _ _)))) row254_379

/-- The sum of the row 438 in the columns of the group 254 is a multiple of the stored row. -/
theorem rest254_438 : rowRest Common.factors RowFactors.factors params 254 chosenRows.row438 1779
    (Nat.add (Nat.add (Nat.add X254_438_0 X254_438_1) X254_438_2) (Nat.add X254_438_3 X254_438_4))
    (Nat.add (Nat.add (Nat.add Y254_438_0 Y254_438_1) Y254_438_2) (Nat.add Y254_438_3 Y254_438_4)) =
    true := by decide +kernel

/-- The row 438 in the columns of the group 254. -/
theorem row254_438 : rowsInCut Common.factors RowFactors.factors params 254 [chosenRows.row438] 1779
    = true := rowsInCut_of_partialSum (partialSum_node rfl (partialSum_node rfl (partialSum_node rfl
    part254_0.2.2.2.2.2.2.2.2 part254_1.2.2.2.2.2.2.2.2.2.2) part254_2.2.2.2.2.2.2.2.2)
    (partialSum_node rfl part254_3.2.2.2.2.2.2.2.2 part254_4.2.2.2.2.2.2.2.2)) rest254_438

/-- The row 438 as a part of the list of the rows. -/
theorem rows254_4 : rowsIn Common.factors RowFactors.factors params 254 ((((chosenRows.drop 1).drop
    1).drop 1).drop 1) 1779 = true := rowsIn_of_cut chosen shape (List.Subset.trans
    (List.drop_subset _ _) (List.Subset.trans (List.drop_subset _ _) (List.Subset.trans
    (List.drop_subset _ _) (List.drop_subset _ _)))) row254_438

/-- The stored values and the rows in the columns of the group 254. -/
theorem group254 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 254 = true := chosenInGroup_of_parts (countIn_node rfl (countIn_node rfl
    (countIn_node rfl (countIn_of_cut part254_0.1) (countIn_node rfl (countIn_of_cut part254_0.2.1)
    (countIn_node rfl (countIn_node rfl (countIn_of_cut part254_0.2.2.1) (countIn_node rfl
    (countIn_node rfl (countIn_of_cut part254_0.2.2.2.1) (countIn_of_cut part254_1.1))
    (countIn_of_cut part254_1.2.1))) (countIn_of_cut part254_1.2.2.1)))) (countIn_node rfl
    (countIn_node rfl (countIn_of_cut part254_1.2.2.2.1) (countIn_node rfl (countIn_of_cut
    part254_1.2.2.2.2.1) (countIn_node rfl (countIn_node rfl (countIn_node rfl (countIn_of_cut
    part254_1.2.2.2.2.2.1) (countIn_of_cut part254_2.1)) (countIn_of_cut part254_2.2.1))
    (countIn_of_cut part254_2.2.2.1)))) (countIn_of_cut part254_2.2.2.2.1))) (countIn_node rfl
    (countIn_of_cut part254_3.1) (countIn_node rfl (countIn_node rfl (countIn_node rfl
    (countIn_of_cut part254_3.2.1) (countIn_node rfl (countIn_of_cut part254_3.2.2.1) (countIn_node
    rfl (countIn_node rfl (countIn_of_cut part254_3.2.2.2.1) (countIn_of_cut part254_4.1))
    (countIn_of_cut part254_4.2.1)))) (countIn_of_cut part254_4.2.2.1)) (countIn_of_cut
    part254_4.2.2.2.1)))) (rowsIn_append 1 rows254_0 (rowsIn_append 1 rows254_1 (rowsIn_append 1
    rows254_2 (rowsIn_append 1 rows254_3 rows254_4)))) (by decide +kernel)

/-- The sum of the row 0 in the columns of the group 258 is a multiple of the stored row. -/
theorem rest258_0 : rowRest Common.factors RowFactors.factors params 258 chosenRows.row0 1789
    (Nat.add (Nat.add (Nat.add X258_0_0 X258_0_1) X258_0_2) (Nat.add X258_0_3 X258_0_4)) (Nat.add
    (Nat.add (Nat.add Y258_0_0 Y258_0_1) Y258_0_2) (Nat.add Y258_0_3 Y258_0_4)) = true :=
    by decide +kernel

/-- The row 0 in the columns of the group 258. -/
theorem row258_0 : rowsInCut Common.factors RowFactors.factors params 258 [chosenRows.row0] 1789 =
    true := rowsInCut_of_partialSum (partialSum_node rfl (partialSum_node rfl (partialSum_node rfl
    part258_0.2.2.2.2.1 part258_1.2.2.2.2.2.2.1) part258_2.2.2.2.2.1) (partialSum_node rfl
    part258_3.2.2.2.2.1 part258_4.2.2.2.2.1)) rest258_0

/-- The row 0 as a part of the list of the rows. -/
theorem rows258_0 : rowsIn Common.factors RowFactors.factors params 258 (chosenRows.take 1) 1789 =
    true := rowsIn_of_cut chosen shape (List.take_subset _ _) row258_0

/-- The sum of the row 375 in the columns of the group 258 is a multiple of the stored row. -/
theorem rest258_375 : rowRest Common.factors RowFactors.factors params 258 chosenRows.row375 2294
    (Nat.add (Nat.add (Nat.add X258_375_0 X258_375_1) X258_375_2) (Nat.add X258_375_3 X258_375_4))
    (Nat.add (Nat.add (Nat.add Y258_375_0 Y258_375_1) Y258_375_2) (Nat.add Y258_375_3 Y258_375_4)) =
    true := rowRest_of_large (by decide +kernel)

/-- The row 375 in the columns of the group 258. -/
theorem row258_375 : rowsInCut Common.factors RowFactors.factors params 258 [chosenRows.row375] 2294
    = true := rowsInCut_of_partialSum (partialSum_node rfl (partialSum_node rfl (partialSum_node rfl
    part258_0.2.2.2.2.2.1 part258_1.2.2.2.2.2.2.2.1) part258_2.2.2.2.2.2.1) (partialSum_node rfl
    part258_3.2.2.2.2.2.1 part258_4.2.2.2.2.2.1)) rest258_375

/-- The row 375 as a part of the list of the rows. -/
theorem rows258_1 : rowsIn Common.factors RowFactors.factors params 258 ((chosenRows.drop 1).take 1)
    2294 = true := rowsIn_of_cut chosen shape (List.Subset.trans (List.take_subset _ _)
    (List.drop_subset _ _)) row258_375

/-- The sum of the row 376 in the columns of the group 258 is a multiple of the stored row. -/
theorem rest258_376 : rowRest Common.factors RowFactors.factors params 258 chosenRows.row376 1960
    (Nat.add (Nat.add (Nat.add X258_376_0 X258_376_1) X258_376_2) (Nat.add X258_376_3 X258_376_4))
    (Nat.add (Nat.add (Nat.add Y258_376_0 Y258_376_1) Y258_376_2) (Nat.add Y258_376_3 Y258_376_4)) =
    true := by decide +kernel

/-- The row 376 in the columns of the group 258. -/
theorem row258_376 : rowsInCut Common.factors RowFactors.factors params 258 [chosenRows.row376] 1960
    = true := rowsInCut_of_partialSum (partialSum_node rfl (partialSum_node rfl (partialSum_node rfl
    part258_0.2.2.2.2.2.2.1 part258_1.2.2.2.2.2.2.2.2.1) part258_2.2.2.2.2.2.2.1) (partialSum_node
    rfl part258_3.2.2.2.2.2.2.1 part258_4.2.2.2.2.2.2.1)) rest258_376

/-- The row 376 as a part of the list of the rows. -/
theorem rows258_2 : rowsIn Common.factors RowFactors.factors params 258 (((chosenRows.drop 1).drop
    1).take 1) 1960 = true := rowsIn_of_cut chosen shape (List.Subset.trans (List.take_subset _ _)
    (List.Subset.trans (List.drop_subset _ _) (List.drop_subset _ _))) row258_376

/-- The sum of the row 379 in the columns of the group 258 is a multiple of the stored row. -/
theorem rest258_379 : rowRest Common.factors RowFactors.factors params 258 chosenRows.row379 1696
    (Nat.add (Nat.add (Nat.add X258_379_0 X258_379_1) X258_379_2) (Nat.add X258_379_3 X258_379_4))
    (Nat.add (Nat.add (Nat.add Y258_379_0 Y258_379_1) Y258_379_2) (Nat.add Y258_379_3 Y258_379_4)) =
    true := by decide +kernel

/-- The row 379 in the columns of the group 258. -/
theorem row258_379 : rowsInCut Common.factors RowFactors.factors params 258 [chosenRows.row379] 1696
    = true := rowsInCut_of_partialSum (partialSum_node rfl (partialSum_node rfl (partialSum_node rfl
    part258_0.2.2.2.2.2.2.2.1 part258_1.2.2.2.2.2.2.2.2.2.1) part258_2.2.2.2.2.2.2.2.1)
    (partialSum_node rfl part258_3.2.2.2.2.2.2.2.1 part258_4.2.2.2.2.2.2.2.1)) rest258_379

/-- The row 379 as a part of the list of the rows. -/
theorem rows258_3 : rowsIn Common.factors RowFactors.factors params 258 ((((chosenRows.drop 1).drop
    1).drop 1).take 1) 1696 = true := rowsIn_of_cut chosen shape (List.Subset.trans
    (List.take_subset _ _) (List.Subset.trans (List.drop_subset _ _) (List.Subset.trans
    (List.drop_subset _ _) (List.drop_subset _ _)))) row258_379

/-- The sum of the row 438 in the columns of the group 258 is a multiple of the stored row. -/
theorem rest258_438 : rowRest Common.factors RowFactors.factors params 258 chosenRows.row438 1789
    (Nat.add (Nat.add (Nat.add X258_438_0 X258_438_1) X258_438_2) (Nat.add X258_438_3 X258_438_4))
    (Nat.add (Nat.add (Nat.add Y258_438_0 Y258_438_1) Y258_438_2) (Nat.add Y258_438_3 Y258_438_4)) =
    true := by decide +kernel

/-- The row 438 in the columns of the group 258. -/
theorem row258_438 : rowsInCut Common.factors RowFactors.factors params 258 [chosenRows.row438] 1789
    = true := rowsInCut_of_partialSum (partialSum_node rfl (partialSum_node rfl (partialSum_node rfl
    part258_0.2.2.2.2.2.2.2.2 part258_1.2.2.2.2.2.2.2.2.2.2) part258_2.2.2.2.2.2.2.2.2)
    (partialSum_node rfl part258_3.2.2.2.2.2.2.2.2 part258_4.2.2.2.2.2.2.2.2)) rest258_438

/-- The row 438 as a part of the list of the rows. -/
theorem rows258_4 : rowsIn Common.factors RowFactors.factors params 258 ((((chosenRows.drop 1).drop
    1).drop 1).drop 1) 1789 = true := rowsIn_of_cut chosen shape (List.Subset.trans
    (List.drop_subset _ _) (List.Subset.trans (List.drop_subset _ _) (List.Subset.trans
    (List.drop_subset _ _) (List.drop_subset _ _)))) row258_438

/-- The stored values and the rows in the columns of the group 258. -/
theorem group258 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 258 = true := chosenInGroup_of_parts (countIn_node rfl (countIn_node rfl
    (countIn_node rfl (countIn_of_cut part258_0.1) (countIn_node rfl (countIn_of_cut part258_0.2.1)
    (countIn_node rfl (countIn_node rfl (countIn_of_cut part258_0.2.2.1) (countIn_node rfl
    (countIn_node rfl (countIn_of_cut part258_0.2.2.2.1) (countIn_of_cut part258_1.1))
    (countIn_of_cut part258_1.2.1))) (countIn_of_cut part258_1.2.2.1)))) (countIn_node rfl
    (countIn_node rfl (countIn_of_cut part258_1.2.2.2.1) (countIn_node rfl (countIn_of_cut
    part258_1.2.2.2.2.1) (countIn_node rfl (countIn_node rfl (countIn_node rfl (countIn_of_cut
    part258_1.2.2.2.2.2.1) (countIn_of_cut part258_2.1)) (countIn_of_cut part258_2.2.1))
    (countIn_of_cut part258_2.2.2.1)))) (countIn_of_cut part258_2.2.2.2.1))) (countIn_node rfl
    (countIn_of_cut part258_3.1) (countIn_node rfl (countIn_node rfl (countIn_node rfl
    (countIn_of_cut part258_3.2.1) (countIn_node rfl (countIn_of_cut part258_3.2.2.1) (countIn_node
    rfl (countIn_node rfl (countIn_of_cut part258_3.2.2.2.1) (countIn_of_cut part258_4.1))
    (countIn_of_cut part258_4.2.1)))) (countIn_of_cut part258_4.2.2.1)) (countIn_of_cut
    part258_4.2.2.2.1)))) (rowsIn_append 1 rows258_0 (rowsIn_append 1 rows258_1 (rowsIn_append 1
    rows258_2 (rowsIn_append 1 rows258_3 rows258_4)))) (by decide +kernel)

/-- The sum of the row 0 in the columns of the group 259 is a multiple of the stored row. -/
theorem rest259_0 : rowRest Common.factors RowFactors.factors params 259 chosenRows.row0 1683
    (Nat.add (Nat.add (Nat.add X259_0_0 X259_0_1) X259_0_2) (Nat.add (Nat.add X259_0_3 X259_0_4)
    X259_0_5)) (Nat.add (Nat.add (Nat.add Y259_0_0 Y259_0_1) Y259_0_2) (Nat.add (Nat.add Y259_0_3
    Y259_0_4) Y259_0_5)) = true := by decide +kernel

/-- The row 0 in the columns of the group 259. -/
theorem row259_0 : rowsInCut Common.factors RowFactors.factors params 259 [chosenRows.row0] 1683 =
    true := rowsInCut_of_partialSum (partialSum_node rfl (partialSum_node rfl (partialSum_node rfl
    part259_0.2.2.2.2.1 part259_1.2.2.2.2.2.1) part259_2.2.2.2.1) (partialSum_node rfl
    (partialSum_node rfl part259_3.2.2.2.1 part259_4.2.2.2.2.2.2.1) part259_5.2.2.2.2.1)) rest259_0

/-- The row 0 as a part of the list of the rows. -/
theorem rows259_0 : rowsIn Common.factors RowFactors.factors params 259 (chosenRows.take 1) 1683 =
    true := rowsIn_of_cut chosen shape (List.take_subset _ _) row259_0

/-- The sum of the row 375 in the columns of the group 259 is a multiple of the stored row. -/
theorem rest259_375 : rowRest Common.factors RowFactors.factors params 259 chosenRows.row375 2210
    (Nat.add (Nat.add (Nat.add X259_375_0 X259_375_1) X259_375_2) (Nat.add (Nat.add X259_375_3
    X259_375_4) X259_375_5)) (Nat.add (Nat.add (Nat.add Y259_375_0 Y259_375_1) Y259_375_2) (Nat.add
    (Nat.add Y259_375_3 Y259_375_4) Y259_375_5)) = true := rowRest_of_large (by decide +kernel)

/-- The row 375 in the columns of the group 259. -/
theorem row259_375 : rowsInCut Common.factors RowFactors.factors params 259 [chosenRows.row375] 2210
    = true := rowsInCut_of_partialSum (partialSum_node rfl (partialSum_node rfl (partialSum_node rfl
    part259_0.2.2.2.2.2.1 part259_1.2.2.2.2.2.2.1) part259_2.2.2.2.2.1) (partialSum_node rfl
    (partialSum_node rfl part259_3.2.2.2.2.1 part259_4.2.2.2.2.2.2.2.1) part259_5.2.2.2.2.2.1))
    rest259_375

/-- The row 375 as a part of the list of the rows. -/
theorem rows259_1 : rowsIn Common.factors RowFactors.factors params 259 ((chosenRows.drop 1).take 1)
    2210 = true := rowsIn_of_cut chosen shape (List.Subset.trans (List.take_subset _ _)
    (List.drop_subset _ _)) row259_375

/-- The sum of the row 376 in the columns of the group 259 is a multiple of the stored row. -/
theorem rest259_376 : rowRest Common.factors RowFactors.factors params 259 chosenRows.row376 1822
    (Nat.add (Nat.add (Nat.add X259_376_0 X259_376_1) X259_376_2) (Nat.add (Nat.add X259_376_3
    X259_376_4) X259_376_5)) (Nat.add (Nat.add (Nat.add Y259_376_0 Y259_376_1) Y259_376_2) (Nat.add
    (Nat.add Y259_376_3 Y259_376_4) Y259_376_5)) = true := by decide +kernel

/-- The row 376 in the columns of the group 259. -/
theorem row259_376 : rowsInCut Common.factors RowFactors.factors params 259 [chosenRows.row376] 1822
    = true := rowsInCut_of_partialSum (partialSum_node rfl (partialSum_node rfl (partialSum_node rfl
    part259_0.2.2.2.2.2.2.1 part259_1.2.2.2.2.2.2.2.1) part259_2.2.2.2.2.2.1) (partialSum_node rfl
    (partialSum_node rfl part259_3.2.2.2.2.2.1 part259_4.2.2.2.2.2.2.2.2.1)
    part259_5.2.2.2.2.2.2.1)) rest259_376

/-- The row 376 as a part of the list of the rows. -/
theorem rows259_2 : rowsIn Common.factors RowFactors.factors params 259 (((chosenRows.drop 1).drop
    1).take 1) 1822 = true := rowsIn_of_cut chosen shape (List.Subset.trans (List.take_subset _ _)
    (List.Subset.trans (List.drop_subset _ _) (List.drop_subset _ _))) row259_376

/-- The sum of the row 379 in the columns of the group 259 is a multiple of the stored row. -/
theorem rest259_379 : rowRest Common.factors RowFactors.factors params 259 chosenRows.row379 1626
    (Nat.add (Nat.add (Nat.add X259_379_0 X259_379_1) X259_379_2) (Nat.add (Nat.add X259_379_3
    X259_379_4) X259_379_5)) (Nat.add (Nat.add (Nat.add Y259_379_0 Y259_379_1) Y259_379_2) (Nat.add
    (Nat.add Y259_379_3 Y259_379_4) Y259_379_5)) = true := by decide +kernel

/-- The row 379 in the columns of the group 259. -/
theorem row259_379 : rowsInCut Common.factors RowFactors.factors params 259 [chosenRows.row379] 1626
    = true := rowsInCut_of_partialSum (partialSum_node rfl (partialSum_node rfl (partialSum_node rfl
    part259_0.2.2.2.2.2.2.2.1 part259_1.2.2.2.2.2.2.2.2.1) part259_2.2.2.2.2.2.2.1) (partialSum_node
    rfl (partialSum_node rfl part259_3.2.2.2.2.2.2.1 part259_4.2.2.2.2.2.2.2.2.2.1)
    part259_5.2.2.2.2.2.2.2.1)) rest259_379

/-- The row 379 as a part of the list of the rows. -/
theorem rows259_3 : rowsIn Common.factors RowFactors.factors params 259 ((((chosenRows.drop 1).drop
    1).drop 1).take 1) 1626 = true := rowsIn_of_cut chosen shape (List.Subset.trans
    (List.take_subset _ _) (List.Subset.trans (List.drop_subset _ _) (List.Subset.trans
    (List.drop_subset _ _) (List.drop_subset _ _)))) row259_379

/-- The sum of the row 438 in the columns of the group 259 is a multiple of the stored row. -/
theorem rest259_438 : rowRest Common.factors RowFactors.factors params 259 chosenRows.row438 1684
    (Nat.add (Nat.add (Nat.add X259_438_0 X259_438_1) X259_438_2) (Nat.add (Nat.add X259_438_3
    X259_438_4) X259_438_5)) (Nat.add (Nat.add (Nat.add Y259_438_0 Y259_438_1) Y259_438_2) (Nat.add
    (Nat.add Y259_438_3 Y259_438_4) Y259_438_5)) = true := by decide +kernel

/-- The row 438 in the columns of the group 259. -/
theorem row259_438 : rowsInCut Common.factors RowFactors.factors params 259 [chosenRows.row438] 1684
    = true := rowsInCut_of_partialSum (partialSum_node rfl (partialSum_node rfl (partialSum_node rfl
    part259_0.2.2.2.2.2.2.2.2 part259_1.2.2.2.2.2.2.2.2.2) part259_2.2.2.2.2.2.2.2) (partialSum_node
    rfl (partialSum_node rfl part259_3.2.2.2.2.2.2.2 part259_4.2.2.2.2.2.2.2.2.2.2)
    part259_5.2.2.2.2.2.2.2.2)) rest259_438

/-- The row 438 as a part of the list of the rows. -/
theorem rows259_4 : rowsIn Common.factors RowFactors.factors params 259 ((((chosenRows.drop 1).drop
    1).drop 1).drop 1) 1684 = true := rowsIn_of_cut chosen shape (List.Subset.trans
    (List.drop_subset _ _) (List.Subset.trans (List.drop_subset _ _) (List.Subset.trans
    (List.drop_subset _ _) (List.drop_subset _ _)))) row259_438

/-- The stored values and the rows in the columns of the group 259. -/
theorem group259 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 259 = true := chosenInGroup_of_parts (countIn_node rfl (countIn_node rfl
    (countIn_node rfl (countIn_of_cut part259_0.1) (countIn_node rfl (countIn_of_cut part259_0.2.1)
    (countIn_node rfl (countIn_node rfl (countIn_of_cut part259_0.2.2.1) (countIn_node rfl
    (countIn_of_cut part259_0.2.2.2.1) (countIn_of_cut part259_1.1))) (countIn_of_cut
    part259_1.2.1)))) (countIn_node rfl (countIn_node rfl (countIn_of_cut part259_1.2.2.1)
    (countIn_node rfl (countIn_of_cut part259_1.2.2.2.1) (countIn_node rfl (countIn_node rfl
    (countIn_of_cut part259_1.2.2.2.2.1) (countIn_of_cut part259_2.1)) (countIn_of_cut
    part259_2.2.1)))) (countIn_of_cut part259_2.2.2.1))) (countIn_node rfl (countIn_node rfl
    (countIn_of_cut part259_3.1) (countIn_node rfl (countIn_node rfl (countIn_of_cut part259_3.2.1)
    (countIn_node rfl (countIn_node rfl (countIn_of_cut part259_3.2.2.1) (countIn_of_cut
    part259_4.1)) (countIn_of_cut part259_4.2.1))) (countIn_of_cut part259_4.2.2.1))) (countIn_node
    rfl (countIn_node rfl (countIn_node rfl (countIn_of_cut part259_4.2.2.2.1) (countIn_node rfl
    (countIn_of_cut part259_4.2.2.2.2.1) (countIn_node rfl (countIn_node rfl (countIn_of_cut
    part259_4.2.2.2.2.2.1) (countIn_of_cut part259_5.1)) (countIn_of_cut part259_5.2.1))))
    (countIn_of_cut part259_5.2.2.1)) (countIn_of_cut part259_5.2.2.2.1)))) (rowsIn_append 1
    rows259_0 (rowsIn_append 1 rows259_1 (rowsIn_append 1 rows259_2 (rowsIn_append 1 rows259_3
    rows259_4)))) (by decide +kernel)

/-- The sum of the row 0 in the columns of the group 261 is a multiple of the stored row. -/
theorem rest261_0 : rowRest Common.factors RowFactors.factors params 261 chosenRows.row0 1752
    (Nat.add (Nat.add (Nat.add X261_0_0 X261_0_1) X261_0_2) (Nat.add X261_0_3 X261_0_4)) (Nat.add
    (Nat.add (Nat.add Y261_0_0 Y261_0_1) Y261_0_2) (Nat.add Y261_0_3 Y261_0_4)) = true :=
    by decide +kernel

/-- The row 0 in the columns of the group 261. -/
theorem row261_0 : rowsInCut Common.factors RowFactors.factors params 261 [chosenRows.row0] 1752 =
    true := rowsInCut_of_partialSum (partialSum_node rfl (partialSum_node rfl (partialSum_node rfl
    part261_0.2.2.2.2.1 part261_1.2.2.2.2.2.1) part261_2.2.2.2.1) (partialSum_node rfl
    part261_3.2.2.2.2.1 part261_4.2.2.2.2.1)) rest261_0

/-- The row 0 as a part of the list of the rows. -/
theorem rows261_0 : rowsIn Common.factors RowFactors.factors params 261 (chosenRows.take 1) 1752 =
    true := rowsIn_of_cut chosen shape (List.take_subset _ _) row261_0

/-- The sum of the row 375 in the columns of the group 261 is a multiple of the stored row. -/
theorem rest261_375 : rowRest Common.factors RowFactors.factors params 261 chosenRows.row375 2159
    (Nat.add (Nat.add (Nat.add X261_375_0 X261_375_1) X261_375_2) (Nat.add X261_375_3 X261_375_4))
    (Nat.add (Nat.add (Nat.add Y261_375_0 Y261_375_1) Y261_375_2) (Nat.add Y261_375_3 Y261_375_4)) =
    true := rowRest_of_large (by decide +kernel)

/-- The row 375 in the columns of the group 261. -/
theorem row261_375 : rowsInCut Common.factors RowFactors.factors params 261 [chosenRows.row375] 2159
    = true := rowsInCut_of_partialSum (partialSum_node rfl (partialSum_node rfl (partialSum_node rfl
    part261_0.2.2.2.2.2.1 part261_1.2.2.2.2.2.2.1) part261_2.2.2.2.2.1) (partialSum_node rfl
    part261_3.2.2.2.2.2.1 part261_4.2.2.2.2.2.1)) rest261_375

/-- The row 375 as a part of the list of the rows. -/
theorem rows261_1 : rowsIn Common.factors RowFactors.factors params 261 ((chosenRows.drop 1).take 1)
    2159 = true := rowsIn_of_cut chosen shape (List.Subset.trans (List.take_subset _ _)
    (List.drop_subset _ _)) row261_375

/-- The sum of the row 376 in the columns of the group 261 is a multiple of the stored row. -/
theorem rest261_376 : rowRest Common.factors RowFactors.factors params 261 chosenRows.row376 1820
    (Nat.add (Nat.add (Nat.add X261_376_0 X261_376_1) X261_376_2) (Nat.add X261_376_3 X261_376_4))
    (Nat.add (Nat.add (Nat.add Y261_376_0 Y261_376_1) Y261_376_2) (Nat.add Y261_376_3 Y261_376_4)) =
    true := by decide +kernel

/-- The row 376 in the columns of the group 261. -/
theorem row261_376 : rowsInCut Common.factors RowFactors.factors params 261 [chosenRows.row376] 1820
    = true := rowsInCut_of_partialSum (partialSum_node rfl (partialSum_node rfl (partialSum_node rfl
    part261_0.2.2.2.2.2.2.1 part261_1.2.2.2.2.2.2.2.1) part261_2.2.2.2.2.2.1) (partialSum_node rfl
    part261_3.2.2.2.2.2.2.1 part261_4.2.2.2.2.2.2.1)) rest261_376

/-- The row 376 as a part of the list of the rows. -/
theorem rows261_2 : rowsIn Common.factors RowFactors.factors params 261 (((chosenRows.drop 1).drop
    1).take 1) 1820 = true := rowsIn_of_cut chosen shape (List.Subset.trans (List.take_subset _ _)
    (List.Subset.trans (List.drop_subset _ _) (List.drop_subset _ _))) row261_376

/-- The sum of the row 379 in the columns of the group 261 is a multiple of the stored row. -/
theorem rest261_379 : rowRest Common.factors RowFactors.factors params 261 chosenRows.row379 1660
    (Nat.add (Nat.add (Nat.add X261_379_0 X261_379_1) X261_379_2) (Nat.add X261_379_3 X261_379_4))
    (Nat.add (Nat.add (Nat.add Y261_379_0 Y261_379_1) Y261_379_2) (Nat.add Y261_379_3 Y261_379_4)) =
    true := by decide +kernel

/-- The row 379 in the columns of the group 261. -/
theorem row261_379 : rowsInCut Common.factors RowFactors.factors params 261 [chosenRows.row379] 1660
    = true := rowsInCut_of_partialSum (partialSum_node rfl (partialSum_node rfl (partialSum_node rfl
    part261_0.2.2.2.2.2.2.2.1 part261_1.2.2.2.2.2.2.2.2.1) part261_2.2.2.2.2.2.2.1) (partialSum_node
    rfl part261_3.2.2.2.2.2.2.2.1 part261_4.2.2.2.2.2.2.2.1)) rest261_379

/-- The row 379 as a part of the list of the rows. -/
theorem rows261_3 : rowsIn Common.factors RowFactors.factors params 261 ((((chosenRows.drop 1).drop
    1).drop 1).take 1) 1660 = true := rowsIn_of_cut chosen shape (List.Subset.trans
    (List.take_subset _ _) (List.Subset.trans (List.drop_subset _ _) (List.Subset.trans
    (List.drop_subset _ _) (List.drop_subset _ _)))) row261_379

/-- The sum of the row 438 in the columns of the group 261 is a multiple of the stored row. -/
theorem rest261_438 : rowRest Common.factors RowFactors.factors params 261 chosenRows.row438 1753
    (Nat.add (Nat.add (Nat.add X261_438_0 X261_438_1) X261_438_2) (Nat.add X261_438_3 X261_438_4))
    (Nat.add (Nat.add (Nat.add Y261_438_0 Y261_438_1) Y261_438_2) (Nat.add Y261_438_3 Y261_438_4)) =
    true := by decide +kernel

/-- The row 438 in the columns of the group 261. -/
theorem row261_438 : rowsInCut Common.factors RowFactors.factors params 261 [chosenRows.row438] 1753
    = true := rowsInCut_of_partialSum (partialSum_node rfl (partialSum_node rfl (partialSum_node rfl
    part261_0.2.2.2.2.2.2.2.2 part261_1.2.2.2.2.2.2.2.2.2) part261_2.2.2.2.2.2.2.2) (partialSum_node
    rfl part261_3.2.2.2.2.2.2.2.2 part261_4.2.2.2.2.2.2.2.2)) rest261_438

/-- The row 438 as a part of the list of the rows. -/
theorem rows261_4 : rowsIn Common.factors RowFactors.factors params 261 ((((chosenRows.drop 1).drop
    1).drop 1).drop 1) 1753 = true := rowsIn_of_cut chosen shape (List.Subset.trans
    (List.drop_subset _ _) (List.Subset.trans (List.drop_subset _ _) (List.Subset.trans
    (List.drop_subset _ _) (List.drop_subset _ _)))) row261_438

/-- The stored values and the rows in the columns of the group 261. -/
theorem group261 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 261 = true := chosenInGroup_of_parts (countIn_node rfl (countIn_node rfl
    (countIn_node rfl (countIn_of_cut part261_0.1) (countIn_node rfl (countIn_of_cut part261_0.2.1)
    (countIn_node rfl (countIn_node rfl (countIn_of_cut part261_0.2.2.1) (countIn_node rfl
    (countIn_of_cut part261_0.2.2.2.1) (countIn_of_cut part261_1.1))) (countIn_of_cut
    part261_1.2.1)))) (countIn_node rfl (countIn_node rfl (countIn_of_cut part261_1.2.2.1)
    (countIn_node rfl (countIn_of_cut part261_1.2.2.2.1) (countIn_node rfl (countIn_node rfl
    (countIn_of_cut part261_1.2.2.2.2.1) (countIn_of_cut part261_2.1)) (countIn_of_cut
    part261_2.2.1)))) (countIn_of_cut part261_2.2.2.1))) (countIn_node rfl (countIn_of_cut
    part261_3.1) (countIn_node rfl (countIn_node rfl (countIn_node rfl (countIn_of_cut
    part261_3.2.1) (countIn_node rfl (countIn_of_cut part261_3.2.2.1) (countIn_node rfl
    (countIn_node rfl (countIn_of_cut part261_3.2.2.2.1) (countIn_of_cut part261_4.1))
    (countIn_of_cut part261_4.2.1)))) (countIn_of_cut part261_4.2.2.1)) (countIn_of_cut
    part261_4.2.2.2.1)))) (rowsIn_append 1 rows261_0 (rowsIn_append 1 rows261_1 (rowsIn_append 1
    rows261_2 (rowsIn_append 1 rows261_3 rows261_4)))) (by decide +kernel)

/-- The sum of the row 0 in the columns of the group 263 is a multiple of the stored row. -/
theorem rest263_0 : rowRest Common.factors RowFactors.factors params 263 chosenRows.row0 1142
    (Nat.add (Nat.add (Nat.add X263_0_0 X263_0_1) X263_0_2) (Nat.add X263_0_3 X263_0_4)) (Nat.add
    (Nat.add (Nat.add Y263_0_0 Y263_0_1) Y263_0_2) (Nat.add Y263_0_3 Y263_0_4)) = true :=
    by decide +kernel

/-- The row 0 in the columns of the group 263. -/
theorem row263_0 : rowsInCut Common.factors RowFactors.factors params 263 [chosenRows.row0] 1142 =
    true := rowsInCut_of_partialSum (partialSum_node rfl (partialSum_node rfl (partialSum_node rfl
    part263_0.2.2.2.2.1 part263_1.2.2.2.2.2.1) part263_2.2.2.2.1) (partialSum_node rfl
    part263_3.2.2.2.2.1 part263_4.2.2.2.2.1)) rest263_0

/-- The row 0 as a part of the list of the rows. -/
theorem rows263_0 : rowsIn Common.factors RowFactors.factors params 263 (chosenRows.take 1) 1142 =
    true := rowsIn_of_cut chosen shape (List.take_subset _ _) row263_0

/-- The sum of the row 375 in the columns of the group 263 is a multiple of the stored row. -/
theorem rest263_375 : rowRest Common.factors RowFactors.factors params 263 chosenRows.row375 1478
    (Nat.add (Nat.add (Nat.add X263_375_0 X263_375_1) X263_375_2) (Nat.add X263_375_3 X263_375_4))
    (Nat.add (Nat.add (Nat.add Y263_375_0 Y263_375_1) Y263_375_2) (Nat.add Y263_375_3 Y263_375_4)) =
    true := rowRest_of_large (by decide +kernel)

/-- The row 375 in the columns of the group 263. -/
theorem row263_375 : rowsInCut Common.factors RowFactors.factors params 263 [chosenRows.row375] 1478
    = true := rowsInCut_of_partialSum (partialSum_node rfl (partialSum_node rfl (partialSum_node rfl
    part263_0.2.2.2.2.2.1 part263_1.2.2.2.2.2.2.1) part263_2.2.2.2.2.1) (partialSum_node rfl
    part263_3.2.2.2.2.2.1 part263_4.2.2.2.2.2.1)) rest263_375

/-- The row 375 as a part of the list of the rows. -/
theorem rows263_1 : rowsIn Common.factors RowFactors.factors params 263 ((chosenRows.drop 1).take 1)
    1478 = true := rowsIn_of_cut chosen shape (List.Subset.trans (List.take_subset _ _)
    (List.drop_subset _ _)) row263_375

/-- The sum of the row 376 in the columns of the group 263 is a multiple of the stored row. -/
theorem rest263_376 : rowRest Common.factors RowFactors.factors params 263 chosenRows.row376 1199
    (Nat.add (Nat.add (Nat.add X263_376_0 X263_376_1) X263_376_2) (Nat.add X263_376_3 X263_376_4))
    (Nat.add (Nat.add (Nat.add Y263_376_0 Y263_376_1) Y263_376_2) (Nat.add Y263_376_3 Y263_376_4)) =
    true := by decide +kernel

/-- The row 376 in the columns of the group 263. -/
theorem row263_376 : rowsInCut Common.factors RowFactors.factors params 263 [chosenRows.row376] 1199
    = true := rowsInCut_of_partialSum (partialSum_node rfl (partialSum_node rfl (partialSum_node rfl
    part263_0.2.2.2.2.2.2.1 part263_1.2.2.2.2.2.2.2.1) part263_2.2.2.2.2.2.1) (partialSum_node rfl
    part263_3.2.2.2.2.2.2.1 part263_4.2.2.2.2.2.2.1)) rest263_376

/-- The row 376 as a part of the list of the rows. -/
theorem rows263_2 : rowsIn Common.factors RowFactors.factors params 263 (((chosenRows.drop 1).drop
    1).take 1) 1199 = true := rowsIn_of_cut chosen shape (List.Subset.trans (List.take_subset _ _)
    (List.Subset.trans (List.drop_subset _ _) (List.drop_subset _ _))) row263_376

/-- The sum of the row 379 in the columns of the group 263 is a multiple of the stored row. -/
theorem rest263_379 : rowRest Common.factors RowFactors.factors params 263 chosenRows.row379 1051
    (Nat.add (Nat.add (Nat.add X263_379_0 X263_379_1) X263_379_2) (Nat.add X263_379_3 X263_379_4))
    (Nat.add (Nat.add (Nat.add Y263_379_0 Y263_379_1) Y263_379_2) (Nat.add Y263_379_3 Y263_379_4)) =
    true := by decide +kernel

/-- The row 379 in the columns of the group 263. -/
theorem row263_379 : rowsInCut Common.factors RowFactors.factors params 263 [chosenRows.row379] 1051
    = true := rowsInCut_of_partialSum (partialSum_node rfl (partialSum_node rfl (partialSum_node rfl
    part263_0.2.2.2.2.2.2.2.1 part263_1.2.2.2.2.2.2.2.2.1) part263_2.2.2.2.2.2.2.1) (partialSum_node
    rfl part263_3.2.2.2.2.2.2.2.1 part263_4.2.2.2.2.2.2.2.1)) rest263_379

/-- The row 379 as a part of the list of the rows. -/
theorem rows263_3 : rowsIn Common.factors RowFactors.factors params 263 ((((chosenRows.drop 1).drop
    1).drop 1).take 1) 1051 = true := rowsIn_of_cut chosen shape (List.Subset.trans
    (List.take_subset _ _) (List.Subset.trans (List.drop_subset _ _) (List.Subset.trans
    (List.drop_subset _ _) (List.drop_subset _ _)))) row263_379

/-- The sum of the row 438 in the columns of the group 263 is a multiple of the stored row. -/
theorem rest263_438 : rowRest Common.factors RowFactors.factors params 263 chosenRows.row438 1142
    (Nat.add (Nat.add (Nat.add X263_438_0 X263_438_1) X263_438_2) (Nat.add X263_438_3 X263_438_4))
    (Nat.add (Nat.add (Nat.add Y263_438_0 Y263_438_1) Y263_438_2) (Nat.add Y263_438_3 Y263_438_4)) =
    true := by decide +kernel

/-- The row 438 in the columns of the group 263. -/
theorem row263_438 : rowsInCut Common.factors RowFactors.factors params 263 [chosenRows.row438] 1142
    = true := rowsInCut_of_partialSum (partialSum_node rfl (partialSum_node rfl (partialSum_node rfl
    part263_0.2.2.2.2.2.2.2.2 part263_1.2.2.2.2.2.2.2.2.2) part263_2.2.2.2.2.2.2.2) (partialSum_node
    rfl part263_3.2.2.2.2.2.2.2.2 part263_4.2.2.2.2.2.2.2.2)) rest263_438

/-- The row 438 as a part of the list of the rows. -/
theorem rows263_4 : rowsIn Common.factors RowFactors.factors params 263 ((((chosenRows.drop 1).drop
    1).drop 1).drop 1) 1142 = true := rowsIn_of_cut chosen shape (List.Subset.trans
    (List.drop_subset _ _) (List.Subset.trans (List.drop_subset _ _) (List.Subset.trans
    (List.drop_subset _ _) (List.drop_subset _ _)))) row263_438

/-- The stored values and the rows in the columns of the group 263. -/
theorem group263 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 263 = true := chosenInGroup_of_parts (countIn_node rfl (countIn_node rfl
    (countIn_node rfl (countIn_of_cut part263_0.1) (countIn_node rfl (countIn_of_cut part263_0.2.1)
    (countIn_node rfl (countIn_node rfl (countIn_of_cut part263_0.2.2.1) (countIn_node rfl
    (countIn_of_cut part263_0.2.2.2.1) (countIn_of_cut part263_1.1))) (countIn_of_cut
    part263_1.2.1)))) (countIn_node rfl (countIn_node rfl (countIn_of_cut part263_1.2.2.1)
    (countIn_node rfl (countIn_of_cut part263_1.2.2.2.1) (countIn_node rfl (countIn_node rfl
    (countIn_of_cut part263_1.2.2.2.2.1) (countIn_of_cut part263_2.1)) (countIn_of_cut
    part263_2.2.1)))) (countIn_of_cut part263_2.2.2.1))) (countIn_node rfl (countIn_of_cut
    part263_3.1) (countIn_node rfl (countIn_node rfl (countIn_node rfl (countIn_of_cut
    part263_3.2.1) (countIn_node rfl (countIn_of_cut part263_3.2.2.1) (countIn_node rfl
    (countIn_node rfl (countIn_of_cut part263_3.2.2.2.1) (countIn_of_cut part263_4.1))
    (countIn_of_cut part263_4.2.1)))) (countIn_of_cut part263_4.2.2.1)) (countIn_of_cut
    part263_4.2.2.2.1)))) (rowsIn_append 1 rows263_0 (rowsIn_append 1 rows263_1 (rowsIn_append 1
    rows263_2 (rowsIn_append 1 rows263_3 rows263_4)))) (by decide +kernel)

/-- The sum of the row 0 in the columns of the group 264 is a multiple of the stored row. -/
theorem rest264_0 : rowRest Common.factors RowFactors.factors params 264 chosenRows.row0 1767
    (Nat.add (Nat.add (Nat.add (Nat.add X264_0_0 X264_0_1) X264_0_2) X264_0_3) (Nat.add (Nat.add
    X264_0_4 X264_0_5) (Nat.add X264_0_6 X264_0_7))) (Nat.add (Nat.add (Nat.add (Nat.add Y264_0_0
    Y264_0_1) Y264_0_2) Y264_0_3) (Nat.add (Nat.add Y264_0_4 Y264_0_5) (Nat.add Y264_0_6 Y264_0_7)))
    = true := by decide +kernel

/-- The row 0 in the columns of the group 264. -/
theorem row264_0 : rowsInCut Common.factors RowFactors.factors params 264 [chosenRows.row0] 1767 =
    true := rowsInCut_of_partialSum (partialSum_node rfl (partialSum_node rfl (partialSum_node rfl
    (partialSum_node rfl part264_0.2.2.2.1 part264_1.2.2.2.2.1) part264_2.2.2.2.2.2.1)
    part264_3.2.2.2.1) (partialSum_node rfl (partialSum_node rfl part264_4.2.2.2.1
    part264_5.2.2.2.2.2.2.1) (partialSum_node rfl part264_6.2.2.2.2.2.1 part264_7.2.2.2.1)))
    rest264_0

/-- The row 0 as a part of the list of the rows. -/
theorem rows264_0 : rowsIn Common.factors RowFactors.factors params 264 (chosenRows.take 1) 1767 =
    true := rowsIn_of_cut chosen shape (List.take_subset _ _) row264_0

/-- The sum of the row 375 in the columns of the group 264 is a multiple of the stored row. -/
theorem rest264_375 : rowRest Common.factors RowFactors.factors params 264 chosenRows.row375 2177
    (Nat.add (Nat.add (Nat.add (Nat.add X264_375_0 X264_375_1) X264_375_2) X264_375_3) (Nat.add
    (Nat.add X264_375_4 X264_375_5) (Nat.add X264_375_6 X264_375_7))) (Nat.add (Nat.add (Nat.add
    (Nat.add Y264_375_0 Y264_375_1) Y264_375_2) Y264_375_3) (Nat.add (Nat.add Y264_375_4 Y264_375_5)
    (Nat.add Y264_375_6 Y264_375_7))) = true := rowRest_of_large (by decide +kernel)

/-- The row 375 in the columns of the group 264. -/
theorem row264_375 : rowsInCut Common.factors RowFactors.factors params 264 [chosenRows.row375] 2177
    = true := rowsInCut_of_partialSum (partialSum_node rfl (partialSum_node rfl (partialSum_node rfl
    (partialSum_node rfl part264_0.2.2.2.2.1 part264_1.2.2.2.2.2.1) part264_2.2.2.2.2.2.2.1)
    part264_3.2.2.2.2.1) (partialSum_node rfl (partialSum_node rfl part264_4.2.2.2.2.1
    part264_5.2.2.2.2.2.2.2.1) (partialSum_node rfl part264_6.2.2.2.2.2.2.1 part264_7.2.2.2.2.1)))
    rest264_375

/-- The row 375 as a part of the list of the rows. -/
theorem rows264_1 : rowsIn Common.factors RowFactors.factors params 264 ((chosenRows.drop 1).take 1)
    2177 = true := rowsIn_of_cut chosen shape (List.Subset.trans (List.take_subset _ _)
    (List.drop_subset _ _)) row264_375

/-- The sum of the row 376 in the columns of the group 264 is a multiple of the stored row. -/
theorem rest264_376 : rowRest Common.factors RowFactors.factors params 264 chosenRows.row376 1835
    (Nat.add (Nat.add (Nat.add (Nat.add X264_376_0 X264_376_1) X264_376_2) X264_376_3) (Nat.add
    (Nat.add X264_376_4 X264_376_5) (Nat.add X264_376_6 X264_376_7))) (Nat.add (Nat.add (Nat.add
    (Nat.add Y264_376_0 Y264_376_1) Y264_376_2) Y264_376_3) (Nat.add (Nat.add Y264_376_4 Y264_376_5)
    (Nat.add Y264_376_6 Y264_376_7))) = true := by decide +kernel

/-- The row 376 in the columns of the group 264. -/
theorem row264_376 : rowsInCut Common.factors RowFactors.factors params 264 [chosenRows.row376] 1835
    = true := rowsInCut_of_partialSum (partialSum_node rfl (partialSum_node rfl (partialSum_node rfl
    (partialSum_node rfl part264_0.2.2.2.2.2.1 part264_1.2.2.2.2.2.2.1) part264_2.2.2.2.2.2.2.2.1)
    part264_3.2.2.2.2.2.1) (partialSum_node rfl (partialSum_node rfl part264_4.2.2.2.2.2.1
    part264_5.2.2.2.2.2.2.2.2.1) (partialSum_node rfl part264_6.2.2.2.2.2.2.2.1
    part264_7.2.2.2.2.2.1))) rest264_376

/-- The row 376 as a part of the list of the rows. -/
theorem rows264_2 : rowsIn Common.factors RowFactors.factors params 264 (((chosenRows.drop 1).drop
    1).take 1) 1835 = true := rowsIn_of_cut chosen shape (List.Subset.trans (List.take_subset _ _)
    (List.Subset.trans (List.drop_subset _ _) (List.drop_subset _ _))) row264_376

/-- The sum of the row 379 in the columns of the group 264 is a multiple of the stored row. -/
theorem rest264_379 : rowRest Common.factors RowFactors.factors params 264 chosenRows.row379 1671
    (Nat.add (Nat.add (Nat.add (Nat.add X264_379_0 X264_379_1) X264_379_2) X264_379_3) (Nat.add
    (Nat.add X264_379_4 X264_379_5) (Nat.add X264_379_6 X264_379_7))) (Nat.add (Nat.add (Nat.add
    (Nat.add Y264_379_0 Y264_379_1) Y264_379_2) Y264_379_3) (Nat.add (Nat.add Y264_379_4 Y264_379_5)
    (Nat.add Y264_379_6 Y264_379_7))) = true := by decide +kernel

/-- The row 379 in the columns of the group 264. -/
theorem row264_379 : rowsInCut Common.factors RowFactors.factors params 264 [chosenRows.row379] 1671
    = true := rowsInCut_of_partialSum (partialSum_node rfl (partialSum_node rfl (partialSum_node rfl
    (partialSum_node rfl part264_0.2.2.2.2.2.2.1 part264_1.2.2.2.2.2.2.2.1)
    part264_2.2.2.2.2.2.2.2.2.1) part264_3.2.2.2.2.2.2.1) (partialSum_node rfl (partialSum_node rfl
    part264_4.2.2.2.2.2.2.1 part264_5.2.2.2.2.2.2.2.2.2.1) (partialSum_node rfl
    part264_6.2.2.2.2.2.2.2.2.1 part264_7.2.2.2.2.2.2.1))) rest264_379

/-- The row 379 as a part of the list of the rows. -/
theorem rows264_3 : rowsIn Common.factors RowFactors.factors params 264 ((((chosenRows.drop 1).drop
    1).drop 1).take 1) 1671 = true := rowsIn_of_cut chosen shape (List.Subset.trans
    (List.take_subset _ _) (List.Subset.trans (List.drop_subset _ _) (List.Subset.trans
    (List.drop_subset _ _) (List.drop_subset _ _)))) row264_379

/-- The sum of the row 438 in the columns of the group 264 is a multiple of the stored row. -/
theorem rest264_438 : rowRest Common.factors RowFactors.factors params 264 chosenRows.row438 1768
    (Nat.add (Nat.add (Nat.add (Nat.add X264_438_0 X264_438_1) X264_438_2) X264_438_3) (Nat.add
    (Nat.add X264_438_4 X264_438_5) (Nat.add X264_438_6 X264_438_7))) (Nat.add (Nat.add (Nat.add
    (Nat.add Y264_438_0 Y264_438_1) Y264_438_2) Y264_438_3) (Nat.add (Nat.add Y264_438_4 Y264_438_5)
    (Nat.add Y264_438_6 Y264_438_7))) = true := by decide +kernel

/-- The row 438 in the columns of the group 264. -/
theorem row264_438 : rowsInCut Common.factors RowFactors.factors params 264 [chosenRows.row438] 1768
    = true := rowsInCut_of_partialSum (partialSum_node rfl (partialSum_node rfl (partialSum_node rfl
    (partialSum_node rfl part264_0.2.2.2.2.2.2.2 part264_1.2.2.2.2.2.2.2.2)
    part264_2.2.2.2.2.2.2.2.2.2) part264_3.2.2.2.2.2.2.2) (partialSum_node rfl (partialSum_node rfl
    part264_4.2.2.2.2.2.2.2 part264_5.2.2.2.2.2.2.2.2.2.2) (partialSum_node rfl
    part264_6.2.2.2.2.2.2.2.2.2 part264_7.2.2.2.2.2.2.2))) rest264_438

/-- The row 438 as a part of the list of the rows. -/
theorem rows264_4 : rowsIn Common.factors RowFactors.factors params 264 ((((chosenRows.drop 1).drop
    1).drop 1).drop 1) 1768 = true := rowsIn_of_cut chosen shape (List.Subset.trans
    (List.drop_subset _ _) (List.Subset.trans (List.drop_subset _ _) (List.Subset.trans
    (List.drop_subset _ _) (List.drop_subset _ _)))) row264_438

/-- The stored values and the rows in the columns of the group 264. -/
theorem group264 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 264 = true := chosenInGroup_of_parts (countIn_node rfl (countIn_node rfl
    (countIn_node rfl (countIn_node rfl (countIn_of_cut part264_0.1) (countIn_node rfl
    (countIn_of_cut part264_0.2.1) (countIn_node rfl (countIn_of_cut part264_0.2.2.1)
    (countIn_of_cut part264_1.1)))) (countIn_node rfl (countIn_of_cut part264_1.2.1) (countIn_node
    rfl (countIn_node rfl (countIn_of_cut part264_1.2.2.1) (countIn_node rfl (countIn_of_cut
    part264_1.2.2.2.1) (countIn_of_cut part264_2.1))) (countIn_of_cut part264_2.2.1))))
    (countIn_node rfl (countIn_node rfl (countIn_of_cut part264_2.2.2.1) (countIn_node rfl
    (countIn_of_cut part264_2.2.2.2.1) (countIn_node rfl (countIn_node rfl (countIn_of_cut
    part264_2.2.2.2.2.1) (countIn_of_cut part264_3.1)) (countIn_of_cut part264_3.2.1))))
    (countIn_of_cut part264_3.2.2.1))) (countIn_node rfl (countIn_node rfl (countIn_of_cut
    part264_4.1) (countIn_node rfl (countIn_node rfl (countIn_of_cut part264_4.2.1) (countIn_node
    rfl (countIn_node rfl (countIn_of_cut part264_4.2.2.1) (countIn_of_cut part264_5.1))
    (countIn_of_cut part264_5.2.1))) (countIn_of_cut part264_5.2.2.1))) (countIn_node rfl
    (countIn_node rfl (countIn_node rfl (countIn_of_cut part264_5.2.2.2.1) (countIn_node rfl
    (countIn_of_cut part264_5.2.2.2.2.1) (countIn_node rfl (countIn_node rfl (countIn_of_cut
    part264_5.2.2.2.2.2.1) (countIn_of_cut part264_6.1)) (countIn_of_cut part264_6.2.1))))
    (countIn_of_cut part264_6.2.2.1)) (countIn_node rfl (countIn_node rfl (countIn_node rfl
    (countIn_of_cut part264_6.2.2.2.1) (countIn_node rfl (countIn_of_cut part264_6.2.2.2.2.1)
    (countIn_of_cut part264_7.1))) (countIn_of_cut part264_7.2.1)) (countIn_of_cut
    part264_7.2.2.1))))) (rowsIn_append 1 rows264_0 (rowsIn_append 1 rows264_1 (rowsIn_append 1
    rows264_2 (rowsIn_append 1 rows264_3 rows264_4)))) (by decide +kernel)

/-- The sum of the row 0 in the columns of the group 265 is a multiple of the stored row. -/
theorem rest265_0 : rowRest Common.factors RowFactors.factors params 265 chosenRows.row0 1769
    (Nat.add (Nat.add (Nat.add (Nat.add X265_0_0 X265_0_1) X265_0_2) X265_0_3) (Nat.add (Nat.add
    X265_0_4 X265_0_5) (Nat.add X265_0_6 X265_0_7))) (Nat.add (Nat.add (Nat.add (Nat.add Y265_0_0
    Y265_0_1) Y265_0_2) Y265_0_3) (Nat.add (Nat.add Y265_0_4 Y265_0_5) (Nat.add Y265_0_6 Y265_0_7)))
    = true := by decide +kernel

/-- The row 0 in the columns of the group 265. -/
theorem row265_0 : rowsInCut Common.factors RowFactors.factors params 265 [chosenRows.row0] 1769 =
    true := rowsInCut_of_partialSum (partialSum_node rfl (partialSum_node rfl (partialSum_node rfl
    (partialSum_node rfl part265_0.2.2.2.1 part265_1.2.2.2.2.1) part265_2.2.2.2.2.2.1)
    part265_3.2.2.2.1) (partialSum_node rfl (partialSum_node rfl part265_4.2.2.2.1
    part265_5.2.2.2.2.2.2.1) (partialSum_node rfl part265_6.2.2.2.2.2.1 part265_7.2.2.2.1)))
    rest265_0

/-- The row 0 as a part of the list of the rows. -/
theorem rows265_0 : rowsIn Common.factors RowFactors.factors params 265 (chosenRows.take 1) 1769 =
    true := rowsIn_of_cut chosen shape (List.take_subset _ _) row265_0

/-- The sum of the row 375 in the columns of the group 265 is a multiple of the stored row. -/
theorem rest265_375 : rowRest Common.factors RowFactors.factors params 265 chosenRows.row375 2180
    (Nat.add (Nat.add (Nat.add (Nat.add X265_375_0 X265_375_1) X265_375_2) X265_375_3) (Nat.add
    (Nat.add X265_375_4 X265_375_5) (Nat.add X265_375_6 X265_375_7))) (Nat.add (Nat.add (Nat.add
    (Nat.add Y265_375_0 Y265_375_1) Y265_375_2) Y265_375_3) (Nat.add (Nat.add Y265_375_4 Y265_375_5)
    (Nat.add Y265_375_6 Y265_375_7))) = true := rowRest_of_large (by decide +kernel)

/-- The row 375 in the columns of the group 265. -/
theorem row265_375 : rowsInCut Common.factors RowFactors.factors params 265 [chosenRows.row375] 2180
    = true := rowsInCut_of_partialSum (partialSum_node rfl (partialSum_node rfl (partialSum_node rfl
    (partialSum_node rfl part265_0.2.2.2.2.1 part265_1.2.2.2.2.2.1) part265_2.2.2.2.2.2.2.1)
    part265_3.2.2.2.2.1) (partialSum_node rfl (partialSum_node rfl part265_4.2.2.2.2.1
    part265_5.2.2.2.2.2.2.2.1) (partialSum_node rfl part265_6.2.2.2.2.2.2.1 part265_7.2.2.2.2.1)))
    rest265_375

/-- The row 375 as a part of the list of the rows. -/
theorem rows265_1 : rowsIn Common.factors RowFactors.factors params 265 ((chosenRows.drop 1).take 1)
    2180 = true := rowsIn_of_cut chosen shape (List.Subset.trans (List.take_subset _ _)
    (List.drop_subset _ _)) row265_375

/-- The sum of the row 376 in the columns of the group 265 is a multiple of the stored row. -/
theorem rest265_376 : rowRest Common.factors RowFactors.factors params 265 chosenRows.row376 1837
    (Nat.add (Nat.add (Nat.add (Nat.add X265_376_0 X265_376_1) X265_376_2) X265_376_3) (Nat.add
    (Nat.add X265_376_4 X265_376_5) (Nat.add X265_376_6 X265_376_7))) (Nat.add (Nat.add (Nat.add
    (Nat.add Y265_376_0 Y265_376_1) Y265_376_2) Y265_376_3) (Nat.add (Nat.add Y265_376_4 Y265_376_5)
    (Nat.add Y265_376_6 Y265_376_7))) = true := by decide +kernel

/-- The row 376 in the columns of the group 265. -/
theorem row265_376 : rowsInCut Common.factors RowFactors.factors params 265 [chosenRows.row376] 1837
    = true := rowsInCut_of_partialSum (partialSum_node rfl (partialSum_node rfl (partialSum_node rfl
    (partialSum_node rfl part265_0.2.2.2.2.2.1 part265_1.2.2.2.2.2.2.1) part265_2.2.2.2.2.2.2.2.1)
    part265_3.2.2.2.2.2.1) (partialSum_node rfl (partialSum_node rfl part265_4.2.2.2.2.2.1
    part265_5.2.2.2.2.2.2.2.2.1) (partialSum_node rfl part265_6.2.2.2.2.2.2.2.1
    part265_7.2.2.2.2.2.1))) rest265_376

/-- The row 376 as a part of the list of the rows. -/
theorem rows265_2 : rowsIn Common.factors RowFactors.factors params 265 (((chosenRows.drop 1).drop
    1).take 1) 1837 = true := rowsIn_of_cut chosen shape (List.Subset.trans (List.take_subset _ _)
    (List.Subset.trans (List.drop_subset _ _) (List.drop_subset _ _))) row265_376

/-- The sum of the row 379 in the columns of the group 265 is a multiple of the stored row. -/
theorem rest265_379 : rowRest Common.factors RowFactors.factors params 265 chosenRows.row379 1671
    (Nat.add (Nat.add (Nat.add (Nat.add X265_379_0 X265_379_1) X265_379_2) X265_379_3) (Nat.add
    (Nat.add X265_379_4 X265_379_5) (Nat.add X265_379_6 X265_379_7))) (Nat.add (Nat.add (Nat.add
    (Nat.add Y265_379_0 Y265_379_1) Y265_379_2) Y265_379_3) (Nat.add (Nat.add Y265_379_4 Y265_379_5)
    (Nat.add Y265_379_6 Y265_379_7))) = true := by decide +kernel

/-- The row 379 in the columns of the group 265. -/
theorem row265_379 : rowsInCut Common.factors RowFactors.factors params 265 [chosenRows.row379] 1671
    = true := rowsInCut_of_partialSum (partialSum_node rfl (partialSum_node rfl (partialSum_node rfl
    (partialSum_node rfl part265_0.2.2.2.2.2.2.1 part265_1.2.2.2.2.2.2.2.1)
    part265_2.2.2.2.2.2.2.2.2.1) part265_3.2.2.2.2.2.2.1) (partialSum_node rfl (partialSum_node rfl
    part265_4.2.2.2.2.2.2.1 part265_5.2.2.2.2.2.2.2.2.2.1) (partialSum_node rfl
    part265_6.2.2.2.2.2.2.2.2.1 part265_7.2.2.2.2.2.2.1))) rest265_379

/-- The row 379 as a part of the list of the rows. -/
theorem rows265_3 : rowsIn Common.factors RowFactors.factors params 265 ((((chosenRows.drop 1).drop
    1).drop 1).take 1) 1671 = true := rowsIn_of_cut chosen shape (List.Subset.trans
    (List.take_subset _ _) (List.Subset.trans (List.drop_subset _ _) (List.Subset.trans
    (List.drop_subset _ _) (List.drop_subset _ _)))) row265_379

/-- The sum of the row 438 in the columns of the group 265 is a multiple of the stored row. -/
theorem rest265_438 : rowRest Common.factors RowFactors.factors params 265 chosenRows.row438 1770
    (Nat.add (Nat.add (Nat.add (Nat.add X265_438_0 X265_438_1) X265_438_2) X265_438_3) (Nat.add
    (Nat.add X265_438_4 X265_438_5) (Nat.add X265_438_6 X265_438_7))) (Nat.add (Nat.add (Nat.add
    (Nat.add Y265_438_0 Y265_438_1) Y265_438_2) Y265_438_3) (Nat.add (Nat.add Y265_438_4 Y265_438_5)
    (Nat.add Y265_438_6 Y265_438_7))) = true := by decide +kernel

/-- The row 438 in the columns of the group 265. -/
theorem row265_438 : rowsInCut Common.factors RowFactors.factors params 265 [chosenRows.row438] 1770
    = true := rowsInCut_of_partialSum (partialSum_node rfl (partialSum_node rfl (partialSum_node rfl
    (partialSum_node rfl part265_0.2.2.2.2.2.2.2 part265_1.2.2.2.2.2.2.2.2)
    part265_2.2.2.2.2.2.2.2.2.2) part265_3.2.2.2.2.2.2.2) (partialSum_node rfl (partialSum_node rfl
    part265_4.2.2.2.2.2.2.2 part265_5.2.2.2.2.2.2.2.2.2.2) (partialSum_node rfl
    part265_6.2.2.2.2.2.2.2.2.2 part265_7.2.2.2.2.2.2.2))) rest265_438

/-- The row 438 as a part of the list of the rows. -/
theorem rows265_4 : rowsIn Common.factors RowFactors.factors params 265 ((((chosenRows.drop 1).drop
    1).drop 1).drop 1) 1770 = true := rowsIn_of_cut chosen shape (List.Subset.trans
    (List.drop_subset _ _) (List.Subset.trans (List.drop_subset _ _) (List.Subset.trans
    (List.drop_subset _ _) (List.drop_subset _ _)))) row265_438

/-- The stored values and the rows in the columns of the group 265. -/
theorem group265 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 265 = true := chosenInGroup_of_parts (countIn_node rfl (countIn_node rfl
    (countIn_node rfl (countIn_node rfl (countIn_of_cut part265_0.1) (countIn_node rfl
    (countIn_of_cut part265_0.2.1) (countIn_node rfl (countIn_of_cut part265_0.2.2.1)
    (countIn_of_cut part265_1.1)))) (countIn_node rfl (countIn_of_cut part265_1.2.1) (countIn_node
    rfl (countIn_node rfl (countIn_of_cut part265_1.2.2.1) (countIn_node rfl (countIn_of_cut
    part265_1.2.2.2.1) (countIn_of_cut part265_2.1))) (countIn_of_cut part265_2.2.1))))
    (countIn_node rfl (countIn_node rfl (countIn_of_cut part265_2.2.2.1) (countIn_node rfl
    (countIn_of_cut part265_2.2.2.2.1) (countIn_node rfl (countIn_node rfl (countIn_of_cut
    part265_2.2.2.2.2.1) (countIn_of_cut part265_3.1)) (countIn_of_cut part265_3.2.1))))
    (countIn_of_cut part265_3.2.2.1))) (countIn_node rfl (countIn_node rfl (countIn_of_cut
    part265_4.1) (countIn_node rfl (countIn_node rfl (countIn_of_cut part265_4.2.1) (countIn_node
    rfl (countIn_node rfl (countIn_of_cut part265_4.2.2.1) (countIn_of_cut part265_5.1))
    (countIn_of_cut part265_5.2.1))) (countIn_of_cut part265_5.2.2.1))) (countIn_node rfl
    (countIn_node rfl (countIn_node rfl (countIn_of_cut part265_5.2.2.2.1) (countIn_node rfl
    (countIn_of_cut part265_5.2.2.2.2.1) (countIn_node rfl (countIn_node rfl (countIn_of_cut
    part265_5.2.2.2.2.2.1) (countIn_of_cut part265_6.1)) (countIn_of_cut part265_6.2.1))))
    (countIn_of_cut part265_6.2.2.1)) (countIn_node rfl (countIn_node rfl (countIn_node rfl
    (countIn_of_cut part265_6.2.2.2.1) (countIn_node rfl (countIn_of_cut part265_6.2.2.2.2.1)
    (countIn_of_cut part265_7.1))) (countIn_of_cut part265_7.2.1)) (countIn_of_cut
    part265_7.2.2.1))))) (rowsIn_append 1 rows265_0 (rowsIn_append 1 rows265_1 (rowsIn_append 1
    rows265_2 (rowsIn_append 1 rows265_3 rows265_4)))) (by decide +kernel)

/-- The sum of the row 0 in the columns of the group 266 is a multiple of the stored row. -/
theorem rest266_0 : rowRest Common.factors RowFactors.factors params 266 chosenRows.row0 1769
    (Nat.add (Nat.add (Nat.add (Nat.add X266_0_0 X266_0_1) X266_0_2) X266_0_3) (Nat.add (Nat.add
    X266_0_4 X266_0_5) (Nat.add X266_0_6 X266_0_7))) (Nat.add (Nat.add (Nat.add (Nat.add Y266_0_0
    Y266_0_1) Y266_0_2) Y266_0_3) (Nat.add (Nat.add Y266_0_4 Y266_0_5) (Nat.add Y266_0_6 Y266_0_7)))
    = true := by decide +kernel

/-- The row 0 in the columns of the group 266. -/
theorem row266_0 : rowsInCut Common.factors RowFactors.factors params 266 [chosenRows.row0] 1769 =
    true := rowsInCut_of_partialSum (partialSum_node rfl (partialSum_node rfl (partialSum_node rfl
    (partialSum_node rfl part266_0.2.2.2.1 part266_1.2.2.2.2.1) part266_2.2.2.2.2.2.1)
    part266_3.2.2.2.1) (partialSum_node rfl (partialSum_node rfl part266_4.2.2.2.1
    part266_5.2.2.2.2.2.2.1) (partialSum_node rfl part266_6.2.2.2.2.2.1 part266_7.2.2.2.1)))
    rest266_0

/-- The row 0 as a part of the list of the rows. -/
theorem rows266_0 : rowsIn Common.factors RowFactors.factors params 266 (chosenRows.take 1) 1769 =
    true := rowsIn_of_cut chosen shape (List.take_subset _ _) row266_0

/-- The sum of the row 375 in the columns of the group 266 is a multiple of the stored row. -/
theorem rest266_375 : rowRest Common.factors RowFactors.factors params 266 chosenRows.row375 2180
    (Nat.add (Nat.add (Nat.add (Nat.add X266_375_0 X266_375_1) X266_375_2) X266_375_3) (Nat.add
    (Nat.add X266_375_4 X266_375_5) (Nat.add X266_375_6 X266_375_7))) (Nat.add (Nat.add (Nat.add
    (Nat.add Y266_375_0 Y266_375_1) Y266_375_2) Y266_375_3) (Nat.add (Nat.add Y266_375_4 Y266_375_5)
    (Nat.add Y266_375_6 Y266_375_7))) = true := rowRest_of_large (by decide +kernel)

/-- The row 375 in the columns of the group 266. -/
theorem row266_375 : rowsInCut Common.factors RowFactors.factors params 266 [chosenRows.row375] 2180
    = true := rowsInCut_of_partialSum (partialSum_node rfl (partialSum_node rfl (partialSum_node rfl
    (partialSum_node rfl part266_0.2.2.2.2.1 part266_1.2.2.2.2.2.1) part266_2.2.2.2.2.2.2.1)
    part266_3.2.2.2.2.1) (partialSum_node rfl (partialSum_node rfl part266_4.2.2.2.2.1
    part266_5.2.2.2.2.2.2.2.1) (partialSum_node rfl part266_6.2.2.2.2.2.2.1 part266_7.2.2.2.2.1)))
    rest266_375

/-- The row 375 as a part of the list of the rows. -/
theorem rows266_1 : rowsIn Common.factors RowFactors.factors params 266 ((chosenRows.drop 1).take 1)
    2180 = true := rowsIn_of_cut chosen shape (List.Subset.trans (List.take_subset _ _)
    (List.drop_subset _ _)) row266_375

/-- The sum of the row 376 in the columns of the group 266 is a multiple of the stored row. -/
theorem rest266_376 : rowRest Common.factors RowFactors.factors params 266 chosenRows.row376 1837
    (Nat.add (Nat.add (Nat.add (Nat.add X266_376_0 X266_376_1) X266_376_2) X266_376_3) (Nat.add
    (Nat.add X266_376_4 X266_376_5) (Nat.add X266_376_6 X266_376_7))) (Nat.add (Nat.add (Nat.add
    (Nat.add Y266_376_0 Y266_376_1) Y266_376_2) Y266_376_3) (Nat.add (Nat.add Y266_376_4 Y266_376_5)
    (Nat.add Y266_376_6 Y266_376_7))) = true := by decide +kernel

/-- The row 376 in the columns of the group 266. -/
theorem row266_376 : rowsInCut Common.factors RowFactors.factors params 266 [chosenRows.row376] 1837
    = true := rowsInCut_of_partialSum (partialSum_node rfl (partialSum_node rfl (partialSum_node rfl
    (partialSum_node rfl part266_0.2.2.2.2.2.1 part266_1.2.2.2.2.2.2.1) part266_2.2.2.2.2.2.2.2.1)
    part266_3.2.2.2.2.2.1) (partialSum_node rfl (partialSum_node rfl part266_4.2.2.2.2.2.1
    part266_5.2.2.2.2.2.2.2.2.1) (partialSum_node rfl part266_6.2.2.2.2.2.2.2.1
    part266_7.2.2.2.2.2.1))) rest266_376

/-- The row 376 as a part of the list of the rows. -/
theorem rows266_2 : rowsIn Common.factors RowFactors.factors params 266 (((chosenRows.drop 1).drop
    1).take 1) 1837 = true := rowsIn_of_cut chosen shape (List.Subset.trans (List.take_subset _ _)
    (List.Subset.trans (List.drop_subset _ _) (List.drop_subset _ _))) row266_376

/-- The sum of the row 379 in the columns of the group 266 is a multiple of the stored row. -/
theorem rest266_379 : rowRest Common.factors RowFactors.factors params 266 chosenRows.row379 1671
    (Nat.add (Nat.add (Nat.add (Nat.add X266_379_0 X266_379_1) X266_379_2) X266_379_3) (Nat.add
    (Nat.add X266_379_4 X266_379_5) (Nat.add X266_379_6 X266_379_7))) (Nat.add (Nat.add (Nat.add
    (Nat.add Y266_379_0 Y266_379_1) Y266_379_2) Y266_379_3) (Nat.add (Nat.add Y266_379_4 Y266_379_5)
    (Nat.add Y266_379_6 Y266_379_7))) = true := by decide +kernel

/-- The row 379 in the columns of the group 266. -/
theorem row266_379 : rowsInCut Common.factors RowFactors.factors params 266 [chosenRows.row379] 1671
    = true := rowsInCut_of_partialSum (partialSum_node rfl (partialSum_node rfl (partialSum_node rfl
    (partialSum_node rfl part266_0.2.2.2.2.2.2.1 part266_1.2.2.2.2.2.2.2.1)
    part266_2.2.2.2.2.2.2.2.2.1) part266_3.2.2.2.2.2.2.1) (partialSum_node rfl (partialSum_node rfl
    part266_4.2.2.2.2.2.2.1 part266_5.2.2.2.2.2.2.2.2.2.1) (partialSum_node rfl
    part266_6.2.2.2.2.2.2.2.2.1 part266_7.2.2.2.2.2.2.1))) rest266_379

/-- The row 379 as a part of the list of the rows. -/
theorem rows266_3 : rowsIn Common.factors RowFactors.factors params 266 ((((chosenRows.drop 1).drop
    1).drop 1).take 1) 1671 = true := rowsIn_of_cut chosen shape (List.Subset.trans
    (List.take_subset _ _) (List.Subset.trans (List.drop_subset _ _) (List.Subset.trans
    (List.drop_subset _ _) (List.drop_subset _ _)))) row266_379

/-- The sum of the row 438 in the columns of the group 266 is a multiple of the stored row. -/
theorem rest266_438 : rowRest Common.factors RowFactors.factors params 266 chosenRows.row438 1770
    (Nat.add (Nat.add (Nat.add (Nat.add X266_438_0 X266_438_1) X266_438_2) X266_438_3) (Nat.add
    (Nat.add X266_438_4 X266_438_5) (Nat.add X266_438_6 X266_438_7))) (Nat.add (Nat.add (Nat.add
    (Nat.add Y266_438_0 Y266_438_1) Y266_438_2) Y266_438_3) (Nat.add (Nat.add Y266_438_4 Y266_438_5)
    (Nat.add Y266_438_6 Y266_438_7))) = true := by decide +kernel

/-- The row 438 in the columns of the group 266. -/
theorem row266_438 : rowsInCut Common.factors RowFactors.factors params 266 [chosenRows.row438] 1770
    = true := rowsInCut_of_partialSum (partialSum_node rfl (partialSum_node rfl (partialSum_node rfl
    (partialSum_node rfl part266_0.2.2.2.2.2.2.2 part266_1.2.2.2.2.2.2.2.2)
    part266_2.2.2.2.2.2.2.2.2.2) part266_3.2.2.2.2.2.2.2) (partialSum_node rfl (partialSum_node rfl
    part266_4.2.2.2.2.2.2.2 part266_5.2.2.2.2.2.2.2.2.2.2) (partialSum_node rfl
    part266_6.2.2.2.2.2.2.2.2.2 part266_7.2.2.2.2.2.2.2))) rest266_438

/-- The row 438 as a part of the list of the rows. -/
theorem rows266_4 : rowsIn Common.factors RowFactors.factors params 266 ((((chosenRows.drop 1).drop
    1).drop 1).drop 1) 1770 = true := rowsIn_of_cut chosen shape (List.Subset.trans
    (List.drop_subset _ _) (List.Subset.trans (List.drop_subset _ _) (List.Subset.trans
    (List.drop_subset _ _) (List.drop_subset _ _)))) row266_438

/-- The stored values and the rows in the columns of the group 266. -/
theorem group266 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 266 = true := chosenInGroup_of_parts (countIn_node rfl (countIn_node rfl
    (countIn_node rfl (countIn_node rfl (countIn_of_cut part266_0.1) (countIn_node rfl
    (countIn_of_cut part266_0.2.1) (countIn_node rfl (countIn_of_cut part266_0.2.2.1)
    (countIn_of_cut part266_1.1)))) (countIn_node rfl (countIn_of_cut part266_1.2.1) (countIn_node
    rfl (countIn_node rfl (countIn_of_cut part266_1.2.2.1) (countIn_node rfl (countIn_of_cut
    part266_1.2.2.2.1) (countIn_of_cut part266_2.1))) (countIn_of_cut part266_2.2.1))))
    (countIn_node rfl (countIn_node rfl (countIn_of_cut part266_2.2.2.1) (countIn_node rfl
    (countIn_of_cut part266_2.2.2.2.1) (countIn_node rfl (countIn_node rfl (countIn_of_cut
    part266_2.2.2.2.2.1) (countIn_of_cut part266_3.1)) (countIn_of_cut part266_3.2.1))))
    (countIn_of_cut part266_3.2.2.1))) (countIn_node rfl (countIn_node rfl (countIn_of_cut
    part266_4.1) (countIn_node rfl (countIn_node rfl (countIn_of_cut part266_4.2.1) (countIn_node
    rfl (countIn_node rfl (countIn_of_cut part266_4.2.2.1) (countIn_of_cut part266_5.1))
    (countIn_of_cut part266_5.2.1))) (countIn_of_cut part266_5.2.2.1))) (countIn_node rfl
    (countIn_node rfl (countIn_node rfl (countIn_of_cut part266_5.2.2.2.1) (countIn_node rfl
    (countIn_of_cut part266_5.2.2.2.2.1) (countIn_node rfl (countIn_node rfl (countIn_of_cut
    part266_5.2.2.2.2.2.1) (countIn_of_cut part266_6.1)) (countIn_of_cut part266_6.2.1))))
    (countIn_of_cut part266_6.2.2.1)) (countIn_node rfl (countIn_node rfl (countIn_node rfl
    (countIn_of_cut part266_6.2.2.2.1) (countIn_node rfl (countIn_of_cut part266_6.2.2.2.2.1)
    (countIn_of_cut part266_7.1))) (countIn_of_cut part266_7.2.1)) (countIn_of_cut
    part266_7.2.2.1))))) (rowsIn_append 1 rows266_0 (rowsIn_append 1 rows266_1 (rowsIn_append 1
    rows266_2 (rowsIn_append 1 rows266_3 rows266_4)))) (by decide +kernel)

end QED.FourLoop.GroupV.SetThree.Path.Rows08

end
