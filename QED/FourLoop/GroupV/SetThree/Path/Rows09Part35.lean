/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SetThree.Path.Rows09Part0
public import QED.FourLoop.GroupV.SetThree.Path.Rows09Part5
public import QED.FourLoop.GroupV.SetThree.Path.Rows09Part6
public import QED.FourLoop.GroupV.SetThree.Path.Rows09Part7
public import QED.FourLoop.GroupV.SetThree.Path.Rows09Part8
public import QED.FourLoop.GroupV.SetThree.Path.Rows09Part9
public import QED.FourLoop.GroupV.SetThree.Path.Rows09Part10
public import QED.FourLoop.GroupV.SetThree.Path.Rows09Part11
public import QED.FourLoop.GroupV.SetThree.Path.Rows09Part14
public import QED.FourLoop.GroupV.SetThree.Path.Rows09Part15
public import QED.FourLoop.GroupV.SetThree.Path.Rows09Part16
public import QED.FourLoop.GroupV.SetThree.Path.Rows09Part17
public import QED.FourLoop.GroupV.SetThree.Path.Rows09Part18
public import QED.FourLoop.GroupV.SetThree.Path.Rows09Part19
public import QED.FourLoop.GroupV.SetThree.Path.Rows09Part20
public import QED.FourLoop.GroupV.SetThree.Path.Rows09Part21
public import QED.FourLoop.GroupV.SetThree.Path.Rows09Part22
public import QED.FourLoop.GroupV.SetThree.Path.Rows09Part23
public import QED.FourLoop.GroupV.SetThree.Path.Rows09Part24
public import QED.FourLoop.GroupV.SetThree.Path.Rows09Part25
public import QED.FourLoop.GroupV.SetThree.Path.Rows09Part26
public import QED.FourLoop.GroupV.SetThree.Path.Rows09Part27
public import QED.FourLoop.GroupV.SetThree.Path.Rows09Part28
public import QED.FourLoop.GroupV.SetThree.Path.Rows09Part29
public import QED.FourLoop.GroupV.SetThree.Path.Rows09Part30
public import QED.FourLoop.GroupV.SetThree.Path.Rows09Part31
public import QED.FourLoop.GroupV.SetThree.Path.Rows09Part32
public import QED.FourLoop.GroupV.SetThree.Path.Rows09Part33
public import QED.FourLoop.GroupV.SetThree.Path.Rows09Part34
public import QED.FourLoop.GroupV.Path.PartialSums

/-!
# Inserted values in rows of the path of set 3: the divided groups

The parts of these groups of columns lie in several files. Here the stored sums of the parts are
added: in each group the sum of the coefficients times the values of the labels is a multiple of
the stored row, for the row 360. The names of the tests are explained in `InsertedRows.lean`.
-/

@[expose] public section

open QED.Algebra.RatCert.Replay QED.FourLoop.GroupV.Path

namespace QED.FourLoop.GroupV.SetThree.Path.Rows09

-- one theorem after the other: each gives its memory back before the next one starts
set_option Elab.async false

/-- The sum of the row 360 in the columns of the group 32 is a multiple of the stored row. -/
theorem rest32_360 : rowRest Common.factors RowFactors.factors params 32 chosenRows.row360 2748
    (Nat.add X32_360_0 X32_360_1) (Nat.add Y32_360_0 Y32_360_1) = true := by decide +kernel

/-- The row 360 in the columns of the group 32. -/
theorem row32_360 : rowsInCut Common.factors RowFactors.factors params 32 [chosenRows.row360] 2748 =
    true := rowsInCut_of_partialSum (partialSum_node rfl part32_0.2.2 part32_1.2.2.2.2.2) rest32_360

/-- The row 360 as a part of the list of the rows. -/
theorem rows32_0 : rowsIn Common.factors RowFactors.factors params 32 chosenRows 2748 = true :=
    rowsIn_of_cut chosen shape (List.Subset.refl _) row32_360

/-- The stored values and the rows in the columns of the group 32. -/
theorem group32 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 32 = true := chosenInGroup_of_parts (countIn_node rfl (countIn_of_cut
    part32_0.1) (countIn_node rfl (countIn_node rfl (countIn_node rfl (countIn_node rfl
    (countIn_node rfl (countIn_of_cut part32_0.2.1) (countIn_of_cut part32_1.1)) (countIn_of_cut
    part32_1.2.1)) (countIn_of_cut part32_1.2.2.1)) (countIn_of_cut part32_1.2.2.2.1))
    (countIn_of_cut part32_1.2.2.2.2.1))) rows32_0 (by decide +kernel)

/-- The sum of the row 360 in the columns of the group 37 is a multiple of the stored row. -/
theorem rest37_360 : rowRest Common.factors RowFactors.factors params 37 chosenRows.row360 3857
    (Nat.add (Nat.add X37_360_0 X37_360_1) (Nat.add X37_360_2 X37_360_3)) (Nat.add (Nat.add
    Y37_360_0 Y37_360_1) (Nat.add Y37_360_2 Y37_360_3)) = true := by decide +kernel

/-- The row 360 in the columns of the group 37. -/
theorem row37_360 : rowsInCut Common.factors RowFactors.factors params 37 [chosenRows.row360] 3857 =
    true := rowsInCut_of_partialSum (partialSum_node rfl (partialSum_node rfl part37_0.2.2.2.2.2
    part37_1.2.2.2.2.2.2) (partialSum_node rfl part37_2.2.2.2.2.2.2.2.2.2 part37_3.2.2.2))
    rest37_360

/-- The row 360 as a part of the list of the rows. -/
theorem rows37_0 : rowsIn Common.factors RowFactors.factors params 37 chosenRows 3857 = true :=
    rowsIn_of_cut chosen shape (List.Subset.refl _) row37_360

/-- The stored values and the rows in the columns of the group 37. -/
theorem group37 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 37 = true := chosenInGroup_of_parts (countIn_node rfl (countIn_node rfl
    (countIn_of_cut part37_0.1) (countIn_node rfl (countIn_node rfl (countIn_of_cut part37_0.2.1)
    (countIn_node rfl (countIn_of_cut part37_0.2.2.1) (countIn_node rfl (countIn_node rfl
    (countIn_of_cut part37_0.2.2.2.1) (countIn_node rfl (countIn_of_cut part37_0.2.2.2.2.1)
    (countIn_of_cut part37_1.1))) (countIn_of_cut part37_1.2.1)))) (countIn_of_cut part37_1.2.2.1)))
    (countIn_node rfl (countIn_node rfl (countIn_node rfl (countIn_node rfl (countIn_node rfl
    (countIn_node rfl (countIn_of_cut part37_1.2.2.2.1) (countIn_node rfl (countIn_of_cut
    part37_1.2.2.2.2.1) (countIn_node rfl (countIn_of_cut part37_1.2.2.2.2.2.1) (countIn_of_cut
    part37_2.1)))) (countIn_of_cut part37_2.2.1)) (countIn_of_cut part37_2.2.2.1)) (countIn_of_cut
    part37_2.2.2.2.1)) (countIn_of_cut part37_2.2.2.2.2.1)) (countIn_node rfl (countIn_node rfl
    (countIn_node rfl (countIn_of_cut part37_2.2.2.2.2.2.1) (countIn_node rfl (countIn_of_cut
    part37_2.2.2.2.2.2.2.1) (countIn_node rfl (countIn_of_cut part37_2.2.2.2.2.2.2.2.1)
    (countIn_node rfl (countIn_of_cut part37_2.2.2.2.2.2.2.2.2.1) (countIn_of_cut part37_3.1)))))
    (countIn_of_cut part37_3.2.1)) (countIn_of_cut part37_3.2.2.1)))) rows37_0 (by decide +kernel)

/-- The sum of the row 360 in the columns of the group 46 is a multiple of the stored row. -/
theorem rest46_360 : rowRest Common.factors RowFactors.factors params 46 chosenRows.row360 3351
    (Nat.add (Nat.add X46_360_0 X46_360_1) (Nat.add (Nat.add X46_360_2 X46_360_3) X46_360_4))
    (Nat.add (Nat.add Y46_360_0 Y46_360_1) (Nat.add (Nat.add Y46_360_2 Y46_360_3) Y46_360_4)) = true
    := by decide +kernel

/-- The row 360 in the columns of the group 46. -/
theorem row46_360 : rowsInCut Common.factors RowFactors.factors params 46 [chosenRows.row360] 3351 =
    true := rowsInCut_of_partialSum (partialSum_node rfl (partialSum_node rfl part46_0.2.2.2.2
    part46_1.2.2.2.2.2.2) (partialSum_node rfl (partialSum_node rfl part46_2.2.2.2.2.2.2.2
    part46_3.2.2.2.2.2.2.2) part46_4.2.2.2)) rest46_360

/-- The row 360 as a part of the list of the rows. -/
theorem rows46_0 : rowsIn Common.factors RowFactors.factors params 46 chosenRows 3351 = true :=
    rowsIn_of_cut chosen shape (List.Subset.refl _) row46_360

/-- The stored values and the rows in the columns of the group 46. -/
theorem group46 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 46 = true := chosenInGroup_of_parts (countIn_node rfl (countIn_node rfl
    (countIn_of_cut part46_0.1) (countIn_node rfl (countIn_node rfl (countIn_of_cut part46_0.2.1)
    (countIn_node rfl (countIn_of_cut part46_0.2.2.1) (countIn_node rfl (countIn_node rfl
    (countIn_of_cut part46_0.2.2.2.1) (countIn_of_cut part46_1.1)) (countIn_of_cut part46_1.2.1))))
    (countIn_of_cut part46_1.2.2.1))) (countIn_node rfl (countIn_node rfl (countIn_node rfl
    (countIn_node rfl (countIn_node rfl (countIn_node rfl (countIn_of_cut part46_1.2.2.2.1)
    (countIn_node rfl (countIn_of_cut part46_1.2.2.2.2.1) (countIn_node rfl (countIn_of_cut
    part46_1.2.2.2.2.2.1) (countIn_of_cut part46_2.1)))) (countIn_of_cut part46_2.2.1))
    (countIn_of_cut part46_2.2.2.1)) (countIn_of_cut part46_2.2.2.2.1)) (countIn_node rfl
    (countIn_node rfl (countIn_of_cut part46_2.2.2.2.2.1) (countIn_node rfl (countIn_node rfl
    (countIn_of_cut part46_2.2.2.2.2.2.1) (countIn_node rfl (countIn_of_cut part46_2.2.2.2.2.2.2.1)
    (countIn_of_cut part46_3.1))) (countIn_of_cut part46_3.2.1))) (countIn_of_cut part46_3.2.2.1)))
    (countIn_node rfl (countIn_node rfl (countIn_node rfl (countIn_of_cut part46_3.2.2.2.1)
    (countIn_node rfl (countIn_of_cut part46_3.2.2.2.2.1) (countIn_node rfl (countIn_of_cut
    part46_3.2.2.2.2.2.1) (countIn_node rfl (countIn_of_cut part46_3.2.2.2.2.2.2.1) (countIn_of_cut
    part46_4.1))))) (countIn_of_cut part46_4.2.1)) (countIn_of_cut part46_4.2.2.1)))) rows46_0 (by
    decide +kernel)

/-- The sum of the row 360 in the columns of the group 56 is a multiple of the stored row. -/
theorem rest56_360 : rowRest Common.factors RowFactors.factors params 56 chosenRows.row360 1277
    (Nat.add X56_360_0 X56_360_1) (Nat.add Y56_360_0 Y56_360_1) = true := by decide +kernel

/-- The row 360 in the columns of the group 56. -/
theorem row56_360 : rowsInCut Common.factors RowFactors.factors params 56 [chosenRows.row360] 1277 =
    true := rowsInCut_of_partialSum (partialSum_node rfl part56_0.2.2 part56_1.2.2.2.2.2) rest56_360

/-- The row 360 as a part of the list of the rows. -/
theorem rows56_0 : rowsIn Common.factors RowFactors.factors params 56 chosenRows 1277 = true :=
    rowsIn_of_cut chosen shape (List.Subset.refl _) row56_360

/-- The stored values and the rows in the columns of the group 56. -/
theorem group56 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 56 = true := chosenInGroup_of_parts (countIn_node rfl (countIn_of_cut
    part56_0.1) (countIn_node rfl (countIn_node rfl (countIn_node rfl (countIn_node rfl
    (countIn_node rfl (countIn_of_cut part56_0.2.1) (countIn_of_cut part56_1.1)) (countIn_of_cut
    part56_1.2.1)) (countIn_of_cut part56_1.2.2.1)) (countIn_of_cut part56_1.2.2.2.1))
    (countIn_of_cut part56_1.2.2.2.2.1))) rows56_0 (by decide +kernel)

/-- The sum of the row 360 in the columns of the group 61 is a multiple of the stored row. -/
theorem rest61_360 : rowRest Common.factors RowFactors.factors params 61 chosenRows.row360 4646
    (Nat.add (Nat.add (Nat.add X61_360_0 X61_360_1) X61_360_2) (Nat.add (Nat.add X61_360_3
    X61_360_4) (Nat.add X61_360_5 X61_360_6))) (Nat.add (Nat.add (Nat.add Y61_360_0 Y61_360_1)
    Y61_360_2) (Nat.add (Nat.add Y61_360_3 Y61_360_4) (Nat.add Y61_360_5 Y61_360_6))) = true := by
    decide +kernel

/-- The row 360 in the columns of the group 61. -/
theorem row61_360 : rowsInCut Common.factors RowFactors.factors params 61 [chosenRows.row360] 4646 =
    true := rowsInCut_of_partialSum (partialSum_node rfl (partialSum_node rfl (partialSum_node rfl
    part61_0.2.2.2 part61_1.2.2.2.2.2.2.2.2) part61_2.2.2.2.2) (partialSum_node rfl (partialSum_node
    rfl part61_3.2.2.2.2.2.2 part61_4.2.2.2.2.2.2.2) (partialSum_node rfl part61_5.2.2.2.2.2.2
    part61_6.2.2.2))) rest61_360

/-- The row 360 as a part of the list of the rows. -/
theorem rows61_0 : rowsIn Common.factors RowFactors.factors params 61 chosenRows 4646 = true :=
    rowsIn_of_cut chosen shape (List.Subset.refl _) row61_360

/-- The stored values and the rows in the columns of the group 61. -/
theorem group61 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 61 = true := chosenInGroup_of_parts (countIn_node rfl (countIn_node rfl
    (countIn_node rfl (countIn_of_cut part61_0.1) (countIn_node rfl (countIn_of_cut part61_0.2.1)
    (countIn_node rfl (countIn_node rfl (countIn_node rfl (countIn_node rfl (countIn_of_cut
    part61_0.2.2.1) (countIn_of_cut part61_1.1)) (countIn_of_cut part61_1.2.1)) (countIn_of_cut
    part61_1.2.2.1)) (countIn_of_cut part61_1.2.2.2.1)))) (countIn_node rfl (countIn_node rfl
    (countIn_of_cut part61_1.2.2.2.2.1) (countIn_node rfl (countIn_of_cut part61_1.2.2.2.2.2.1)
    (countIn_node rfl (countIn_node rfl (countIn_of_cut part61_1.2.2.2.2.2.2.1) (countIn_node rfl
    (countIn_of_cut part61_1.2.2.2.2.2.2.2.1) (countIn_of_cut part61_2.1))) (countIn_of_cut
    part61_2.2.1)))) (countIn_of_cut part61_2.2.2.1))) (countIn_node rfl (countIn_node rfl
    (countIn_node rfl (countIn_node rfl (countIn_node rfl (countIn_of_cut part61_2.2.2.2.1)
    (countIn_of_cut part61_3.1)) (countIn_of_cut part61_3.2.1)) (countIn_of_cut part61_3.2.2.1))
    (countIn_node rfl (countIn_node rfl (countIn_of_cut part61_3.2.2.2.1) (countIn_node rfl
    (countIn_node rfl (countIn_of_cut part61_3.2.2.2.2.1) (countIn_node rfl (countIn_of_cut
    part61_3.2.2.2.2.2.1) (countIn_of_cut part61_4.1))) (countIn_of_cut part61_4.2.1)))
    (countIn_of_cut part61_4.2.2.1))) (countIn_node rfl (countIn_node rfl (countIn_node rfl
    (countIn_of_cut part61_4.2.2.2.1) (countIn_node rfl (countIn_of_cut part61_4.2.2.2.2.1)
    (countIn_node rfl (countIn_of_cut part61_4.2.2.2.2.2.1) (countIn_node rfl (countIn_of_cut
    part61_4.2.2.2.2.2.2.1) (countIn_of_cut part61_5.1))))) (countIn_of_cut part61_5.2.1))
    (countIn_node rfl (countIn_node rfl (countIn_node rfl (countIn_of_cut part61_5.2.2.1)
    (countIn_node rfl (countIn_of_cut part61_5.2.2.2.1) (countIn_node rfl (countIn_of_cut
    part61_5.2.2.2.2.1) (countIn_node rfl (countIn_of_cut part61_5.2.2.2.2.2.1) (countIn_of_cut
    part61_6.1))))) (countIn_of_cut part61_6.2.1)) (countIn_of_cut part61_6.2.2.1))))) rows61_0 (by
    decide +kernel)

/-- The sum of the row 360 in the columns of the group 74 is a multiple of the stored row. -/
theorem rest74_360 : rowRest Common.factors RowFactors.factors params 74 chosenRows.row360 2136
    (Nat.add X74_360_0 X74_360_1) (Nat.add Y74_360_0 Y74_360_1) = true := by decide +kernel

/-- The row 360 in the columns of the group 74. -/
theorem row74_360 : rowsInCut Common.factors RowFactors.factors params 74 [chosenRows.row360] 2136 =
    true := rowsInCut_of_partialSum (partialSum_node rfl part74_0.2.2 part74_1.2.2.2.2.2) rest74_360

/-- The row 360 as a part of the list of the rows. -/
theorem rows74_0 : rowsIn Common.factors RowFactors.factors params 74 chosenRows 2136 = true :=
    rowsIn_of_cut chosen shape (List.Subset.refl _) row74_360

/-- The stored values and the rows in the columns of the group 74. -/
theorem group74 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 74 = true := chosenInGroup_of_parts (countIn_node rfl (countIn_of_cut
    part74_0.1) (countIn_node rfl (countIn_node rfl (countIn_node rfl (countIn_node rfl
    (countIn_node rfl (countIn_of_cut part74_0.2.1) (countIn_of_cut part74_1.1)) (countIn_of_cut
    part74_1.2.1)) (countIn_of_cut part74_1.2.2.1)) (countIn_of_cut part74_1.2.2.2.1))
    (countIn_of_cut part74_1.2.2.2.2.1))) rows74_0 (by decide +kernel)

/-- The sum of the row 360 in the columns of the group 82 is a multiple of the stored row. -/
theorem rest82_360 : rowRest Common.factors RowFactors.factors params 82 chosenRows.row360 1474
    (Nat.add X82_360_0 (Nat.add X82_360_1 X82_360_2)) (Nat.add Y82_360_0 (Nat.add Y82_360_1
    Y82_360_2)) = true := by decide +kernel

/-- The row 360 in the columns of the group 82. -/
theorem row82_360 : rowsInCut Common.factors RowFactors.factors params 82 [chosenRows.row360] 1474 =
    true := rowsInCut_of_partialSum (partialSum_node rfl part82_0.2.2 (partialSum_node rfl
    part82_1.2.2.2.2.2 part82_2.2.2)) rest82_360

/-- The row 360 as a part of the list of the rows. -/
theorem rows82_0 : rowsIn Common.factors RowFactors.factors params 82 chosenRows 1474 = true :=
    rowsIn_of_cut chosen shape (List.Subset.refl _) row82_360

/-- The stored values and the rows in the columns of the group 82. -/
theorem group82 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 82 = true := chosenInGroup_of_parts (countIn_node rfl (countIn_of_cut
    part82_0.1) (countIn_node rfl (countIn_node rfl (countIn_node rfl (countIn_node rfl
    (countIn_node rfl (countIn_of_cut part82_0.2.1) (countIn_of_cut part82_1.1)) (countIn_of_cut
    part82_1.2.1)) (countIn_of_cut part82_1.2.2.1)) (countIn_of_cut part82_1.2.2.2.1)) (countIn_node
    rfl (countIn_node rfl (countIn_of_cut part82_1.2.2.2.2.1) (countIn_of_cut part82_2.1))
    (countIn_of_cut part82_2.2.1)))) rows82_0 (by decide +kernel)

/-- The sum of the row 360 in the columns of the group 89 is a multiple of the stored row. -/
theorem rest89_360 : rowRest Common.factors RowFactors.factors params 89 chosenRows.row360 4651
    (Nat.add (Nat.add (Nat.add X89_360_0 X89_360_1) X89_360_2) (Nat.add (Nat.add X89_360_3
    X89_360_4) (Nat.add X89_360_5 X89_360_6))) (Nat.add (Nat.add (Nat.add Y89_360_0 Y89_360_1)
    Y89_360_2) (Nat.add (Nat.add Y89_360_3 Y89_360_4) (Nat.add Y89_360_5 Y89_360_6))) = true := by
    decide +kernel

/-- The row 360 in the columns of the group 89. -/
theorem row89_360 : rowsInCut Common.factors RowFactors.factors params 89 [chosenRows.row360] 4651 =
    true := rowsInCut_of_partialSum (partialSum_node rfl (partialSum_node rfl (partialSum_node rfl
    part89_0.2.2.2 part89_1.2.2.2.2.2.2.2.2) part89_2.2.2.2.2) (partialSum_node rfl (partialSum_node
    rfl part89_3.2.2.2.2.2.2 part89_4.2.2.2.2.2.2.2) (partialSum_node rfl part89_5.2.2.2.2.2.2
    part89_6.2.2.2))) rest89_360

/-- The row 360 as a part of the list of the rows. -/
theorem rows89_0 : rowsIn Common.factors RowFactors.factors params 89 chosenRows 4651 = true :=
    rowsIn_of_cut chosen shape (List.Subset.refl _) row89_360

/-- The stored values and the rows in the columns of the group 89. -/
theorem group89 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 89 = true := chosenInGroup_of_parts (countIn_node rfl (countIn_node rfl
    (countIn_node rfl (countIn_of_cut part89_0.1) (countIn_node rfl (countIn_of_cut part89_0.2.1)
    (countIn_node rfl (countIn_node rfl (countIn_node rfl (countIn_node rfl (countIn_of_cut
    part89_0.2.2.1) (countIn_of_cut part89_1.1)) (countIn_of_cut part89_1.2.1)) (countIn_of_cut
    part89_1.2.2.1)) (countIn_of_cut part89_1.2.2.2.1)))) (countIn_node rfl (countIn_node rfl
    (countIn_of_cut part89_1.2.2.2.2.1) (countIn_node rfl (countIn_of_cut part89_1.2.2.2.2.2.1)
    (countIn_node rfl (countIn_node rfl (countIn_of_cut part89_1.2.2.2.2.2.2.1) (countIn_node rfl
    (countIn_of_cut part89_1.2.2.2.2.2.2.2.1) (countIn_of_cut part89_2.1))) (countIn_of_cut
    part89_2.2.1)))) (countIn_of_cut part89_2.2.2.1))) (countIn_node rfl (countIn_node rfl
    (countIn_node rfl (countIn_node rfl (countIn_node rfl (countIn_of_cut part89_2.2.2.2.1)
    (countIn_of_cut part89_3.1)) (countIn_of_cut part89_3.2.1)) (countIn_of_cut part89_3.2.2.1))
    (countIn_node rfl (countIn_node rfl (countIn_of_cut part89_3.2.2.2.1) (countIn_node rfl
    (countIn_node rfl (countIn_of_cut part89_3.2.2.2.2.1) (countIn_node rfl (countIn_of_cut
    part89_3.2.2.2.2.2.1) (countIn_of_cut part89_4.1))) (countIn_of_cut part89_4.2.1)))
    (countIn_of_cut part89_4.2.2.1))) (countIn_node rfl (countIn_node rfl (countIn_node rfl
    (countIn_of_cut part89_4.2.2.2.1) (countIn_node rfl (countIn_of_cut part89_4.2.2.2.2.1)
    (countIn_node rfl (countIn_of_cut part89_4.2.2.2.2.2.1) (countIn_node rfl (countIn_of_cut
    part89_4.2.2.2.2.2.2.1) (countIn_of_cut part89_5.1))))) (countIn_of_cut part89_5.2.1))
    (countIn_node rfl (countIn_node rfl (countIn_node rfl (countIn_of_cut part89_5.2.2.1)
    (countIn_node rfl (countIn_of_cut part89_5.2.2.2.1) (countIn_node rfl (countIn_of_cut
    part89_5.2.2.2.2.1) (countIn_node rfl (countIn_of_cut part89_5.2.2.2.2.2.1) (countIn_of_cut
    part89_6.1))))) (countIn_of_cut part89_6.2.1)) (countIn_of_cut part89_6.2.2.1))))) rows89_0 (by
    decide +kernel)

/-- The sum of the row 360 in the columns of the group 90 is a multiple of the stored row. -/
theorem rest90_360 : rowRest Common.factors RowFactors.factors params 90 chosenRows.row360 1603
    (Nat.add X90_360_0 X90_360_1) (Nat.add Y90_360_0 Y90_360_1) = true := by decide +kernel

/-- The row 360 in the columns of the group 90. -/
theorem row90_360 : rowsInCut Common.factors RowFactors.factors params 90 [chosenRows.row360] 1603 =
    true := rowsInCut_of_partialSum (partialSum_node rfl part90_0.2.2 part90_1.2.2.2.2.2) rest90_360

/-- The row 360 as a part of the list of the rows. -/
theorem rows90_0 : rowsIn Common.factors RowFactors.factors params 90 chosenRows 1603 = true :=
    rowsIn_of_cut chosen shape (List.Subset.refl _) row90_360

/-- The stored values and the rows in the columns of the group 90. -/
theorem group90 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 90 = true := chosenInGroup_of_parts (countIn_node rfl (countIn_of_cut
    part90_0.1) (countIn_node rfl (countIn_node rfl (countIn_node rfl (countIn_node rfl
    (countIn_node rfl (countIn_of_cut part90_0.2.1) (countIn_of_cut part90_1.1)) (countIn_of_cut
    part90_1.2.1)) (countIn_of_cut part90_1.2.2.1)) (countIn_of_cut part90_1.2.2.2.1))
    (countIn_of_cut part90_1.2.2.2.2.1))) rows90_0 (by decide +kernel)

/-- The sum of the row 360 in the columns of the group 109 is a multiple of the stored row. -/
theorem rest109_360 : rowRest Common.factors RowFactors.factors params 109 chosenRows.row360 3767
    (Nat.add (Nat.add (Nat.add X109_360_0 X109_360_1) X109_360_2) (Nat.add (Nat.add X109_360_3
    X109_360_4) (Nat.add X109_360_5 X109_360_6))) (Nat.add (Nat.add (Nat.add Y109_360_0 Y109_360_1)
    Y109_360_2) (Nat.add (Nat.add Y109_360_3 Y109_360_4) (Nat.add Y109_360_5 Y109_360_6))) = true :=
    by decide +kernel

/-- The row 360 in the columns of the group 109. -/
theorem row109_360 : rowsInCut Common.factors RowFactors.factors params 109 [chosenRows.row360] 3767
    = true := rowsInCut_of_partialSum (partialSum_node rfl (partialSum_node rfl (partialSum_node rfl
    part109_0.2.2.2 part109_1.2.2.2.2.2.2.2.2) part109_2.2.2.2.2) (partialSum_node rfl
    (partialSum_node rfl part109_3.2.2.2.2.2.2 part109_4.2.2.2.2.2.2.2) (partialSum_node rfl
    part109_5.2.2.2.2.2 part109_6.2.2.2))) rest109_360

/-- The row 360 as a part of the list of the rows. -/
theorem rows109_0 : rowsIn Common.factors RowFactors.factors params 109 chosenRows 3767 = true :=
    rowsIn_of_cut chosen shape (List.Subset.refl _) row109_360

/-- The stored values and the rows in the columns of the group 109. -/
theorem group109 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 109 = true := chosenInGroup_of_parts (countIn_node rfl (countIn_node rfl
    (countIn_node rfl (countIn_of_cut part109_0.1) (countIn_node rfl (countIn_of_cut part109_0.2.1)
    (countIn_node rfl (countIn_node rfl (countIn_node rfl (countIn_node rfl (countIn_of_cut
    part109_0.2.2.1) (countIn_of_cut part109_1.1)) (countIn_of_cut part109_1.2.1)) (countIn_of_cut
    part109_1.2.2.1)) (countIn_of_cut part109_1.2.2.2.1)))) (countIn_node rfl (countIn_node rfl
    (countIn_of_cut part109_1.2.2.2.2.1) (countIn_node rfl (countIn_of_cut part109_1.2.2.2.2.2.1)
    (countIn_node rfl (countIn_node rfl (countIn_of_cut part109_1.2.2.2.2.2.2.1) (countIn_node rfl
    (countIn_of_cut part109_1.2.2.2.2.2.2.2.1) (countIn_of_cut part109_2.1))) (countIn_of_cut
    part109_2.2.1)))) (countIn_of_cut part109_2.2.2.1))) (countIn_node rfl (countIn_node rfl
    (countIn_node rfl (countIn_node rfl (countIn_node rfl (countIn_of_cut part109_2.2.2.2.1)
    (countIn_of_cut part109_3.1)) (countIn_of_cut part109_3.2.1)) (countIn_of_cut part109_3.2.2.1))
    (countIn_node rfl (countIn_node rfl (countIn_of_cut part109_3.2.2.2.1) (countIn_node rfl
    (countIn_node rfl (countIn_of_cut part109_3.2.2.2.2.1) (countIn_node rfl (countIn_of_cut
    part109_3.2.2.2.2.2.1) (countIn_of_cut part109_4.1))) (countIn_of_cut part109_4.2.1)))
    (countIn_of_cut part109_4.2.2.1))) (countIn_node rfl (countIn_node rfl (countIn_node rfl
    (countIn_of_cut part109_4.2.2.2.1) (countIn_node rfl (countIn_of_cut part109_4.2.2.2.2.1)
    (countIn_node rfl (countIn_of_cut part109_4.2.2.2.2.2.1) (countIn_node rfl (countIn_of_cut
    part109_4.2.2.2.2.2.2.1) (countIn_of_cut part109_5.1))))) (countIn_of_cut part109_5.2.1))
    (countIn_node rfl (countIn_node rfl (countIn_node rfl (countIn_of_cut part109_5.2.2.1)
    (countIn_node rfl (countIn_of_cut part109_5.2.2.2.1) (countIn_node rfl (countIn_of_cut
    part109_5.2.2.2.2.1) (countIn_of_cut part109_6.1)))) (countIn_of_cut part109_6.2.1))
    (countIn_of_cut part109_6.2.2.1))))) rows109_0 (by decide +kernel)

/-- The sum of the row 360 in the columns of the group 122 is a multiple of the stored row. -/
theorem rest122_360 : rowRest Common.factors RowFactors.factors params 122 chosenRows.row360 4709
    (Nat.add (Nat.add (Nat.add X122_360_0 X122_360_1) X122_360_2) (Nat.add (Nat.add X122_360_3
    X122_360_4) (Nat.add X122_360_5 X122_360_6))) (Nat.add (Nat.add (Nat.add Y122_360_0 Y122_360_1)
    Y122_360_2) (Nat.add (Nat.add Y122_360_3 Y122_360_4) (Nat.add Y122_360_5 Y122_360_6))) = true :=
    by decide +kernel

/-- The row 360 in the columns of the group 122. -/
theorem row122_360 : rowsInCut Common.factors RowFactors.factors params 122 [chosenRows.row360] 4709
    = true := rowsInCut_of_partialSum (partialSum_node rfl (partialSum_node rfl (partialSum_node rfl
    part122_0.2.2.2 part122_1.2.2.2.2.2.2.2.2) part122_2.2.2.2.2) (partialSum_node rfl
    (partialSum_node rfl part122_3.2.2.2.2.2.2 part122_4.2.2.2.2.2.2.2) (partialSum_node rfl
    part122_5.2.2.2.2.2.2 part122_6.2.2.2))) rest122_360

/-- The row 360 as a part of the list of the rows. -/
theorem rows122_0 : rowsIn Common.factors RowFactors.factors params 122 chosenRows 4709 = true :=
    rowsIn_of_cut chosen shape (List.Subset.refl _) row122_360

/-- The stored values and the rows in the columns of the group 122. -/
theorem group122 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 122 = true := chosenInGroup_of_parts (countIn_node rfl (countIn_node rfl
    (countIn_node rfl (countIn_of_cut part122_0.1) (countIn_node rfl (countIn_of_cut part122_0.2.1)
    (countIn_node rfl (countIn_node rfl (countIn_node rfl (countIn_node rfl (countIn_of_cut
    part122_0.2.2.1) (countIn_of_cut part122_1.1)) (countIn_of_cut part122_1.2.1)) (countIn_of_cut
    part122_1.2.2.1)) (countIn_of_cut part122_1.2.2.2.1)))) (countIn_node rfl (countIn_node rfl
    (countIn_of_cut part122_1.2.2.2.2.1) (countIn_node rfl (countIn_of_cut part122_1.2.2.2.2.2.1)
    (countIn_node rfl (countIn_node rfl (countIn_of_cut part122_1.2.2.2.2.2.2.1) (countIn_node rfl
    (countIn_of_cut part122_1.2.2.2.2.2.2.2.1) (countIn_of_cut part122_2.1))) (countIn_of_cut
    part122_2.2.1)))) (countIn_of_cut part122_2.2.2.1))) (countIn_node rfl (countIn_node rfl
    (countIn_node rfl (countIn_node rfl (countIn_node rfl (countIn_of_cut part122_2.2.2.2.1)
    (countIn_of_cut part122_3.1)) (countIn_of_cut part122_3.2.1)) (countIn_of_cut part122_3.2.2.1))
    (countIn_node rfl (countIn_node rfl (countIn_of_cut part122_3.2.2.2.1) (countIn_node rfl
    (countIn_node rfl (countIn_of_cut part122_3.2.2.2.2.1) (countIn_node rfl (countIn_of_cut
    part122_3.2.2.2.2.2.1) (countIn_of_cut part122_4.1))) (countIn_of_cut part122_4.2.1)))
    (countIn_of_cut part122_4.2.2.1))) (countIn_node rfl (countIn_node rfl (countIn_node rfl
    (countIn_of_cut part122_4.2.2.2.1) (countIn_node rfl (countIn_of_cut part122_4.2.2.2.2.1)
    (countIn_node rfl (countIn_of_cut part122_4.2.2.2.2.2.1) (countIn_node rfl (countIn_of_cut
    part122_4.2.2.2.2.2.2.1) (countIn_of_cut part122_5.1))))) (countIn_of_cut part122_5.2.1))
    (countIn_node rfl (countIn_node rfl (countIn_node rfl (countIn_of_cut part122_5.2.2.1)
    (countIn_node rfl (countIn_of_cut part122_5.2.2.2.1) (countIn_node rfl (countIn_of_cut
    part122_5.2.2.2.2.1) (countIn_node rfl (countIn_of_cut part122_5.2.2.2.2.2.1) (countIn_of_cut
    part122_6.1))))) (countIn_of_cut part122_6.2.1)) (countIn_of_cut part122_6.2.2.1))))) rows122_0
    (by decide +kernel)

/-- The sum of the row 360 in the columns of the group 205 is a multiple of the stored row. -/
theorem rest205_360 : rowRest Common.factors RowFactors.factors params 205 chosenRows.row360 3801
    (Nat.add (Nat.add (Nat.add X205_360_0 X205_360_1) X205_360_2) (Nat.add (Nat.add X205_360_3
    X205_360_4) (Nat.add X205_360_5 X205_360_6))) (Nat.add (Nat.add (Nat.add Y205_360_0 Y205_360_1)
    Y205_360_2) (Nat.add (Nat.add Y205_360_3 Y205_360_4) (Nat.add Y205_360_5 Y205_360_6))) = true :=
    by decide +kernel

/-- The row 360 in the columns of the group 205. -/
theorem row205_360 : rowsInCut Common.factors RowFactors.factors params 205 [chosenRows.row360] 3801
    = true := rowsInCut_of_partialSum (partialSum_node rfl (partialSum_node rfl (partialSum_node rfl
    part205_0.2.2.2 part205_1.2.2.2.2.2.2.2) part205_2.2.2.2.2.2.2) (partialSum_node rfl
    (partialSum_node rfl part205_3.2.2.2.2.2.2.2 part205_4.2.2.2.2.2.2.2) (partialSum_node rfl
    part205_5.2.2.2.2.2 part205_6.2.2.2))) rest205_360

/-- The row 360 as a part of the list of the rows. -/
theorem rows205_0 : rowsIn Common.factors RowFactors.factors params 205 chosenRows 3801 = true :=
    rowsIn_of_cut chosen shape (List.Subset.refl _) row205_360

/-- The stored values and the rows in the columns of the group 205. -/
theorem group205 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 205 = true := chosenInGroup_of_parts (countIn_node rfl (countIn_node rfl
    (countIn_node rfl (countIn_of_cut part205_0.1) (countIn_node rfl (countIn_of_cut part205_0.2.1)
    (countIn_node rfl (countIn_node rfl (countIn_node rfl (countIn_of_cut part205_0.2.2.1)
    (countIn_of_cut part205_1.1)) (countIn_of_cut part205_1.2.1)) (countIn_of_cut
    part205_1.2.2.1)))) (countIn_node rfl (countIn_node rfl (countIn_of_cut part205_1.2.2.2.1)
    (countIn_node rfl (countIn_of_cut part205_1.2.2.2.2.1) (countIn_node rfl (countIn_node rfl
    (countIn_of_cut part205_1.2.2.2.2.2.1) (countIn_node rfl (countIn_of_cut
    part205_1.2.2.2.2.2.2.1) (countIn_of_cut part205_2.1))) (countIn_of_cut part205_2.2.1))))
    (countIn_of_cut part205_2.2.2.1))) (countIn_node rfl (countIn_node rfl (countIn_node rfl
    (countIn_node rfl (countIn_node rfl (countIn_node rfl (countIn_of_cut part205_2.2.2.2.1)
    (countIn_node rfl (countIn_of_cut part205_2.2.2.2.2.1) (countIn_node rfl (countIn_of_cut
    part205_2.2.2.2.2.2.1) (countIn_of_cut part205_3.1)))) (countIn_of_cut part205_3.2.1))
    (countIn_of_cut part205_3.2.2.1)) (countIn_of_cut part205_3.2.2.2.1)) (countIn_node rfl
    (countIn_node rfl (countIn_of_cut part205_3.2.2.2.2.1) (countIn_node rfl (countIn_node rfl
    (countIn_of_cut part205_3.2.2.2.2.2.1) (countIn_node rfl (countIn_of_cut
    part205_3.2.2.2.2.2.2.1) (countIn_of_cut part205_4.1))) (countIn_of_cut part205_4.2.1)))
    (countIn_of_cut part205_4.2.2.1))) (countIn_node rfl (countIn_node rfl (countIn_node rfl
    (countIn_of_cut part205_4.2.2.2.1) (countIn_node rfl (countIn_of_cut part205_4.2.2.2.2.1)
    (countIn_node rfl (countIn_of_cut part205_4.2.2.2.2.2.1) (countIn_node rfl (countIn_of_cut
    part205_4.2.2.2.2.2.2.1) (countIn_of_cut part205_5.1))))) (countIn_of_cut part205_5.2.1))
    (countIn_node rfl (countIn_node rfl (countIn_node rfl (countIn_of_cut part205_5.2.2.1)
    (countIn_node rfl (countIn_of_cut part205_5.2.2.2.1) (countIn_node rfl (countIn_of_cut
    part205_5.2.2.2.2.1) (countIn_of_cut part205_6.1)))) (countIn_of_cut part205_6.2.1))
    (countIn_of_cut part205_6.2.2.1))))) rows205_0 (by decide +kernel)

/-- The sum of the row 360 in the columns of the group 249 is a multiple of the stored row. -/
theorem rest249_360 : rowRest Common.factors RowFactors.factors params 249 chosenRows.row360 2596
    (Nat.add (Nat.add (Nat.add X249_360_0 X249_360_1) X249_360_2) (Nat.add X249_360_3 X249_360_4))
    (Nat.add (Nat.add (Nat.add Y249_360_0 Y249_360_1) Y249_360_2) (Nat.add Y249_360_3 Y249_360_4)) =
    true := by decide +kernel

/-- The row 360 in the columns of the group 249. -/
theorem row249_360 : rowsInCut Common.factors RowFactors.factors params 249 [chosenRows.row360] 2596
    = true := rowsInCut_of_partialSum (partialSum_node rfl (partialSum_node rfl (partialSum_node rfl
    part249_0.2.2.2 part249_1.2.2.2.2.2.2.2) part249_2.2.2.2.2) (partialSum_node rfl
    part249_3.2.2.2.2.2.2.2.2 part249_4.2.2.2)) rest249_360

/-- The row 360 as a part of the list of the rows. -/
theorem rows249_0 : rowsIn Common.factors RowFactors.factors params 249 chosenRows 2596 = true :=
    rowsIn_of_cut chosen shape (List.Subset.refl _) row249_360

/-- The stored values and the rows in the columns of the group 249. -/
theorem group249 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 249 = true := chosenInGroup_of_parts (countIn_node rfl (countIn_node rfl
    (countIn_node rfl (countIn_of_cut part249_0.1) (countIn_node rfl (countIn_of_cut part249_0.2.1)
    (countIn_node rfl (countIn_node rfl (countIn_node rfl (countIn_of_cut part249_0.2.2.1)
    (countIn_of_cut part249_1.1)) (countIn_of_cut part249_1.2.1)) (countIn_of_cut
    part249_1.2.2.1)))) (countIn_node rfl (countIn_node rfl (countIn_of_cut part249_1.2.2.2.1)
    (countIn_node rfl (countIn_of_cut part249_1.2.2.2.2.1) (countIn_node rfl (countIn_node rfl
    (countIn_of_cut part249_1.2.2.2.2.2.1) (countIn_node rfl (countIn_of_cut
    part249_1.2.2.2.2.2.2.1) (countIn_of_cut part249_2.1))) (countIn_of_cut part249_2.2.1))))
    (countIn_of_cut part249_2.2.2.1))) (countIn_node rfl (countIn_node rfl (countIn_node rfl
    (countIn_node rfl (countIn_node rfl (countIn_of_cut part249_2.2.2.2.1) (countIn_of_cut
    part249_3.1)) (countIn_of_cut part249_3.2.1)) (countIn_of_cut part249_3.2.2.1)) (countIn_of_cut
    part249_3.2.2.2.1)) (countIn_node rfl (countIn_node rfl (countIn_node rfl (countIn_of_cut
    part249_3.2.2.2.2.1) (countIn_node rfl (countIn_of_cut part249_3.2.2.2.2.2.1) (countIn_node rfl
    (countIn_of_cut part249_3.2.2.2.2.2.2.1) (countIn_node rfl (countIn_of_cut
    part249_3.2.2.2.2.2.2.2.1) (countIn_of_cut part249_4.1))))) (countIn_of_cut part249_4.2.1))
    (countIn_of_cut part249_4.2.2.1)))) rows249_0 (by decide +kernel)

/-- The sum of the row 360 in the columns of the group 250 is a multiple of the stored row. -/
theorem rest250_360 : rowRest Common.factors RowFactors.factors params 250 chosenRows.row360 2591
    (Nat.add (Nat.add (Nat.add X250_360_0 X250_360_1) X250_360_2) (Nat.add X250_360_3 X250_360_4))
    (Nat.add (Nat.add (Nat.add Y250_360_0 Y250_360_1) Y250_360_2) (Nat.add Y250_360_3 Y250_360_4)) =
    true := by decide +kernel

/-- The row 360 in the columns of the group 250. -/
theorem row250_360 : rowsInCut Common.factors RowFactors.factors params 250 [chosenRows.row360] 2591
    = true := rowsInCut_of_partialSum (partialSum_node rfl (partialSum_node rfl (partialSum_node rfl
    part250_0.2.2.2 part250_1.2.2.2.2.2.2.2) part250_2.2.2.2.2) (partialSum_node rfl
    part250_3.2.2.2.2.2.2.2.2 part250_4.2.2.2)) rest250_360

/-- The row 360 as a part of the list of the rows. -/
theorem rows250_0 : rowsIn Common.factors RowFactors.factors params 250 chosenRows 2591 = true :=
    rowsIn_of_cut chosen shape (List.Subset.refl _) row250_360

/-- The stored values and the rows in the columns of the group 250. -/
theorem group250 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 250 = true := chosenInGroup_of_parts (countIn_node rfl (countIn_node rfl
    (countIn_node rfl (countIn_of_cut part250_0.1) (countIn_node rfl (countIn_of_cut part250_0.2.1)
    (countIn_node rfl (countIn_node rfl (countIn_node rfl (countIn_of_cut part250_0.2.2.1)
    (countIn_of_cut part250_1.1)) (countIn_of_cut part250_1.2.1)) (countIn_of_cut
    part250_1.2.2.1)))) (countIn_node rfl (countIn_node rfl (countIn_of_cut part250_1.2.2.2.1)
    (countIn_node rfl (countIn_of_cut part250_1.2.2.2.2.1) (countIn_node rfl (countIn_node rfl
    (countIn_of_cut part250_1.2.2.2.2.2.1) (countIn_node rfl (countIn_of_cut
    part250_1.2.2.2.2.2.2.1) (countIn_of_cut part250_2.1))) (countIn_of_cut part250_2.2.1))))
    (countIn_of_cut part250_2.2.2.1))) (countIn_node rfl (countIn_node rfl (countIn_node rfl
    (countIn_node rfl (countIn_node rfl (countIn_of_cut part250_2.2.2.2.1) (countIn_of_cut
    part250_3.1)) (countIn_of_cut part250_3.2.1)) (countIn_of_cut part250_3.2.2.1)) (countIn_of_cut
    part250_3.2.2.2.1)) (countIn_node rfl (countIn_node rfl (countIn_node rfl (countIn_of_cut
    part250_3.2.2.2.2.1) (countIn_node rfl (countIn_of_cut part250_3.2.2.2.2.2.1) (countIn_node rfl
    (countIn_of_cut part250_3.2.2.2.2.2.2.1) (countIn_node rfl (countIn_of_cut
    part250_3.2.2.2.2.2.2.2.1) (countIn_of_cut part250_4.1))))) (countIn_of_cut part250_4.2.1))
    (countIn_of_cut part250_4.2.2.1)))) rows250_0 (by decide +kernel)

/-- The sum of the row 360 in the columns of the group 251 is a multiple of the stored row. -/
theorem rest251_360 : rowRest Common.factors RowFactors.factors params 251 chosenRows.row360 3796
    (Nat.add (Nat.add (Nat.add (Nat.add X251_360_0 X251_360_1) X251_360_2) (Nat.add X251_360_3
    X251_360_4)) (Nat.add (Nat.add (Nat.add X251_360_5 X251_360_6) (Nat.add X251_360_7 X251_360_8))
    (Nat.add X251_360_9 (Nat.add X251_360_10 X251_360_11)))) (Nat.add (Nat.add (Nat.add (Nat.add
    Y251_360_0 Y251_360_1) Y251_360_2) (Nat.add Y251_360_3 Y251_360_4)) (Nat.add (Nat.add (Nat.add
    Y251_360_5 Y251_360_6) (Nat.add Y251_360_7 Y251_360_8)) (Nat.add Y251_360_9 (Nat.add Y251_360_10
    Y251_360_11)))) = true := by decide +kernel

/-- The row 360 in the columns of the group 251. -/
theorem row251_360 : rowsInCut Common.factors RowFactors.factors params 251 [chosenRows.row360] 3796
    = true := rowsInCut_of_partialSum (partialSum_node rfl (partialSum_node rfl (partialSum_node rfl
    (partialSum_node rfl part251_0.2.2.2 part251_1.2.2.2.2.2) part251_2.2.2.2.2.2.2.2.2)
    (partialSum_node rfl part251_3.2.2.2.2 part251_4.2.2.2.2)) (partialSum_node rfl (partialSum_node
    rfl (partialSum_node rfl part251_5.2.2.2.2 part251_6.2.2.2.2.2) (partialSum_node rfl
    part251_7.2.2.2.2.2.2.2 part251_8.2.2.2.2.2.2)) (partialSum_node rfl part251_9.2.2.2.2.2
    (partialSum_node rfl part251_10.2.2.2.2 part251_11.2.2.2.2.2)))) rest251_360

/-- The row 360 as a part of the list of the rows. -/
theorem rows251_0 : rowsIn Common.factors RowFactors.factors params 251 chosenRows 3796 = true :=
    rowsIn_of_cut chosen shape (List.Subset.refl _) row251_360

/-- The stored values and the rows in the columns of the group 251. -/
theorem group251 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 251 = true := chosenInGroup_of_parts (countIn_node rfl (countIn_node rfl
    (countIn_node rfl (countIn_node rfl (countIn_of_cut part251_0.1) (countIn_node rfl (countIn_node
    rfl (countIn_of_cut part251_0.2.1) (countIn_node rfl (countIn_node rfl (countIn_of_cut
    part251_0.2.2.1) (countIn_of_cut part251_1.1)) (countIn_of_cut part251_1.2.1))) (countIn_of_cut
    part251_1.2.2.1))) (countIn_node rfl (countIn_of_cut part251_1.2.2.2.1) (countIn_node rfl
    (countIn_node rfl (countIn_node rfl (countIn_node rfl (countIn_of_cut part251_1.2.2.2.2.1)
    (countIn_of_cut part251_2.1)) (countIn_of_cut part251_2.2.1)) (countIn_of_cut part251_2.2.2.1))
    (countIn_of_cut part251_2.2.2.2.1)))) (countIn_node rfl (countIn_node rfl (countIn_of_cut
    part251_2.2.2.2.2.1) (countIn_node rfl (countIn_of_cut part251_2.2.2.2.2.2.1) (countIn_node rfl
    (countIn_node rfl (countIn_of_cut part251_2.2.2.2.2.2.2.1) (countIn_node rfl (countIn_of_cut
    part251_2.2.2.2.2.2.2.2.1) (countIn_of_cut part251_3.1))) (countIn_of_cut part251_3.2.1))))
    (countIn_node rfl (countIn_of_cut part251_3.2.2.1) (countIn_node rfl (countIn_node rfl
    (countIn_node rfl (countIn_of_cut part251_3.2.2.2.1) (countIn_of_cut part251_4.1))
    (countIn_of_cut part251_4.2.1)) (countIn_of_cut part251_4.2.2.1))))) (countIn_node rfl
    (countIn_node rfl (countIn_node rfl (countIn_node rfl (countIn_node rfl (countIn_of_cut
    part251_4.2.2.2.1) (countIn_of_cut part251_5.1)) (countIn_of_cut part251_5.2.1)) (countIn_node
    rfl (countIn_node rfl (countIn_of_cut part251_5.2.2.1) (countIn_node rfl (countIn_of_cut
    part251_5.2.2.2.1) (countIn_of_cut part251_6.1))) (countIn_of_cut part251_6.2.1))) (countIn_node
    rfl (countIn_node rfl (countIn_of_cut part251_6.2.2.1) (countIn_node rfl (countIn_node rfl
    (countIn_of_cut part251_6.2.2.2.1) (countIn_node rfl (countIn_of_cut part251_6.2.2.2.2.1)
    (countIn_of_cut part251_7.1))) (countIn_of_cut part251_7.2.1))) (countIn_node rfl
    (countIn_of_cut part251_7.2.2.1) (countIn_node rfl (countIn_of_cut part251_7.2.2.2.1)
    (countIn_node rfl (countIn_node rfl (countIn_of_cut part251_7.2.2.2.2.1) (countIn_node rfl
    (countIn_of_cut part251_7.2.2.2.2.2.1) (countIn_node rfl (countIn_of_cut
    part251_7.2.2.2.2.2.2.1) (countIn_of_cut part251_8.1)))) (countIn_of_cut part251_8.2.1))))))
    (countIn_node rfl (countIn_node rfl (countIn_node rfl (countIn_of_cut part251_8.2.2.1)
    (countIn_node rfl (countIn_of_cut part251_8.2.2.2.1) (countIn_node rfl (countIn_of_cut
    part251_8.2.2.2.2.1) (countIn_node rfl (countIn_of_cut part251_8.2.2.2.2.2.1) (countIn_of_cut
    part251_9.1))))) (countIn_of_cut part251_9.2.1)) (countIn_node rfl (countIn_node rfl
    (countIn_node rfl (countIn_of_cut part251_9.2.2.1) (countIn_node rfl (countIn_of_cut
    part251_9.2.2.2.1) (countIn_node rfl (countIn_of_cut part251_9.2.2.2.2.1) (countIn_of_cut
    part251_10.1)))) (countIn_of_cut part251_10.2.1)) (countIn_node rfl (countIn_of_cut
    part251_10.2.2.1) (countIn_node rfl (countIn_node rfl (countIn_node rfl (countIn_node rfl
    (countIn_node rfl (countIn_of_cut part251_10.2.2.2.1) (countIn_of_cut part251_11.1))
    (countIn_of_cut part251_11.2.1)) (countIn_of_cut part251_11.2.2.1)) (countIn_of_cut
    part251_11.2.2.2.1)) (countIn_of_cut part251_11.2.2.2.2.1))))))) rows251_0 (by decide +kernel)

/-- The sum of the row 360 in the columns of the group 252 is a multiple of the stored row. -/
theorem rest252_360 : rowRest Common.factors RowFactors.factors params 252 chosenRows.row360 3802
    (Nat.add (Nat.add (Nat.add (Nat.add X252_360_0 X252_360_1) X252_360_2) (Nat.add X252_360_3
    X252_360_4)) (Nat.add (Nat.add (Nat.add X252_360_5 X252_360_6) (Nat.add X252_360_7 X252_360_8))
    (Nat.add X252_360_9 (Nat.add X252_360_10 X252_360_11)))) (Nat.add (Nat.add (Nat.add (Nat.add
    Y252_360_0 Y252_360_1) Y252_360_2) (Nat.add Y252_360_3 Y252_360_4)) (Nat.add (Nat.add (Nat.add
    Y252_360_5 Y252_360_6) (Nat.add Y252_360_7 Y252_360_8)) (Nat.add Y252_360_9 (Nat.add Y252_360_10
    Y252_360_11)))) = true := by decide +kernel

/-- The row 360 in the columns of the group 252. -/
theorem row252_360 : rowsInCut Common.factors RowFactors.factors params 252 [chosenRows.row360] 3802
    = true := rowsInCut_of_partialSum (partialSum_node rfl (partialSum_node rfl (partialSum_node rfl
    (partialSum_node rfl part252_0.2.2.2 part252_1.2.2.2.2.2) part252_2.2.2.2.2.2.2.2.2)
    (partialSum_node rfl part252_3.2.2.2.2 part252_4.2.2.2.2)) (partialSum_node rfl (partialSum_node
    rfl (partialSum_node rfl part252_5.2.2.2.2 part252_6.2.2.2.2.2) (partialSum_node rfl
    part252_7.2.2.2.2.2.2.2 part252_8.2.2.2.2.2.2)) (partialSum_node rfl part252_9.2.2.2.2.2
    (partialSum_node rfl part252_10.2.2.2.2 part252_11.2.2.2.2.2)))) rest252_360

/-- The row 360 as a part of the list of the rows. -/
theorem rows252_0 : rowsIn Common.factors RowFactors.factors params 252 chosenRows 3802 = true :=
    rowsIn_of_cut chosen shape (List.Subset.refl _) row252_360

/-- The stored values and the rows in the columns of the group 252. -/
theorem group252 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 252 = true := chosenInGroup_of_parts (countIn_node rfl (countIn_node rfl
    (countIn_node rfl (countIn_node rfl (countIn_of_cut part252_0.1) (countIn_node rfl (countIn_node
    rfl (countIn_of_cut part252_0.2.1) (countIn_node rfl (countIn_node rfl (countIn_of_cut
    part252_0.2.2.1) (countIn_of_cut part252_1.1)) (countIn_of_cut part252_1.2.1))) (countIn_of_cut
    part252_1.2.2.1))) (countIn_node rfl (countIn_of_cut part252_1.2.2.2.1) (countIn_node rfl
    (countIn_node rfl (countIn_node rfl (countIn_node rfl (countIn_of_cut part252_1.2.2.2.2.1)
    (countIn_of_cut part252_2.1)) (countIn_of_cut part252_2.2.1)) (countIn_of_cut part252_2.2.2.1))
    (countIn_of_cut part252_2.2.2.2.1)))) (countIn_node rfl (countIn_node rfl (countIn_of_cut
    part252_2.2.2.2.2.1) (countIn_node rfl (countIn_of_cut part252_2.2.2.2.2.2.1) (countIn_node rfl
    (countIn_node rfl (countIn_of_cut part252_2.2.2.2.2.2.2.1) (countIn_node rfl (countIn_of_cut
    part252_2.2.2.2.2.2.2.2.1) (countIn_of_cut part252_3.1))) (countIn_of_cut part252_3.2.1))))
    (countIn_node rfl (countIn_of_cut part252_3.2.2.1) (countIn_node rfl (countIn_node rfl
    (countIn_node rfl (countIn_of_cut part252_3.2.2.2.1) (countIn_of_cut part252_4.1))
    (countIn_of_cut part252_4.2.1)) (countIn_of_cut part252_4.2.2.1))))) (countIn_node rfl
    (countIn_node rfl (countIn_node rfl (countIn_node rfl (countIn_node rfl (countIn_of_cut
    part252_4.2.2.2.1) (countIn_of_cut part252_5.1)) (countIn_of_cut part252_5.2.1)) (countIn_node
    rfl (countIn_node rfl (countIn_of_cut part252_5.2.2.1) (countIn_node rfl (countIn_of_cut
    part252_5.2.2.2.1) (countIn_of_cut part252_6.1))) (countIn_of_cut part252_6.2.1))) (countIn_node
    rfl (countIn_node rfl (countIn_of_cut part252_6.2.2.1) (countIn_node rfl (countIn_node rfl
    (countIn_of_cut part252_6.2.2.2.1) (countIn_node rfl (countIn_of_cut part252_6.2.2.2.2.1)
    (countIn_of_cut part252_7.1))) (countIn_of_cut part252_7.2.1))) (countIn_node rfl
    (countIn_of_cut part252_7.2.2.1) (countIn_node rfl (countIn_of_cut part252_7.2.2.2.1)
    (countIn_node rfl (countIn_node rfl (countIn_of_cut part252_7.2.2.2.2.1) (countIn_node rfl
    (countIn_of_cut part252_7.2.2.2.2.2.1) (countIn_node rfl (countIn_of_cut
    part252_7.2.2.2.2.2.2.1) (countIn_of_cut part252_8.1)))) (countIn_of_cut part252_8.2.1))))))
    (countIn_node rfl (countIn_node rfl (countIn_node rfl (countIn_of_cut part252_8.2.2.1)
    (countIn_node rfl (countIn_of_cut part252_8.2.2.2.1) (countIn_node rfl (countIn_of_cut
    part252_8.2.2.2.2.1) (countIn_node rfl (countIn_of_cut part252_8.2.2.2.2.2.1) (countIn_of_cut
    part252_9.1))))) (countIn_of_cut part252_9.2.1)) (countIn_node rfl (countIn_node rfl
    (countIn_node rfl (countIn_of_cut part252_9.2.2.1) (countIn_node rfl (countIn_of_cut
    part252_9.2.2.2.1) (countIn_node rfl (countIn_of_cut part252_9.2.2.2.2.1) (countIn_of_cut
    part252_10.1)))) (countIn_of_cut part252_10.2.1)) (countIn_node rfl (countIn_of_cut
    part252_10.2.2.1) (countIn_node rfl (countIn_node rfl (countIn_node rfl (countIn_node rfl
    (countIn_node rfl (countIn_of_cut part252_10.2.2.2.1) (countIn_of_cut part252_11.1))
    (countIn_of_cut part252_11.2.1)) (countIn_of_cut part252_11.2.2.1)) (countIn_of_cut
    part252_11.2.2.2.1)) (countIn_of_cut part252_11.2.2.2.2.1))))))) rows252_0 (by decide +kernel)

/-- The sum of the row 360 in the columns of the group 253 is a multiple of the stored row. -/
theorem rest253_360 : rowRest Common.factors RowFactors.factors params 253 chosenRows.row360 3802
    (Nat.add (Nat.add (Nat.add (Nat.add X253_360_0 X253_360_1) X253_360_2) (Nat.add X253_360_3
    X253_360_4)) (Nat.add (Nat.add (Nat.add X253_360_5 X253_360_6) (Nat.add X253_360_7 X253_360_8))
    (Nat.add X253_360_9 (Nat.add X253_360_10 X253_360_11)))) (Nat.add (Nat.add (Nat.add (Nat.add
    Y253_360_0 Y253_360_1) Y253_360_2) (Nat.add Y253_360_3 Y253_360_4)) (Nat.add (Nat.add (Nat.add
    Y253_360_5 Y253_360_6) (Nat.add Y253_360_7 Y253_360_8)) (Nat.add Y253_360_9 (Nat.add Y253_360_10
    Y253_360_11)))) = true := by decide +kernel

/-- The row 360 in the columns of the group 253. -/
theorem row253_360 : rowsInCut Common.factors RowFactors.factors params 253 [chosenRows.row360] 3802
    = true := rowsInCut_of_partialSum (partialSum_node rfl (partialSum_node rfl (partialSum_node rfl
    (partialSum_node rfl part253_0.2.2.2 part253_1.2.2.2.2.2) part253_2.2.2.2.2.2.2.2.2)
    (partialSum_node rfl part253_3.2.2.2.2 part253_4.2.2.2.2)) (partialSum_node rfl (partialSum_node
    rfl (partialSum_node rfl part253_5.2.2.2.2 part253_6.2.2.2.2.2) (partialSum_node rfl
    part253_7.2.2.2.2.2.2.2 part253_8.2.2.2.2.2.2)) (partialSum_node rfl part253_9.2.2.2.2.2
    (partialSum_node rfl part253_10.2.2.2.2 part253_11.2.2.2.2.2)))) rest253_360

/-- The row 360 as a part of the list of the rows. -/
theorem rows253_0 : rowsIn Common.factors RowFactors.factors params 253 chosenRows 3802 = true :=
    rowsIn_of_cut chosen shape (List.Subset.refl _) row253_360

/-- The stored values and the rows in the columns of the group 253. -/
theorem group253 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 253 = true := chosenInGroup_of_parts (countIn_node rfl (countIn_node rfl
    (countIn_node rfl (countIn_node rfl (countIn_of_cut part253_0.1) (countIn_node rfl (countIn_node
    rfl (countIn_of_cut part253_0.2.1) (countIn_node rfl (countIn_node rfl (countIn_of_cut
    part253_0.2.2.1) (countIn_of_cut part253_1.1)) (countIn_of_cut part253_1.2.1))) (countIn_of_cut
    part253_1.2.2.1))) (countIn_node rfl (countIn_of_cut part253_1.2.2.2.1) (countIn_node rfl
    (countIn_node rfl (countIn_node rfl (countIn_node rfl (countIn_of_cut part253_1.2.2.2.2.1)
    (countIn_of_cut part253_2.1)) (countIn_of_cut part253_2.2.1)) (countIn_of_cut part253_2.2.2.1))
    (countIn_of_cut part253_2.2.2.2.1)))) (countIn_node rfl (countIn_node rfl (countIn_of_cut
    part253_2.2.2.2.2.1) (countIn_node rfl (countIn_of_cut part253_2.2.2.2.2.2.1) (countIn_node rfl
    (countIn_node rfl (countIn_of_cut part253_2.2.2.2.2.2.2.1) (countIn_node rfl (countIn_of_cut
    part253_2.2.2.2.2.2.2.2.1) (countIn_of_cut part253_3.1))) (countIn_of_cut part253_3.2.1))))
    (countIn_node rfl (countIn_of_cut part253_3.2.2.1) (countIn_node rfl (countIn_node rfl
    (countIn_node rfl (countIn_of_cut part253_3.2.2.2.1) (countIn_of_cut part253_4.1))
    (countIn_of_cut part253_4.2.1)) (countIn_of_cut part253_4.2.2.1))))) (countIn_node rfl
    (countIn_node rfl (countIn_node rfl (countIn_node rfl (countIn_node rfl (countIn_of_cut
    part253_4.2.2.2.1) (countIn_of_cut part253_5.1)) (countIn_of_cut part253_5.2.1)) (countIn_node
    rfl (countIn_node rfl (countIn_of_cut part253_5.2.2.1) (countIn_node rfl (countIn_of_cut
    part253_5.2.2.2.1) (countIn_of_cut part253_6.1))) (countIn_of_cut part253_6.2.1))) (countIn_node
    rfl (countIn_node rfl (countIn_of_cut part253_6.2.2.1) (countIn_node rfl (countIn_node rfl
    (countIn_of_cut part253_6.2.2.2.1) (countIn_node rfl (countIn_of_cut part253_6.2.2.2.2.1)
    (countIn_of_cut part253_7.1))) (countIn_of_cut part253_7.2.1))) (countIn_node rfl
    (countIn_of_cut part253_7.2.2.1) (countIn_node rfl (countIn_of_cut part253_7.2.2.2.1)
    (countIn_node rfl (countIn_node rfl (countIn_of_cut part253_7.2.2.2.2.1) (countIn_node rfl
    (countIn_of_cut part253_7.2.2.2.2.2.1) (countIn_node rfl (countIn_of_cut
    part253_7.2.2.2.2.2.2.1) (countIn_of_cut part253_8.1)))) (countIn_of_cut part253_8.2.1))))))
    (countIn_node rfl (countIn_node rfl (countIn_node rfl (countIn_of_cut part253_8.2.2.1)
    (countIn_node rfl (countIn_of_cut part253_8.2.2.2.1) (countIn_node rfl (countIn_of_cut
    part253_8.2.2.2.2.1) (countIn_node rfl (countIn_of_cut part253_8.2.2.2.2.2.1) (countIn_of_cut
    part253_9.1))))) (countIn_of_cut part253_9.2.1)) (countIn_node rfl (countIn_node rfl
    (countIn_node rfl (countIn_of_cut part253_9.2.2.1) (countIn_node rfl (countIn_of_cut
    part253_9.2.2.2.1) (countIn_node rfl (countIn_of_cut part253_9.2.2.2.2.1) (countIn_of_cut
    part253_10.1)))) (countIn_of_cut part253_10.2.1)) (countIn_node rfl (countIn_of_cut
    part253_10.2.2.1) (countIn_node rfl (countIn_node rfl (countIn_node rfl (countIn_node rfl
    (countIn_node rfl (countIn_of_cut part253_10.2.2.2.1) (countIn_of_cut part253_11.1))
    (countIn_of_cut part253_11.2.1)) (countIn_of_cut part253_11.2.2.1)) (countIn_of_cut
    part253_11.2.2.2.1)) (countIn_of_cut part253_11.2.2.2.2.1))))))) rows253_0 (by decide +kernel)

end QED.FourLoop.GroupV.SetThree.Path.Rows09

end
