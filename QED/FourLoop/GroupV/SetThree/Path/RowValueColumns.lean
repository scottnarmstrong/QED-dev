/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SetThree.Path.RowColumns
public import QED.FourLoop.GroupV.SetThree.Path.RowValues

/-!
# The columns of the stored rows of set 3

The 796 stored rows along the path have together 36041 functions, one for each usual integral that
occurs in a row. The kernel finds the column of each function among the 438 packed labels
`pathColumns`, in eight parts of about a hundred rows. The result is `exists_pathColumn_eq_value`.
-/

@[expose] public section

open QED.Algebra.RatCert.Replay

namespace QED.FourLoop.GroupV.SetThree.Path.RowValues

/-- The columns of the rows 0 to 99. -/
theorem columns_test0 : allColumnsIn pathColumns value 0 100 = true := by decide +kernel

/-- The columns of the rows 100 to 199. -/
theorem columns_test1 : allColumnsIn pathColumns value 100 100 = true := by decide +kernel

/-- The columns of the rows 200 to 299. -/
theorem columns_test2 : allColumnsIn pathColumns value 200 100 = true := by decide +kernel

/-- The columns of the rows 300 to 399. -/
theorem columns_test3 : allColumnsIn pathColumns value 300 100 = true := by decide +kernel

/-- The columns of the rows 400 to 499. -/
theorem columns_test4 : allColumnsIn pathColumns value 400 100 = true := by decide +kernel

/-- The columns of the rows 500 to 599. -/
theorem columns_test5 : allColumnsIn pathColumns value 500 100 = true := by decide +kernel

/-- The columns of the rows 600 to 699. -/
theorem columns_test6 : allColumnsIn pathColumns value 600 100 = true := by decide +kernel

/-- The columns of the rows 700 to 795. -/
theorem columns_test7 : allColumnsIn pathColumns value 700 96 = true := by decide +kernel

/-- **Each stored row has only columns among the usual integrals.** -/
theorem exists_pathColumn_eq_value : ∀ i < 796, ∀ a < (value i).n,
    ∃ j, pathColumn j = columnAndPowers (value i).x a % 2 ^ 64 := fun i hi => by
  refine exists_pathColumn_eq ?_
  rcases (by omega : i < 100 ∨ (100 ≤ i ∧ i < 200) ∨ (200 ≤ i ∧ i < 300) ∨ (300 ≤ i ∧ i < 400) ∨
    (400 ≤ i ∧ i < 500) ∨ (500 ≤ i ∧ i < 600) ∨ (600 ≤ i ∧ i < 700) ∨ (700 ≤ i ∧ i < 796)) with
    h | h | h | h | h | h | h | h
  · exact columnsIn_of_all columns_test0 i i.zero_le h
  · exact columnsIn_of_all columns_test1 i h.1 h.2
  · exact columnsIn_of_all columns_test2 i h.1 h.2
  · exact columnsIn_of_all columns_test3 i h.1 h.2
  · exact columnsIn_of_all columns_test4 i h.1 h.2
  · exact columnsIn_of_all columns_test5 i h.1 h.2
  · exact columnsIn_of_all columns_test6 i h.1 h.2
  · exact columnsIn_of_all columns_test7 i h.1 h.2

end QED.FourLoop.GroupV.SetThree.Path.RowValues

end
