/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SetThree.Path.Upper01Part1
public import QED.FourLoop.GroupV.SetThree.Path.Upper01Part2

/-!
# Eliminated rows of the path of set 3: rows 0, 375, 376, 379 and 438

The tests of the relations and the end of the test. The data are in `Upper01Data.lean`, the tests
of the columns in the parts.
-/

public section

set_option linter.style.longLine false

namespace QED.FourLoop.GroupV.SetThree.Path.Upper01

open QED.Algebra.RatCert.Replay QED.FourLoop.GroupV.Path QED.FourLoop.GroupV.SetThree

/-- The relations of the list 0 are true. -/
theorem relations0 : RelationsTest Common.templates UpperCommon.changes Common.zeroSectors label
    relation (sources 0) (first 0) (first 1) :=
  ⟨by decide +kernel, table0, labels0, by decide +kernel⟩

/-- The relations of the list 1 are true. -/
theorem relations1 : RelationsTest Common.templates UpperCommon.changes Common.zeroSectors label
    relation (sources 1) (first 1) (first 2) :=
  ⟨by decide +kernel, table1, labels1, by decide +kernel⟩

/-- **All relations are true.** -/
theorem relations : ∀ k < 2, RelationsTest Common.templates UpperCommon.changes Common.zeroSectors
    label relation (sources k) (first k) (first (k + 1)) := by
  intro k hk
  interval_cases k
  · exact relations0
  · exact relations1

/-- The lists have all relations. -/
theorem first_eq : first 0 = 0 ∧ first 2 = 2943 := by decide +kernel

/-- The shape of the rows. -/
theorem shape : ∀ g < 5, rowShape 1 1 83 (params g) label (start 16) (row g) = true := by
  decide +kernel

/-- The multipliers are small. -/
theorem multipliers : ∀ g < 5, ∀ i ≤ 2943 / 200,
    multipliersSmall (params g) g vector (200 * i) 200 = true := by decide +kernel

/-- The labels increase. -/
theorem keys : ∀ j < 16, keysIncreasing label (low (j + 1)) (start (j + 1) - start j) (start j)
    (low j) = true := by decide +kernel

/-- All positive terms of the relations are used. -/
theorem allUsed : used 16 = entryCount (fun r => (relation r).p) 2943 0 := by decide +kernel

/-- All negative terms of the relations are used. -/
theorem allUsed' : used' 16 = entryCount (fun r => (relation r).n) 2943 0 := by decide +kernel

/-- **The rows are eliminated.** -/
theorem upper : UpperTest label vector relation 2943 1 1 83 params 5 row 16 part record
    low start used used' where
  shape := shape
  multipliers := multipliers
  keys := keys
  low_le := by decide +kernel
  columns j hj := by
    interval_cases j
    · exact columns0
    · exact columns1
    · exact columns2
    · exact columns3
    · exact columns4
    · exact columns5
    · exact columns6
    · exact columns7
    · exact columns8
    · exact columns9
    · exact columns10
    · exact columns11
    · exact columns12
    · exact columns13
    · exact columns14
    · exact columns15
  rows g hg j hj := by
    interval_cases j
    · exact rows0 g hg
    · exact rows1 g hg
    · exact rows2 g hg
    · exact rows3 g hg
    · exact rows4 g hg
    · exact rows5 g hg
    · exact rows6 g hg
    · exact rows7 g hg
    · exact rows8 g hg
    · exact rows9 g hg
    · exact rows10 g hg
    · exact rows11 g hg
    · exact rows12 g hg
    · exact rows13 g hg
    · exact rows14 g hg
    · exact rows15 g hg
  first := by decide +kernel
  allUsed := allUsed
  allUsed' := allUsed'

/-- The row 0. -/
theorem side0 : sidesAgree (params 0) (pathRow 0) (row 0).side = true := by decide +kernel

/-- The row 375. -/
theorem side1 : sidesAgree (params 1) (pathRow 375) (row 1).side = true := by decide +kernel

/-- The row 376. -/
theorem side2 : sidesAgree (params 2) (pathRow 376) (row 2).side = true := by decide +kernel

/-- The row 379. -/
theorem side3 : sidesAgree (params 3) (pathRow 379) (row 3).side = true := by decide +kernel

/-- The row 438. -/
theorem side4 : sidesAgree (params 4) (pathRow 438) (row 4).side = true := by decide +kernel

end QED.FourLoop.GroupV.SetThree.Path.Upper01
