/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SetThree.Path.Upper24Part1
public import QED.FourLoop.GroupV.SetThree.Path.Upper24Part2

/-!
# Eliminated rows of the path of set 3: row 360

The tests of the relations and the end of the test. The data are in `Upper24Data.lean`, the tests
of the columns in the parts.
-/

public section

set_option linter.style.longLine false

namespace QED.FourLoop.GroupV.SetThree.Path.Upper24

open QED.Algebra.RatCert.Replay QED.FourLoop.GroupV.Path QED.FourLoop.GroupV.SetThree

/-- The relations of the list 0 are true. -/
theorem relations0 : RelationsTest Common.templates UpperCommon.changes Common.zeroSectors label
    relation (sources 0) (first 0) (first 1) :=
  ⟨by decide +kernel, table0, labels0, by decide +kernel⟩

/-- The relations of the list 1 are true. -/
theorem relations1 : RelationsTest Common.templates UpperCommon.changes Common.zeroSectors label
    relation (sources 1) (first 1) (first 2) :=
  ⟨by decide +kernel, table1, labels1, by decide +kernel⟩

/-- The relations of the list 2 are true. -/
theorem relations2 : RelationsTest Common.templates UpperCommon.changes Common.zeroSectors label
    relation (sources 2) (first 2) (first 3) :=
  ⟨by decide +kernel, table2, labels2, by decide +kernel⟩

/-- The relations of the list 3 are true. -/
theorem relations3 : RelationsTest Common.templates UpperCommon.changes Common.zeroSectors label
    relation (sources 3) (first 3) (first 4) :=
  ⟨by decide +kernel, table3, labels3, by decide +kernel⟩

/-- **All relations are true.** -/
theorem relations : ∀ k < 4, RelationsTest Common.templates UpperCommon.changes Common.zeroSectors
    label relation (sources k) (first k) (first (k + 1)) := by
  intro k hk
  interval_cases k
  · exact relations0
  · exact relations1
  · exact relations2
  · exact relations3

/-- The lists have all relations. -/
theorem first_eq : first 0 = 0 ∧ first 4 = 6841 := by decide +kernel

/-- The shape of the rows. -/
theorem shape : ∀ g < 1, rowShape 2 1 95 (params g) label (start 34) (row g) = true := by
  decide +kernel

/-- The multipliers are small. -/
theorem multipliers : ∀ g < 1, ∀ i ≤ 6841 / 200,
    multipliersSmall (params g) g vector (200 * i) 200 = true := by decide +kernel

/-- The labels increase. -/
theorem keys : ∀ j < 34, keysIncreasing label (low (j + 1)) (start (j + 1) - start j) (start j)
    (low j) = true := by decide +kernel

/-- All positive terms of the relations are used. -/
theorem allUsed : used 34 = entryCount (fun r => (relation r).p) 6841 0 := by decide +kernel

/-- All negative terms of the relations are used. -/
theorem allUsed' : used' 34 = entryCount (fun r => (relation r).n) 6841 0 := by decide +kernel

/-- **The rows are eliminated.** -/
theorem upper : UpperTest label vector relation 6841 2 1 95 params 1 row 34 part record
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
    · exact columns16
    · exact columns17
    · exact columns18
    · exact columns19
    · exact columns20
    · exact columns21
    · exact columns22
    · exact columns23
    · exact columns24
    · exact columns25
    · exact columns26
    · exact columns27
    · exact columns28
    · exact columns29
    · exact columns30
    · exact columns31
    · exact columns32
    · exact columns33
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
    · exact rows16 g hg
    · exact rows17 g hg
    · exact rows18 g hg
    · exact rows19 g hg
    · exact rows20 g hg
    · exact rows21 g hg
    · exact rows22 g hg
    · exact rows23 g hg
    · exact rows24 g hg
    · exact rows25 g hg
    · exact rows26 g hg
    · exact rows27 g hg
    · exact rows28 g hg
    · exact rows29 g hg
    · exact rows30 g hg
    · exact rows31 g hg
    · exact rows32 g hg
    · exact rows33 g hg
  first := by decide +kernel
  allUsed := allUsed
  allUsed' := allUsed'

/-- The row 360. -/
theorem side0 : sidesAgree (params 0) (pathRow 360) (row 0).side = true := by decide +kernel

end QED.FourLoop.GroupV.SetThree.Path.Upper24
