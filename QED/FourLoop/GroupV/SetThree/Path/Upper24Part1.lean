/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SetThree.Path.Upper24Data

/-!
# Eliminated rows of the path of set 3: row 360, part 1

The tests of the columns and of the rows in the parts 0 to 16 of the columns.
-/

public section

set_option linter.style.longLine false

namespace QED.FourLoop.GroupV.SetThree.Path.Upper24

open QED.Algebra.RatCert.Replay QED.FourLoop.GroupV.Path QED.FourLoop.GroupV.SetThree

/-- The columns of the part 0. -/
theorem columns0 : ColumnsTest vector relation 6841 2 1 95 (part 0) (start 0)
    (start 1) (used 0) (used 1) (used' 0) (used' 1) :=
  ⟨by decide +kernel, vectors0, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The rows in the columns of the part 0. -/
theorem rows0 : ∀ g < 1, rowHolds (params g) g (row g) (record 0 g) label (part 0) (start 0) =
    true := by decide +kernel

/-- The columns of the part 1. -/
theorem columns1 : ColumnsTest vector relation 6841 2 1 95 (part 1) (start 1)
    (start 2) (used 1) (used 2) (used' 1) (used' 2) :=
  ⟨by decide +kernel, vectors1, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The rows in the columns of the part 1. -/
theorem rows1 : ∀ g < 1, rowHolds (params g) g (row g) (record 1 g) label (part 1) (start 1) =
    true := by decide +kernel

/-- The columns of the part 2. -/
theorem columns2 : ColumnsTest vector relation 6841 2 1 95 (part 2) (start 2)
    (start 3) (used 2) (used 3) (used' 2) (used' 3) :=
  ⟨by decide +kernel, vectors2, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The rows in the columns of the part 2. -/
theorem rows2 : ∀ g < 1, rowHolds (params g) g (row g) (record 2 g) label (part 2) (start 2) =
    true := by decide +kernel

/-- The columns of the part 3. -/
theorem columns3 : ColumnsTest vector relation 6841 2 1 95 (part 3) (start 3)
    (start 4) (used 3) (used 4) (used' 3) (used' 4) :=
  ⟨by decide +kernel, vectors3, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The rows in the columns of the part 3. -/
theorem rows3 : ∀ g < 1, rowHolds (params g) g (row g) (record 3 g) label (part 3) (start 3) =
    true := by decide +kernel

/-- The columns of the part 4. -/
theorem columns4 : ColumnsTest vector relation 6841 2 1 95 (part 4) (start 4)
    (start 5) (used 4) (used 5) (used' 4) (used' 5) :=
  ⟨by decide +kernel, vectors4, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The rows in the columns of the part 4. -/
theorem rows4 : ∀ g < 1, rowHolds (params g) g (row g) (record 4 g) label (part 4) (start 4) =
    true := by decide +kernel

/-- The columns of the part 5. -/
theorem columns5 : ColumnsTest vector relation 6841 2 1 95 (part 5) (start 5)
    (start 6) (used 5) (used 6) (used' 5) (used' 6) :=
  ⟨by decide +kernel, vectors5, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The rows in the columns of the part 5. -/
theorem rows5 : ∀ g < 1, rowHolds (params g) g (row g) (record 5 g) label (part 5) (start 5) =
    true := by decide +kernel

/-- The columns of the part 6. -/
theorem columns6 : ColumnsTest vector relation 6841 2 1 95 (part 6) (start 6)
    (start 7) (used 6) (used 7) (used' 6) (used' 7) :=
  ⟨by decide +kernel, vectors6, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The rows in the columns of the part 6. -/
theorem rows6 : ∀ g < 1, rowHolds (params g) g (row g) (record 6 g) label (part 6) (start 6) =
    true := by decide +kernel

/-- The columns of the part 7. -/
theorem columns7 : ColumnsTest vector relation 6841 2 1 95 (part 7) (start 7)
    (start 8) (used 7) (used 8) (used' 7) (used' 8) :=
  ⟨by decide +kernel, vectors7, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The rows in the columns of the part 7. -/
theorem rows7 : ∀ g < 1, rowHolds (params g) g (row g) (record 7 g) label (part 7) (start 7) =
    true := by decide +kernel

/-- The columns of the part 8. -/
theorem columns8 : ColumnsTest vector relation 6841 2 1 95 (part 8) (start 8)
    (start 9) (used 8) (used 9) (used' 8) (used' 9) :=
  ⟨by decide +kernel, vectors8, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The rows in the columns of the part 8. -/
theorem rows8 : ∀ g < 1, rowHolds (params g) g (row g) (record 8 g) label (part 8) (start 8) =
    true := by decide +kernel

/-- The columns of the part 9. -/
theorem columns9 : ColumnsTest vector relation 6841 2 1 95 (part 9) (start 9)
    (start 10) (used 9) (used 10) (used' 9) (used' 10) :=
  ⟨by decide +kernel, vectors9, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The rows in the columns of the part 9. -/
theorem rows9 : ∀ g < 1, rowHolds (params g) g (row g) (record 9 g) label (part 9) (start 9) =
    true := by decide +kernel

/-- The columns of the part 10. -/
theorem columns10 : ColumnsTest vector relation 6841 2 1 95 (part 10) (start 10)
    (start 11) (used 10) (used 11) (used' 10) (used' 11) :=
  ⟨by decide +kernel, vectors10, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The rows in the columns of the part 10. -/
theorem rows10 : ∀ g < 1, rowHolds (params g) g (row g) (record 10 g) label (part 10) (start 10) =
    true := by decide +kernel

/-- The columns of the part 11. -/
theorem columns11 : ColumnsTest vector relation 6841 2 1 95 (part 11) (start 11)
    (start 12) (used 11) (used 12) (used' 11) (used' 12) :=
  ⟨by decide +kernel, vectors11, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The rows in the columns of the part 11. -/
theorem rows11 : ∀ g < 1, rowHolds (params g) g (row g) (record 11 g) label (part 11) (start 11) =
    true := by decide +kernel

/-- The columns of the part 12. -/
theorem columns12 : ColumnsTest vector relation 6841 2 1 95 (part 12) (start 12)
    (start 13) (used 12) (used 13) (used' 12) (used' 13) :=
  ⟨by decide +kernel, vectors12, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The rows in the columns of the part 12. -/
theorem rows12 : ∀ g < 1, rowHolds (params g) g (row g) (record 12 g) label (part 12) (start 12) =
    true := by decide +kernel

/-- The columns of the part 13. -/
theorem columns13 : ColumnsTest vector relation 6841 2 1 95 (part 13) (start 13)
    (start 14) (used 13) (used 14) (used' 13) (used' 14) :=
  ⟨by decide +kernel, vectors13, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The rows in the columns of the part 13. -/
theorem rows13 : ∀ g < 1, rowHolds (params g) g (row g) (record 13 g) label (part 13) (start 13) =
    true := by decide +kernel

/-- The columns of the part 14. -/
theorem columns14 : ColumnsTest vector relation 6841 2 1 95 (part 14) (start 14)
    (start 15) (used 14) (used 15) (used' 14) (used' 15) :=
  ⟨by decide +kernel, vectors14, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The rows in the columns of the part 14. -/
theorem rows14 : ∀ g < 1, rowHolds (params g) g (row g) (record 14 g) label (part 14) (start 14) =
    true := by decide +kernel

/-- The columns of the part 15. -/
theorem columns15 : ColumnsTest vector relation 6841 2 1 95 (part 15) (start 15)
    (start 16) (used 15) (used 16) (used' 15) (used' 16) :=
  ⟨by decide +kernel, vectors15, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The rows in the columns of the part 15. -/
theorem rows15 : ∀ g < 1, rowHolds (params g) g (row g) (record 15 g) label (part 15) (start 15) =
    true := by decide +kernel

/-- The columns of the part 16. -/
theorem columns16 : ColumnsTest vector relation 6841 2 1 95 (part 16) (start 16)
    (start 17) (used 16) (used 17) (used' 16) (used' 17) :=
  ⟨by decide +kernel, vectors16, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The rows in the columns of the part 16. -/
theorem rows16 : ∀ g < 1, rowHolds (params g) g (row g) (record 16 g) label (part 16) (start 16) =
    true := by decide +kernel

end QED.FourLoop.GroupV.SetThree.Path.Upper24
