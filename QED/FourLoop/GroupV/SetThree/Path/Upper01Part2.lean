/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SetThree.Path.Upper01Data

/-!
# Eliminated rows of the path of set 3: rows 0, 375, 376, 379 and 438, part 2

The tests of the columns and of the rows in the parts 8 to 15 of the columns.
-/

public section

set_option linter.style.longLine false

namespace QED.FourLoop.GroupV.SetThree.Path.Upper01

open QED.Algebra.RatCert.Replay QED.FourLoop.GroupV.Path QED.FourLoop.GroupV.SetThree

/-- The columns of the part 8. -/
theorem columns8 : ColumnsTest vector relation 2943 1 1 83 (part 8) (start 8)
    (start 9) (used 8) (used 9) (used' 8) (used' 9) :=
  ⟨by decide +kernel, vectors8, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The rows in the columns of the part 8. -/
theorem rows8 : ∀ g < 5, rowHolds (params g) g (row g) (record 8 g) label (part 8) (start 8) =
    true := by decide +kernel

/-- The columns of the part 9. -/
theorem columns9 : ColumnsTest vector relation 2943 1 1 83 (part 9) (start 9)
    (start 10) (used 9) (used 10) (used' 9) (used' 10) :=
  ⟨by decide +kernel, vectors9, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The rows in the columns of the part 9. -/
theorem rows9 : ∀ g < 5, rowHolds (params g) g (row g) (record 9 g) label (part 9) (start 9) =
    true := by decide +kernel

/-- The columns of the part 10. -/
theorem columns10 : ColumnsTest vector relation 2943 1 1 83 (part 10) (start 10)
    (start 11) (used 10) (used 11) (used' 10) (used' 11) :=
  ⟨by decide +kernel, vectors10, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The rows in the columns of the part 10. -/
theorem rows10 : ∀ g < 5, rowHolds (params g) g (row g) (record 10 g) label (part 10) (start 10) =
    true := by decide +kernel

/-- The columns of the part 11. -/
theorem columns11 : ColumnsTest vector relation 2943 1 1 83 (part 11) (start 11)
    (start 12) (used 11) (used 12) (used' 11) (used' 12) :=
  ⟨by decide +kernel, vectors11, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The rows in the columns of the part 11. -/
theorem rows11 : ∀ g < 5, rowHolds (params g) g (row g) (record 11 g) label (part 11) (start 11) =
    true := by decide +kernel

/-- The columns of the part 12. -/
theorem columns12 : ColumnsTest vector relation 2943 1 1 83 (part 12) (start 12)
    (start 13) (used 12) (used 13) (used' 12) (used' 13) :=
  ⟨by decide +kernel, vectors12, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The rows in the columns of the part 12. -/
theorem rows12 : ∀ g < 5, rowHolds (params g) g (row g) (record 12 g) label (part 12) (start 12) =
    true := by decide +kernel

/-- The columns of the part 13. -/
theorem columns13 : ColumnsTest vector relation 2943 1 1 83 (part 13) (start 13)
    (start 14) (used 13) (used 14) (used' 13) (used' 14) :=
  ⟨by decide +kernel, vectors13, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The rows in the columns of the part 13. -/
theorem rows13 : ∀ g < 5, rowHolds (params g) g (row g) (record 13 g) label (part 13) (start 13) =
    true := by decide +kernel

/-- The columns of the part 14. -/
theorem columns14 : ColumnsTest vector relation 2943 1 1 83 (part 14) (start 14)
    (start 15) (used 14) (used 15) (used' 14) (used' 15) :=
  ⟨by decide +kernel, vectors14, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The rows in the columns of the part 14. -/
theorem rows14 : ∀ g < 5, rowHolds (params g) g (row g) (record 14 g) label (part 14) (start 14) =
    true := by decide +kernel

/-- The columns of the part 15. -/
theorem columns15 : ColumnsTest vector relation 2943 1 1 83 (part 15) (start 15)
    (start 16) (used 15) (used 16) (used' 15) (used' 16) :=
  ⟨by decide +kernel, vectors15, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The rows in the columns of the part 15. -/
theorem rows15 : ∀ g < 5, rowHolds (params g) g (row g) (record 15 g) label (part 15) (start 15) =
    true := by decide +kernel

end QED.FourLoop.GroupV.SetThree.Path.Upper01
