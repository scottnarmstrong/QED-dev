/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SetThree.Path.Upper01Data

/-!
# Eliminated rows of the path of set 3: rows 0, 375, 376, 379 and 438, part 1

The tests of the columns and of the rows in the parts 0 to 7 of the columns.
-/

public section

set_option linter.style.longLine false

namespace QED.FourLoop.GroupV.SetThree.Path.Upper01

open QED.Algebra.RatCert.Replay QED.FourLoop.GroupV.Path QED.FourLoop.GroupV.SetThree

/-- The columns of the part 0. -/
theorem columns0 : ColumnsTest vector relation 2943 1 1 83 (part 0) (start 0)
    (start 1) (used 0) (used 1) (used' 0) (used' 1) :=
  ⟨by decide +kernel, vectors0, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The rows in the columns of the part 0. -/
theorem rows0 : ∀ g < 5, rowHolds (params g) g (row g) (record 0 g) label (part 0) (start 0) =
    true := by decide +kernel

/-- The columns of the part 1. -/
theorem columns1 : ColumnsTest vector relation 2943 1 1 83 (part 1) (start 1)
    (start 2) (used 1) (used 2) (used' 1) (used' 2) :=
  ⟨by decide +kernel, vectors1, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The rows in the columns of the part 1. -/
theorem rows1 : ∀ g < 5, rowHolds (params g) g (row g) (record 1 g) label (part 1) (start 1) =
    true := by decide +kernel

/-- The columns of the part 2. -/
theorem columns2 : ColumnsTest vector relation 2943 1 1 83 (part 2) (start 2)
    (start 3) (used 2) (used 3) (used' 2) (used' 3) :=
  ⟨by decide +kernel, vectors2, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The rows in the columns of the part 2. -/
theorem rows2 : ∀ g < 5, rowHolds (params g) g (row g) (record 2 g) label (part 2) (start 2) =
    true := by decide +kernel

/-- The columns of the part 3. -/
theorem columns3 : ColumnsTest vector relation 2943 1 1 83 (part 3) (start 3)
    (start 4) (used 3) (used 4) (used' 3) (used' 4) :=
  ⟨by decide +kernel, vectors3, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The rows in the columns of the part 3. -/
theorem rows3 : ∀ g < 5, rowHolds (params g) g (row g) (record 3 g) label (part 3) (start 3) =
    true := by decide +kernel

/-- The columns of the part 4. -/
theorem columns4 : ColumnsTest vector relation 2943 1 1 83 (part 4) (start 4)
    (start 5) (used 4) (used 5) (used' 4) (used' 5) :=
  ⟨by decide +kernel, vectors4, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The rows in the columns of the part 4. -/
theorem rows4 : ∀ g < 5, rowHolds (params g) g (row g) (record 4 g) label (part 4) (start 4) =
    true := by decide +kernel

/-- The columns of the part 5. -/
theorem columns5 : ColumnsTest vector relation 2943 1 1 83 (part 5) (start 5)
    (start 6) (used 5) (used 6) (used' 5) (used' 6) :=
  ⟨by decide +kernel, vectors5, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The rows in the columns of the part 5. -/
theorem rows5 : ∀ g < 5, rowHolds (params g) g (row g) (record 5 g) label (part 5) (start 5) =
    true := by decide +kernel

/-- The columns of the part 6. -/
theorem columns6 : ColumnsTest vector relation 2943 1 1 83 (part 6) (start 6)
    (start 7) (used 6) (used 7) (used' 6) (used' 7) :=
  ⟨by decide +kernel, vectors6, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The rows in the columns of the part 6. -/
theorem rows6 : ∀ g < 5, rowHolds (params g) g (row g) (record 6 g) label (part 6) (start 6) =
    true := by decide +kernel

/-- The columns of the part 7. -/
theorem columns7 : ColumnsTest vector relation 2943 1 1 83 (part 7) (start 7)
    (start 8) (used 7) (used 8) (used' 7) (used' 8) :=
  ⟨by decide +kernel, vectors7, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The rows in the columns of the part 7. -/
theorem rows7 : ∀ g < 5, rowHolds (params g) g (row g) (record 7 g) label (part 7) (start 7) =
    true := by decide +kernel

end QED.FourLoop.GroupV.SetThree.Path.Upper01
