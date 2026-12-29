/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SetThree.Path.Upper24Data

/-!
# Eliminated rows of the path of set 3: row 360, part 2

The tests of the columns and of the rows in the parts 17 to 33 of the columns.
-/

public section

set_option linter.style.longLine false

namespace QED.FourLoop.GroupV.SetThree.Path.Upper24

open QED.Algebra.RatCert.Replay QED.FourLoop.GroupV.Path QED.FourLoop.GroupV.SetThree

/-- The columns of the part 17. -/
theorem columns17 : ColumnsTest vector relation 6841 2 1 95 (part 17) (start 17)
    (start 18) (used 17) (used 18) (used' 17) (used' 18) :=
  ⟨by decide +kernel, vectors17, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The rows in the columns of the part 17. -/
theorem rows17 : ∀ g < 1, rowHolds (params g) g (row g) (record 17 g) label (part 17) (start 17) =
    true := by decide +kernel

/-- The columns of the part 18. -/
theorem columns18 : ColumnsTest vector relation 6841 2 1 95 (part 18) (start 18)
    (start 19) (used 18) (used 19) (used' 18) (used' 19) :=
  ⟨by decide +kernel, vectors18, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The rows in the columns of the part 18. -/
theorem rows18 : ∀ g < 1, rowHolds (params g) g (row g) (record 18 g) label (part 18) (start 18) =
    true := by decide +kernel

/-- The columns of the part 19. -/
theorem columns19 : ColumnsTest vector relation 6841 2 1 95 (part 19) (start 19)
    (start 20) (used 19) (used 20) (used' 19) (used' 20) :=
  ⟨by decide +kernel, vectors19, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The rows in the columns of the part 19. -/
theorem rows19 : ∀ g < 1, rowHolds (params g) g (row g) (record 19 g) label (part 19) (start 19) =
    true := by decide +kernel

/-- The columns of the part 20. -/
theorem columns20 : ColumnsTest vector relation 6841 2 1 95 (part 20) (start 20)
    (start 21) (used 20) (used 21) (used' 20) (used' 21) :=
  ⟨by decide +kernel, vectors20, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The rows in the columns of the part 20. -/
theorem rows20 : ∀ g < 1, rowHolds (params g) g (row g) (record 20 g) label (part 20) (start 20) =
    true := by decide +kernel

/-- The columns of the part 21. -/
theorem columns21 : ColumnsTest vector relation 6841 2 1 95 (part 21) (start 21)
    (start 22) (used 21) (used 22) (used' 21) (used' 22) :=
  ⟨by decide +kernel, vectors21, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The rows in the columns of the part 21. -/
theorem rows21 : ∀ g < 1, rowHolds (params g) g (row g) (record 21 g) label (part 21) (start 21) =
    true := by decide +kernel

/-- The columns of the part 22. -/
theorem columns22 : ColumnsTest vector relation 6841 2 1 95 (part 22) (start 22)
    (start 23) (used 22) (used 23) (used' 22) (used' 23) :=
  ⟨by decide +kernel, vectors22, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The rows in the columns of the part 22. -/
theorem rows22 : ∀ g < 1, rowHolds (params g) g (row g) (record 22 g) label (part 22) (start 22) =
    true := by decide +kernel

/-- The columns of the part 23. -/
theorem columns23 : ColumnsTest vector relation 6841 2 1 95 (part 23) (start 23)
    (start 24) (used 23) (used 24) (used' 23) (used' 24) :=
  ⟨by decide +kernel, vectors23, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The rows in the columns of the part 23. -/
theorem rows23 : ∀ g < 1, rowHolds (params g) g (row g) (record 23 g) label (part 23) (start 23) =
    true := by decide +kernel

/-- The columns of the part 24. -/
theorem columns24 : ColumnsTest vector relation 6841 2 1 95 (part 24) (start 24)
    (start 25) (used 24) (used 25) (used' 24) (used' 25) :=
  ⟨by decide +kernel, vectors24, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The rows in the columns of the part 24. -/
theorem rows24 : ∀ g < 1, rowHolds (params g) g (row g) (record 24 g) label (part 24) (start 24) =
    true := by decide +kernel

/-- The columns of the part 25. -/
theorem columns25 : ColumnsTest vector relation 6841 2 1 95 (part 25) (start 25)
    (start 26) (used 25) (used 26) (used' 25) (used' 26) :=
  ⟨by decide +kernel, vectors25, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The rows in the columns of the part 25. -/
theorem rows25 : ∀ g < 1, rowHolds (params g) g (row g) (record 25 g) label (part 25) (start 25) =
    true := by decide +kernel

/-- The columns of the part 26. -/
theorem columns26 : ColumnsTest vector relation 6841 2 1 95 (part 26) (start 26)
    (start 27) (used 26) (used 27) (used' 26) (used' 27) :=
  ⟨by decide +kernel, vectors26, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The rows in the columns of the part 26. -/
theorem rows26 : ∀ g < 1, rowHolds (params g) g (row g) (record 26 g) label (part 26) (start 26) =
    true := by decide +kernel

/-- The columns of the part 27. -/
theorem columns27 : ColumnsTest vector relation 6841 2 1 95 (part 27) (start 27)
    (start 28) (used 27) (used 28) (used' 27) (used' 28) :=
  ⟨by decide +kernel, vectors27, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The rows in the columns of the part 27. -/
theorem rows27 : ∀ g < 1, rowHolds (params g) g (row g) (record 27 g) label (part 27) (start 27) =
    true := by decide +kernel

/-- The columns of the part 28. -/
theorem columns28 : ColumnsTest vector relation 6841 2 1 95 (part 28) (start 28)
    (start 29) (used 28) (used 29) (used' 28) (used' 29) :=
  ⟨by decide +kernel, vectors28, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The rows in the columns of the part 28. -/
theorem rows28 : ∀ g < 1, rowHolds (params g) g (row g) (record 28 g) label (part 28) (start 28) =
    true := by decide +kernel

/-- The columns of the part 29. -/
theorem columns29 : ColumnsTest vector relation 6841 2 1 95 (part 29) (start 29)
    (start 30) (used 29) (used 30) (used' 29) (used' 30) :=
  ⟨by decide +kernel, vectors29, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The rows in the columns of the part 29. -/
theorem rows29 : ∀ g < 1, rowHolds (params g) g (row g) (record 29 g) label (part 29) (start 29) =
    true := by decide +kernel

/-- The columns of the part 30. -/
theorem columns30 : ColumnsTest vector relation 6841 2 1 95 (part 30) (start 30)
    (start 31) (used 30) (used 31) (used' 30) (used' 31) :=
  ⟨by decide +kernel, vectors30, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The rows in the columns of the part 30. -/
theorem rows30 : ∀ g < 1, rowHolds (params g) g (row g) (record 30 g) label (part 30) (start 30) =
    true := by decide +kernel

/-- The columns of the part 31. -/
theorem columns31 : ColumnsTest vector relation 6841 2 1 95 (part 31) (start 31)
    (start 32) (used 31) (used 32) (used' 31) (used' 32) :=
  ⟨by decide +kernel, vectors31, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The rows in the columns of the part 31. -/
theorem rows31 : ∀ g < 1, rowHolds (params g) g (row g) (record 31 g) label (part 31) (start 31) =
    true := by decide +kernel

/-- The columns of the part 32. -/
theorem columns32 : ColumnsTest vector relation 6841 2 1 95 (part 32) (start 32)
    (start 33) (used 32) (used 33) (used' 32) (used' 33) :=
  ⟨by decide +kernel, vectors32, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The rows in the columns of the part 32. -/
theorem rows32 : ∀ g < 1, rowHolds (params g) g (row g) (record 32 g) label (part 32) (start 32) =
    true := by decide +kernel

/-- The columns of the part 33. -/
theorem columns33 : ColumnsTest vector relation 6841 2 1 95 (part 33) (start 33)
    (start 34) (used 33) (used 34) (used' 33) (used' 34) :=
  ⟨by decide +kernel, vectors33, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The rows in the columns of the part 33. -/
theorem rows33 : ∀ g < 1, rowHolds (params g) g (row g) (record 33 g) label (part 33) (start 33) =
    true := by decide +kernel

end QED.FourLoop.GroupV.SetThree.Path.Upper24
