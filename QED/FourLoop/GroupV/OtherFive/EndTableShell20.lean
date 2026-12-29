/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.OtherFive.EndChecks

/-!
# The functions of the other five sets that converge on the mass shell, part 20

* `squareRows4`: the rows of the checks, with their theorem.
-/

@[expose] public section

open QED.DimReg.GaussCert QED.FourLoop.Ends

namespace QED.FourLoop.GroupV.OtherFive

/-- Rows of functions with a squared numerator that converge on the mass shell. -/
def squareRows4 : List (ℕ × Lab × Flat) := [
  (844, ⟨4, 1, some 11, [(1, [(3, -2), (9, 2)]), (1, [(2, -2), (8, 2), (10, -2)]), (2, [(0, -2),
    (5, 2)])], [(2, [(6, 1)]), (2, [(1, 1), (7, 1), (9, -1)])]⟩, ⟨⟨4, [⟨0, 4, false, false⟩, ⟨1, 4,
    false, false⟩, ⟨2, 4, false, false⟩, ⟨3, 4, false, false⟩, ⟨4, 4, true, false⟩, ⟨5, 4, true,
    false⟩, ⟨6, 4, true, false⟩, ⟨7, 4, true, false⟩, ⟨8, 4, true, false⟩, ⟨9, 4, true, false⟩,
    ⟨10, 4, true, false⟩], 1, [(1, 520), (1, 1284), (2, 33), (2, 64), (2, 642)]⟩, [(1, 4, 8), (2,
    4, 8), (4, 4, 8), (8, 4, 8), (16, 4, 4), (32, 4, 4), (64, 4, 4), (128, 4, 4), (256, 4, 4),
    (512, 4, 4), (1024, 4, 4)], 2047, 0, 2032, 15, 8, 32⟩),
  (845, ⟨4, 1, some 11, [(1, [(1, 2)]), (1, [(3, -2), (9, 2)]), (1, [(4, -2), (5, 2)]), (1, [(2,
    -2), (3, -2), (8, 2)])], [(1, [(6, 1), (10, 1)]), (1, [(0, 1), (2, 1), (9, 1)]), (1, [(7, 1)]),
    (1, [(0, 1), (8, 1)])]⟩, ⟨⟨4, [⟨0, 4, false, false⟩, ⟨1, 4, false, false⟩, ⟨2, 4, false,
    false⟩, ⟨3, 4, false, false⟩, ⟨4, 4, true, false⟩, ⟨5, 4, true, false⟩, ⟨6, 4, true, false⟩,
    ⟨7, 4, true, false⟩, ⟨8, 4, true, false⟩, ⟨9, 4, true, false⟩, ⟨10, 4, true, false⟩], 1, [(1,
    2), (1, 520), (1, 48), (1, 268), (1, 1088), (1, 517), (1, 128), (1, 257)]⟩, [(1, 4, 8), (2, 4,
    8), (4, 4, 8), (8, 4, 8), (16, 4, 4), (32, 4, 4), (64, 4, 4), (128, 4, 4), (256, 4, 4), (512,
    4, 4), (1024, 4, 4)], 2047, 0, 2032, 15, 8, 32⟩)]

/-- All rows of this list pass their check. -/
theorem squareRows4_ok : squareRows4.all squareRow = true := by decide +kernel

end QED.FourLoop.GroupV.OtherFive
