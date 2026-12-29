/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.OtherFive.EndChecks

/-!
# The functions of the other five sets that converge on the mass shell, part 18

* `shellRows35`, `squareRows1`: the rows of the checks, each list with its theorem.
-/

@[expose] public section

open QED.DimReg.GaussCert QED.FourLoop.Ends

namespace QED.FourLoop.GroupV.OtherFive

/-- Rows of functions that converge on the mass shell. -/
def shellRows35 : List (ℕ × Lab × Flat) := [
  (853, ⟨4, 1, some 11, [(1, [(0, 2)]), (1, [(4, 2)])], [(2, [(8, 1)])]⟩, ⟨⟨4, [⟨0, 4, false,
    false⟩, ⟨1, 4, false, false⟩, ⟨2, 4, false, false⟩, ⟨3, 4, false, false⟩, ⟨4, 8, true, false⟩,
    ⟨5, 4, true, false⟩, ⟨6, 4, true, false⟩, ⟨7, 4, true, false⟩, ⟨8, 4, true, false⟩, ⟨9, 4,
    true, false⟩, ⟨10, 4, true, false⟩], 1, [(1, 1), (1, 16), (2, 256)]⟩, [(1, 4, 8), (2, 4, 8),
    (4, 4, 8), (8, 4, 8), (16, 8, 8), (32, 4, 4), (64, 4, 4), (128, 4, 4), (256, 4, 4), (512, 4,
    4), (1024, 4, 4)], 2047, 0, 2032, 15, 8, 32⟩),
  (854, ⟨4, 1, some 11, [(2, [(10, 2)])], [(2, [(4, -1), (7, 1)])]⟩, ⟨⟨4, [⟨0, 4, false, false⟩,
    ⟨1, 4, false, false⟩, ⟨2, 4, false, false⟩, ⟨3, 4, false, false⟩, ⟨4, 4, true, false⟩, ⟨5, 8,
    true, false⟩, ⟨6, 4, true, false⟩, ⟨7, 4, true, false⟩, ⟨8, 4, true, false⟩, ⟨9, 4, true,
    false⟩, ⟨10, 4, true, false⟩], 1, [(2, 1024), (2, 144)]⟩, [(1, 4, 8), (2, 4, 8), (4, 4, 8), (8,
    4, 8), (16, 4, 4), (32, 8, 8), (64, 4, 4), (128, 4, 4), (256, 4, 4), (512, 4, 4), (1024, 4,
    4)], 2047, 0, 2032, 15, 8, 32⟩),
  (855, ⟨4, 1, some 11, [(2, [(0, 2)])], [(2, [(2, 1)])]⟩, ⟨⟨4, [⟨0, 4, false, false⟩, ⟨1, 4,
    false, false⟩, ⟨2, 4, false, false⟩, ⟨3, 4, false, false⟩, ⟨4, 4, true, false⟩, ⟨5, 8, true,
    false⟩, ⟨6, 4, true, false⟩, ⟨7, 4, true, false⟩, ⟨8, 4, true, false⟩, ⟨9, 4, true, false⟩,
    ⟨10, 4, true, false⟩], 1, [(2, 1), (2, 4)]⟩, [(1, 4, 8), (2, 4, 8), (4, 4, 8), (8, 4, 8), (16,
    4, 4), (32, 8, 8), (64, 4, 4), (128, 4, 4), (256, 4, 4), (512, 4, 4), (1024, 4, 4)], 2047, 0,
    2032, 15, 8, 32⟩),
  (856, ⟨4, 1, some 11, [(1, [(2, 2), (5, 2)]), (1, [(0, 2), (7, 2), (8, -2), (10, 2)])], [(2, [(1,
    -1), (7, 1)])]⟩, ⟨⟨4, [⟨0, 4, false, false⟩, ⟨1, 4, false, false⟩, ⟨2, 4, false, false⟩, ⟨3, 4,
    false, false⟩, ⟨4, 4, true, false⟩, ⟨5, 4, true, false⟩, ⟨6, 4, true, false⟩, ⟨7, 8, true,
    false⟩, ⟨8, 4, true, false⟩, ⟨9, 4, true, false⟩, ⟨10, 4, true, false⟩], 1, [(1, 36), (1,
    1409), (2, 130)]⟩, [(1, 4, 8), (2, 4, 8), (4, 4, 8), (8, 4, 8), (16, 4, 4), (32, 4, 4), (64, 4,
    4), (128, 8, 8), (256, 4, 4), (512, 4, 4), (1024, 4, 4)], 2047, 0, 2032, 15, 8, 32⟩)]

/-- All rows of this list pass their check. -/
theorem shellRows35_ok : shellRows35.all shellRow = true := by decide +kernel

/-- Rows of functions with a squared numerator that converge on the mass shell. -/
def squareRows1 : List (ℕ × Lab × Flat) := [
  (825, ⟨4, 1, some 11, [(1, [(4, 2), (8, 2)]), (1, [(5, 2), (9, 2)]), (1, [(2, 2), (3, 2), (5,
    2)]), (1, [(0, 2), (1, 2), (2, 2), (10, 2)])], [(2, [(7, 1)]), (1, [(0, 1), (8, 1)]), (1, [(1,
    1), (4, 1), (9, 1)])]⟩, ⟨⟨4, [⟨0, 4, false, false⟩, ⟨1, 4, false, false⟩, ⟨2, 4, false, false⟩,
    ⟨3, 4, false, false⟩, ⟨4, 4, true, false⟩, ⟨5, 4, true, false⟩, ⟨6, 4, true, false⟩, ⟨7, 4,
    true, false⟩, ⟨8, 4, true, false⟩, ⟨9, 4, true, false⟩, ⟨10, 4, true, false⟩], 1, [(1, 272),
    (1, 544), (1, 44), (1, 1031), (2, 128), (1, 257), (1, 530)]⟩, [(1, 4, 8), (2, 4, 8), (4, 4, 8),
    (8, 4, 8), (16, 4, 4), (32, 4, 4), (64, 4, 4), (128, 4, 4), (256, 4, 4), (512, 4, 4), (1024, 4,
    4)], 2047, 0, 2032, 15, 8, 32⟩),
  (826, ⟨4, 1, some 11, [(1, [(2, 2), (5, 2)]), (1, [(3, -2), (7, 2)]), (2, [(0, 2), (1, 2), (2,
    2)])], [(2, [(8, 1)]), (1, [(0, -1), (5, 1), (9, 1)]), (1, [(4, -1), (6, 1), (10, 1)])]⟩, ⟨⟨4,
    [⟨0, 4, false, false⟩, ⟨1, 4, false, false⟩, ⟨2, 4, false, false⟩, ⟨3, 4, false, false⟩, ⟨4, 4,
    true, false⟩, ⟨5, 4, true, false⟩, ⟨6, 4, true, false⟩, ⟨7, 4, true, false⟩, ⟨8, 4, true,
    false⟩, ⟨9, 4, true, false⟩, ⟨10, 4, true, false⟩], 1, [(1, 36), (1, 136), (2, 7), (2, 256),
    (1, 545), (1, 1104)]⟩, [(1, 4, 8), (2, 4, 8), (4, 4, 8), (8, 4, 8), (16, 4, 4), (32, 4, 4),
    (64, 4, 4), (128, 4, 4), (256, 4, 4), (512, 4, 4), (1024, 4, 4)], 2047, 0, 2032, 15, 8, 32⟩),
  (829, ⟨4, 1, some 11, [(1, [(0, 2), (1, 2)]), (1, [(2, -2), (6, 2)]), (1, [(5, 2)]), (1, [(3,
    -2), (4, 2), (9, 2)])], [(1, [(7, 1), (10, 1)]), (1, [(4, -1), (6, 1), (10, 1)]), (1, [(8,
    1)]), (1, [(3, 1), (7, 1)])]⟩, ⟨⟨4, [⟨0, 4, false, false⟩, ⟨1, 4, false, false⟩, ⟨2, 4, false,
    false⟩, ⟨3, 4, false, false⟩, ⟨4, 4, true, false⟩, ⟨5, 4, true, false⟩, ⟨6, 4, true, false⟩,
    ⟨7, 4, true, false⟩, ⟨8, 4, true, false⟩, ⟨9, 4, true, false⟩, ⟨10, 4, true, false⟩], 1, [(1,
    3), (1, 68), (1, 32), (1, 536), (1, 1152), (1, 1104), (1, 256), (1, 136)]⟩, [(1, 4, 8), (2, 4,
    8), (4, 4, 8), (8, 4, 8), (16, 4, 4), (32, 4, 4), (64, 4, 4), (128, 4, 4), (256, 4, 4), (512,
    4, 4), (1024, 4, 4)], 2047, 0, 2032, 15, 8, 32⟩),
  (830, ⟨4, 1, some 11, [(1, [(0, 2)]), (1, [(2, 2), (5, 2), (7, -2)]), (1, [(6, 2), (7, -2)]), (1,
    [(6, 2), (8, -2), (10, 2)])], [(1, [(2, -1), (8, 1)]), (1, [(3, 1), (4, -1), (5, 1)]), (1, [(9,
    1)]), (1, [(1, 1), (3, 1)])]⟩, ⟨⟨4, [⟨0, 4, false, false⟩, ⟨1, 4, false, false⟩, ⟨2, 4, false,
    false⟩, ⟨3, 4, false, false⟩, ⟨4, 4, true, false⟩, ⟨5, 4, true, false⟩, ⟨6, 4, true, false⟩,
    ⟨7, 4, true, false⟩, ⟨8, 4, true, false⟩, ⟨9, 4, true, false⟩, ⟨10, 4, true, false⟩], 1, [(1,
    1), (1, 164), (1, 192), (1, 1344), (1, 260), (1, 56), (1, 512), (1, 10)]⟩, [(1, 4, 8), (2, 4,
    8), (4, 4, 8), (8, 4, 8), (16, 4, 4), (32, 4, 4), (64, 4, 4), (128, 4, 4), (256, 4, 4), (512,
    4, 4), (1024, 4, 4)], 2047, 0, 2032, 15, 8, 32⟩),
  (831, ⟨4, 1, some 11, [(1, [(0, -2), (5, 2)]), (1, [(2, -2), (7, 2)]), (1, [(1, 2)]), (1, [(9,
    2), (10, -2)])], [(1, [(2, 1), (5, 1)]), (1, [(3, -1), (4, 1), (8, 1)]), (1, [(6, 1)]), (1,
    [(0, 1), (7, 1)])]⟩, ⟨⟨4, [⟨0, 4, false, false⟩, ⟨1, 4, false, false⟩, ⟨2, 4, false, false⟩,
    ⟨3, 4, false, false⟩, ⟨4, 4, true, false⟩, ⟨5, 4, true, false⟩, ⟨6, 4, true, false⟩, ⟨7, 4,
    true, false⟩, ⟨8, 4, true, false⟩, ⟨9, 4, true, false⟩, ⟨10, 4, true, false⟩], 1, [(1, 33), (1,
    132), (1, 2), (1, 1536), (1, 36), (1, 280), (1, 64), (1, 129)]⟩, [(1, 4, 8), (2, 4, 8), (4, 4,
    8), (8, 4, 8), (16, 4, 4), (32, 4, 4), (64, 4, 4), (128, 4, 4), (256, 4, 4), (512, 4, 4),
    (1024, 4, 4)], 2047, 0, 2032, 15, 8, 32⟩)]

/-- All rows of this list pass their check. -/
theorem squareRows1_ok : squareRows1.all squareRow = true := by decide +kernel

end QED.FourLoop.GroupV.OtherFive
