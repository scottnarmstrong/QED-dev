/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.OtherFive.EndChecks

/-!
# The functions of the other five sets that converge on the mass shell, part 16

* `shellRows31`, `shellRows32`: the rows of the checks, each list with its theorem.
-/

@[expose] public section

open QED.DimReg.GaussCert QED.FourLoop.Ends

namespace QED.FourLoop.GroupV.OtherFive

/-- Rows of functions that converge on the mass shell. -/
def shellRows31 : List (ℕ × Lab × Flat) := [
  (812, ⟨16, 4, none, [], []⟩, ⟨⟨16, [⟨0, 16, false, false⟩, ⟨1, 16, false, false⟩, ⟨2, 16, false,
    false⟩, ⟨3, 16, false, false⟩, ⟨4, 16, true, false⟩, ⟨5, 32, true, false⟩, ⟨6, 16, true,
    false⟩, ⟨7, 16, true, false⟩, ⟨8, 16, true, false⟩, ⟨9, 16, true, false⟩], 4, []⟩, [(1, 16,
    32), (2, 16, 32), (4, 16, 32), (8, 16, 32), (16, 16, 16), (32, 32, 32), (64, 16, 16), (128, 16,
    16), (256, 16, 16), (512, 16, 16)], 1023, 0, 1008, 15, 32, 128⟩),
  (813, ⟨4, 1, some 11, [(1, [(0, 2)]), (1, [(4, 2)])], [(1, [(2, -1), (7, 1)]), (1, [(3, -1), (8,
    1), (10, -1)])]⟩, ⟨⟨4, [⟨0, 4, false, false⟩, ⟨1, 4, false, false⟩, ⟨2, 4, false, false⟩, ⟨3,
    4, false, false⟩, ⟨4, 4, true, false⟩, ⟨5, 4, true, false⟩, ⟨6, 4, true, false⟩, ⟨7, 4, true,
    false⟩, ⟨8, 8, true, false⟩, ⟨10, 4, true, false⟩], 1, [(1, 1), (1, 16), (1, 132), (1, 1288)]⟩,
    [(1, 4, 8), (2, 4, 8), (4, 4, 8), (8, 4, 8), (16, 4, 4), (32, 4, 4), (64, 4, 4), (128, 4, 4),
    (256, 8, 8), (1024, 4, 4)], 1535, 0, 1520, 15, 8, 32⟩),
  (814, ⟨4, 1, some 11, [(1, [(0, 2)]), (1, [(5, 2), (9, -2), (10, 2)])], [(1, [(1, 1)]), (1, [(2,
    -1), (3, -1), (4, -1), (7, 1)])]⟩, ⟨⟨4, [⟨0, 4, false, false⟩, ⟨1, 4, false, false⟩, ⟨2, 4,
    false, false⟩, ⟨3, 4, false, false⟩, ⟨4, 4, true, false⟩, ⟨5, 4, true, false⟩, ⟨6, 4, true,
    false⟩, ⟨7, 8, true, false⟩, ⟨9, 4, true, false⟩, ⟨10, 4, true, false⟩], 1, [(1, 1), (1, 1568),
    (1, 2), (1, 156)]⟩, [(1, 4, 8), (2, 4, 8), (4, 4, 8), (8, 4, 8), (16, 4, 4), (32, 4, 4), (64,
    4, 4), (128, 8, 8), (512, 4, 4), (1024, 4, 4)], 1791, 0, 1776, 15, 8, 32⟩),
  (815, ⟨4, 1, some 11, [(2, [(4, 2)])], [(2, [(6, 1), (7, -1), (8, 1), (9, -1)])]⟩, ⟨⟨4, [⟨0, 4,
    false, false⟩, ⟨1, 4, false, false⟩, ⟨2, 4, false, false⟩, ⟨3, 4, false, false⟩, ⟨4, 4, true,
    false⟩, ⟨5, 4, true, false⟩, ⟨6, 4, true, false⟩, ⟨7, 8, true, false⟩, ⟨8, 4, true, false⟩, ⟨9,
    4, true, false⟩], 1, [(2, 16), (2, 960)]⟩, [(1, 4, 8), (2, 4, 8), (4, 4, 8), (8, 4, 8), (16, 4,
    4), (32, 4, 4), (64, 4, 4), (128, 8, 8), (256, 4, 4), (512, 4, 4)], 1023, 0, 1008, 15, 8, 32⟩),
  (816, ⟨4, 1, some 11, [(2, [(3, 2), (7, 2)])], [(2, [(9, 1)])]⟩, ⟨⟨4, [⟨0, 4, false, false⟩, ⟨1,
    4, false, false⟩, ⟨3, 4, false, false⟩, ⟨4, 4, true, false⟩, ⟨5, 4, true, false⟩, ⟨6, 8, true,
    false⟩, ⟨7, 4, true, false⟩, ⟨8, 4, true, false⟩, ⟨9, 4, true, false⟩, ⟨10, 4, true, false⟩],
    1, [(2, 136), (2, 512)]⟩, [(1, 4, 8), (2, 4, 8), (8, 4, 8), (16, 4, 4), (32, 4, 4), (64, 8, 8),
    (128, 4, 4), (256, 4, 4), (512, 4, 4), (1024, 4, 4)], 2043, 0, 2032, 11, 8, 32⟩),
  (817, ⟨4, 1, some 11, [(1, [(0, 2), (1, 2)]), (1, [(2, -2), (6, 2)])], [(1, [(8, 1)]), (1, [(4,
    -1), (5, 1), (9, 1)])]⟩, ⟨⟨4, [⟨0, 4, false, false⟩, ⟨1, 4, false, false⟩, ⟨2, 4, false,
    false⟩, ⟨3, 4, false, false⟩, ⟨4, 4, true, false⟩, ⟨5, 4, true, false⟩, ⟨6, 8, true, false⟩,
    ⟨7, 4, true, false⟩, ⟨8, 4, true, false⟩, ⟨9, 4, true, false⟩], 1, [(1, 3), (1, 68), (1, 256),
    (1, 560)]⟩, [(1, 4, 8), (2, 4, 8), (4, 4, 8), (8, 4, 8), (16, 4, 4), (32, 4, 4), (64, 8, 8),
    (128, 4, 4), (256, 4, 4), (512, 4, 4)], 1023, 0, 1008, 15, 8, 32⟩),
  (818, ⟨4, 1, some 11, [(1, [(0, 2)]), (1, [(4, 2)])], [(1, [(0, 1), (5, -1), (8, 1), (10, -1)]),
    (1, [(1, -1), (4, -1), (7, 1), (10, -1)])]⟩, ⟨⟨4, [⟨0, 4, false, false⟩, ⟨1, 4, false, false⟩,
    ⟨2, 4, false, false⟩, ⟨3, 4, false, false⟩, ⟨4, 8, true, false⟩, ⟨5, 4, true, false⟩, ⟨6, 4,
    true, false⟩, ⟨7, 4, true, false⟩, ⟨8, 4, true, false⟩, ⟨10, 4, true, false⟩], 1, [(1, 1), (1,
    16), (1, 1313), (1, 1170)]⟩, [(1, 4, 8), (2, 4, 8), (4, 4, 8), (8, 4, 8), (16, 8, 8), (32, 4,
    4), (64, 4, 4), (128, 4, 4), (256, 4, 4), (1024, 4, 4)], 1535, 0, 1520, 15, 8, 32⟩),
  (819, ⟨16, 4, none, [], []⟩, ⟨⟨16, [⟨0, 16, false, false⟩, ⟨1, 16, false, false⟩, ⟨2, 16, false,
    false⟩, ⟨3, 16, false, false⟩, ⟨4, 16, true, false⟩, ⟨5, 16, true, false⟩, ⟨6, 16, true,
    false⟩, ⟨7, 16, true, false⟩, ⟨8, 16, true, false⟩, ⟨9, 16, true, false⟩, ⟨10, 16, true,
    false⟩], 4, []⟩, [(1, 16, 32), (2, 16, 32), (4, 16, 32), (8, 16, 32), (16, 16, 16), (32, 16,
    16), (64, 16, 16), (128, 16, 16), (256, 16, 16), (512, 16, 16), (1024, 16, 16)], 2047, 0, 2032,
    15, 32, 128⟩),
  (820, ⟨16, 4, none, [], []⟩, ⟨⟨16, [⟨0, 16, false, false⟩, ⟨1, 16, false, false⟩, ⟨2, 16, false,
    false⟩, ⟨3, 16, false, false⟩, ⟨4, 16, true, false⟩, ⟨5, 16, true, false⟩, ⟨6, 16, true,
    false⟩, ⟨7, 16, true, false⟩, ⟨8, 16, true, false⟩, ⟨9, 16, true, false⟩, ⟨10, 16, true,
    false⟩], 4, []⟩, [(1, 16, 32), (2, 16, 32), (4, 16, 32), (8, 16, 32), (16, 16, 16), (32, 16,
    16), (64, 16, 16), (128, 16, 16), (256, 16, 16), (512, 16, 16), (1024, 16, 16)], 2047, 0, 2032,
    15, 32, 128⟩)]

/-- All rows of this list pass their check. -/
theorem shellRows31_ok : shellRows31.all shellRow = true := by decide +kernel

/-- Rows of functions that converge on the mass shell. -/
def shellRows32 : List (ℕ × Lab × Flat) := [
  (821, ⟨16, 4, none, [], []⟩, ⟨⟨16, [⟨0, 16, false, false⟩, ⟨1, 16, false, false⟩, ⟨2, 16, false,
    false⟩, ⟨3, 16, false, false⟩, ⟨4, 16, true, false⟩, ⟨5, 16, true, false⟩, ⟨6, 16, true,
    false⟩, ⟨7, 16, true, false⟩, ⟨8, 16, true, false⟩, ⟨9, 16, true, false⟩, ⟨10, 16, true,
    false⟩], 4, []⟩, [(1, 16, 32), (2, 16, 32), (4, 16, 32), (8, 16, 32), (16, 16, 16), (32, 16,
    16), (64, 16, 16), (128, 16, 16), (256, 16, 16), (512, 16, 16), (1024, 16, 16)], 2047, 0, 2032,
    15, 32, 128⟩),
  (822, ⟨16, 4, none, [], []⟩, ⟨⟨16, [⟨0, 16, false, false⟩, ⟨1, 16, false, false⟩, ⟨2, 16, false,
    false⟩, ⟨3, 16, false, false⟩, ⟨4, 16, true, false⟩, ⟨5, 16, true, false⟩, ⟨6, 16, true,
    false⟩, ⟨7, 16, true, false⟩, ⟨8, 16, true, false⟩, ⟨9, 16, true, false⟩, ⟨10, 16, true,
    false⟩], 4, []⟩, [(1, 16, 32), (2, 16, 32), (4, 16, 32), (8, 16, 32), (16, 16, 16), (32, 16,
    16), (64, 16, 16), (128, 16, 16), (256, 16, 16), (512, 16, 16), (1024, 16, 16)], 2047, 0, 2032,
    15, 32, 128⟩),
  (823, ⟨16, 4, none, [], []⟩, ⟨⟨16, [⟨0, 16, false, false⟩, ⟨1, 16, false, false⟩, ⟨2, 16, false,
    false⟩, ⟨3, 16, false, false⟩, ⟨4, 16, true, false⟩, ⟨5, 16, true, false⟩, ⟨6, 16, true,
    false⟩, ⟨7, 16, true, false⟩, ⟨8, 16, true, false⟩, ⟨9, 16, true, false⟩, ⟨10, 16, true,
    false⟩], 4, []⟩, [(1, 16, 32), (2, 16, 32), (4, 16, 32), (8, 16, 32), (16, 16, 16), (32, 16,
    16), (64, 16, 16), (128, 16, 16), (256, 16, 16), (512, 16, 16), (1024, 16, 16)], 2047, 0, 2032,
    15, 32, 128⟩),
  (824, ⟨4, 1, some 11, [(2, [(0, 2)])], [(2, [(5, -1), (7, 1), (10, -1)])]⟩, ⟨⟨4, [⟨0, 4, false,
    false⟩, ⟨1, 4, false, false⟩, ⟨2, 4, false, false⟩, ⟨3, 4, false, false⟩, ⟨4, 4, true, false⟩,
    ⟨5, 4, true, false⟩, ⟨6, 4, true, false⟩, ⟨7, 4, true, false⟩, ⟨8, 4, true, false⟩, ⟨9, 4,
    true, false⟩, ⟨10, 4, true, false⟩], 1, [(2, 1), (2, 1184)]⟩, [(1, 4, 8), (2, 4, 8), (4, 4, 8),
    (8, 4, 8), (16, 4, 4), (32, 4, 4), (64, 4, 4), (128, 4, 4), (256, 4, 4), (512, 4, 4), (1024, 4,
    4)], 2047, 0, 2032, 15, 8, 32⟩),
  (827, ⟨4, 1, some 11, [(1, [(0, 2), (2, -2), (7, 2)]), (1, [(1, 2), (3, 2), (6, 2), (8, -2)])],
    [(2, [(9, 1)])]⟩, ⟨⟨4, [⟨0, 4, false, false⟩, ⟨1, 4, false, false⟩, ⟨2, 4, false, false⟩, ⟨3,
    4, false, false⟩, ⟨4, 4, true, false⟩, ⟨5, 4, true, false⟩, ⟨6, 4, true, false⟩, ⟨7, 4, true,
    false⟩, ⟨8, 4, true, false⟩, ⟨9, 4, true, false⟩, ⟨10, 4, true, false⟩], 1, [(1, 133), (1,
    330), (2, 512)]⟩, [(1, 4, 8), (2, 4, 8), (4, 4, 8), (8, 4, 8), (16, 4, 4), (32, 4, 4), (64, 4,
    4), (128, 4, 4), (256, 4, 4), (512, 4, 4), (1024, 4, 4)], 2047, 0, 2032, 15, 8, 32⟩)]

/-- All rows of this list pass their check. -/
theorem shellRows32_ok : shellRows32.all shellRow = true := by decide +kernel

end QED.FourLoop.GroupV.OtherFive
