/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.OtherFive.EndChecks

/-!
# The functions of the other five sets that converge on the mass shell, part 13

* `shellRows25`, `shellRows26`: the rows of the checks, each list with its theorem.
-/

@[expose] public section

open QED.DimReg.GaussCert QED.FourLoop.Ends

namespace QED.FourLoop.GroupV.OtherFive

/-- Rows of functions that converge on the mass shell. -/
def shellRows25 : List (ℕ × Lab × Flat) := [
  (742, ⟨4, 1, none, [], []⟩, ⟨⟨4, [⟨0, 4, false, false⟩, ⟨1, 4, false, false⟩, ⟨2, 4, false,
    false⟩, ⟨3, 4, false, false⟩, ⟨4, 4, true, false⟩, ⟨5, 4, true, false⟩, ⟨7, 4, true, false⟩,
    ⟨8, 4, true, false⟩, ⟨9, 4, true, false⟩, ⟨10, 4, true, false⟩], 1, []⟩, [(1, 4, 8), (2, 4, 8),
    (4, 4, 8), (8, 4, 8), (16, 4, 4), (32, 4, 4), (128, 4, 4), (256, 4, 4), (512, 4, 4), (1024, 4,
    4)], 1983, 0, 1968, 15, 8, 32⟩),
  (743, ⟨4, 1, none, [], []⟩, ⟨⟨4, [⟨0, 4, false, false⟩, ⟨1, 4, false, false⟩, ⟨2, 4, false,
    false⟩, ⟨3, 4, false, false⟩, ⟨4, 4, true, false⟩, ⟨5, 4, true, false⟩, ⟨7, 4, true, false⟩,
    ⟨8, 4, true, false⟩, ⟨9, 4, true, false⟩, ⟨10, 4, true, false⟩], 1, []⟩, [(1, 4, 8), (2, 4, 8),
    (4, 4, 8), (8, 4, 8), (16, 4, 4), (32, 4, 4), (128, 4, 4), (256, 4, 4), (512, 4, 4), (1024, 4,
    4)], 1983, 0, 1968, 15, 8, 32⟩),
  (744, ⟨4, 1, some 11, [(2, [(0, -2), (5, 2)])], [(2, [(2, 1)])]⟩, ⟨⟨4, [⟨0, 4, false, false⟩, ⟨1,
    4, false, false⟩, ⟨2, 4, false, false⟩, ⟨3, 4, false, false⟩, ⟨4, 4, true, false⟩, ⟨5, 4, true,
    false⟩, ⟨7, 4, true, false⟩, ⟨8, 4, true, false⟩, ⟨9, 4, true, false⟩, ⟨10, 4, true, false⟩],
    1, [(2, 33), (2, 4)]⟩, [(1, 4, 8), (2, 4, 8), (4, 4, 8), (8, 4, 8), (16, 4, 4), (32, 4, 4),
    (128, 4, 4), (256, 4, 4), (512, 4, 4), (1024, 4, 4)], 1983, 0, 1968, 15, 8, 32⟩),
  (745, ⟨4, 1, none, [], []⟩, ⟨⟨4, [⟨0, 4, false, false⟩, ⟨1, 4, false, false⟩, ⟨2, 4, false,
    false⟩, ⟨3, 4, false, false⟩, ⟨5, 8, true, false⟩, ⟨6, 4, true, false⟩, ⟨7, 4, true, false⟩,
    ⟨8, 4, true, false⟩, ⟨9, 4, true, false⟩, ⟨10, 4, true, false⟩], 1, []⟩, [(1, 4, 8), (2, 4, 8),
    (4, 4, 8), (8, 4, 8), (32, 8, 8), (64, 4, 4), (128, 4, 4), (256, 4, 4), (512, 4, 4), (1024, 4,
    4)], 2031, 0, 2016, 15, 8, 32⟩),
  (746, ⟨4, 1, none, [], []⟩, ⟨⟨4, [⟨0, 4, false, false⟩, ⟨1, 4, false, false⟩, ⟨2, 4, false,
    false⟩, ⟨3, 4, false, false⟩, ⟨4, 4, true, false⟩, ⟨5, 4, true, false⟩, ⟨6, 4, true, false⟩,
    ⟨7, 4, true, false⟩, ⟨8, 8, true, false⟩, ⟨10, 4, true, false⟩], 1, []⟩, [(1, 4, 8), (2, 4, 8),
    (4, 4, 8), (8, 4, 8), (16, 4, 4), (32, 4, 4), (64, 4, 4), (128, 4, 4), (256, 8, 8), (1024, 4,
    4)], 1535, 0, 1520, 15, 8, 32⟩),
  (747, ⟨4, 1, none, [], []⟩, ⟨⟨4, [⟨0, 4, false, false⟩, ⟨1, 4, false, false⟩, ⟨2, 4, false,
    false⟩, ⟨3, 4, false, false⟩, ⟨4, 4, true, false⟩, ⟨5, 4, true, false⟩, ⟨6, 4, true, false⟩,
    ⟨7, 8, true, false⟩, ⟨9, 4, true, false⟩, ⟨10, 4, true, false⟩], 1, []⟩, [(1, 4, 8), (2, 4, 8),
    (4, 4, 8), (8, 4, 8), (16, 4, 4), (32, 4, 4), (64, 4, 4), (128, 8, 8), (512, 4, 4), (1024, 4,
    4)], 1791, 0, 1776, 15, 8, 32⟩),
  (748, ⟨4, 1, none, [], []⟩, ⟨⟨4, [⟨0, 4, false, false⟩, ⟨1, 4, false, false⟩, ⟨2, 4, false,
    false⟩, ⟨3, 4, false, false⟩, ⟨4, 4, true, false⟩, ⟨5, 8, true, false⟩, ⟨7, 4, true, false⟩,
    ⟨8, 4, true, false⟩, ⟨9, 4, true, false⟩, ⟨10, 4, true, false⟩], 1, []⟩, [(1, 4, 8), (2, 4, 8),
    (4, 4, 8), (8, 4, 8), (16, 4, 4), (32, 8, 8), (128, 4, 4), (256, 4, 4), (512, 4, 4), (1024, 4,
    4)], 1983, 0, 1968, 15, 8, 32⟩),
  (749, ⟨4, 1, none, [], []⟩, ⟨⟨4, [⟨0, 4, false, false⟩, ⟨1, 4, false, false⟩, ⟨2, 4, false,
    false⟩, ⟨3, 4, false, false⟩, ⟨4, 4, true, false⟩, ⟨5, 4, true, false⟩, ⟨7, 4, true, false⟩,
    ⟨8, 8, true, false⟩, ⟨9, 4, true, false⟩, ⟨10, 4, true, false⟩], 1, []⟩, [(1, 4, 8), (2, 4, 8),
    (4, 4, 8), (8, 4, 8), (16, 4, 4), (32, 4, 4), (128, 4, 4), (256, 8, 8), (512, 4, 4), (1024, 4,
    4)], 1983, 0, 1968, 15, 8, 32⟩),
  (750, ⟨4, 1, none, [], []⟩, ⟨⟨4, [⟨0, 4, false, false⟩, ⟨1, 4, false, false⟩, ⟨2, 4, false,
    false⟩, ⟨3, 4, false, false⟩, ⟨4, 4, true, false⟩, ⟨5, 4, true, false⟩, ⟨7, 4, true, false⟩,
    ⟨8, 4, true, false⟩, ⟨9, 8, true, false⟩, ⟨10, 4, true, false⟩], 1, []⟩, [(1, 4, 8), (2, 4, 8),
    (4, 4, 8), (8, 4, 8), (16, 4, 4), (32, 4, 4), (128, 4, 4), (256, 4, 4), (512, 8, 8), (1024, 4,
    4)], 1983, 0, 1968, 15, 8, 32⟩),
  (751, ⟨4, 1, none, [], []⟩, ⟨⟨4, [⟨0, 4, false, false⟩, ⟨1, 4, false, false⟩, ⟨2, 4, false,
    false⟩, ⟨3, 4, false, false⟩, ⟨4, 4, true, false⟩, ⟨5, 4, true, false⟩, ⟨7, 4, true, false⟩,
    ⟨8, 8, true, false⟩, ⟨9, 4, true, false⟩, ⟨10, 4, true, false⟩], 1, []⟩, [(1, 4, 8), (2, 4, 8),
    (4, 4, 8), (8, 4, 8), (16, 4, 4), (32, 4, 4), (128, 4, 4), (256, 8, 8), (512, 4, 4), (1024, 4,
    4)], 1983, 0, 1968, 15, 8, 32⟩),
  (752, ⟨4, 1, none, [], []⟩, ⟨⟨4, [⟨0, 4, false, false⟩, ⟨2, 4, false, false⟩, ⟨3, 4, false,
    false⟩, ⟨4, 4, true, false⟩, ⟨5, 4, true, false⟩, ⟨6, 4, true, false⟩, ⟨7, 8, true, false⟩, ⟨8,
    4, true, false⟩, ⟨9, 4, true, false⟩, ⟨10, 4, true, false⟩], 1, []⟩, [(1, 4, 8), (4, 4, 8), (8,
    4, 8), (16, 4, 4), (32, 4, 4), (64, 4, 4), (128, 8, 8), (256, 4, 4), (512, 4, 4), (1024, 4,
    4)], 2045, 0, 2032, 13, 8, 32⟩)]

/-- All rows of this list pass their check. -/
theorem shellRows25_ok : shellRows25.all shellRow = true := by decide +kernel

/-- Rows of functions that converge on the mass shell. -/
def shellRows26 : List (ℕ × Lab × Flat) := [
  (753, ⟨4, 1, none, [], []⟩, ⟨⟨4, [⟨0, 4, false, false⟩, ⟨1, 4, false, false⟩, ⟨2, 4, false,
    false⟩, ⟨3, 4, false, false⟩, ⟨4, 4, true, false⟩, ⟨5, 8, true, false⟩, ⟨7, 4, true, false⟩,
    ⟨8, 4, true, false⟩, ⟨9, 4, true, false⟩, ⟨10, 4, true, false⟩], 1, []⟩, [(1, 4, 8), (2, 4, 8),
    (4, 4, 8), (8, 4, 8), (16, 4, 4), (32, 8, 8), (128, 4, 4), (256, 4, 4), (512, 4, 4), (1024, 4,
    4)], 1983, 0, 1968, 15, 8, 32⟩),
  (754, ⟨4, 1, none, [], []⟩, ⟨⟨4, [⟨0, 4, false, false⟩, ⟨1, 4, false, false⟩, ⟨2, 4, false,
    false⟩, ⟨3, 4, false, false⟩, ⟨4, 4, true, false⟩, ⟨5, 4, true, false⟩, ⟨7, 4, true, false⟩,
    ⟨8, 8, true, false⟩, ⟨9, 4, true, false⟩, ⟨10, 4, true, false⟩], 1, []⟩, [(1, 4, 8), (2, 4, 8),
    (4, 4, 8), (8, 4, 8), (16, 4, 4), (32, 4, 4), (128, 4, 4), (256, 8, 8), (512, 4, 4), (1024, 4,
    4)], 1983, 0, 1968, 15, 8, 32⟩),
  (755, ⟨4, 1, none, [], []⟩, ⟨⟨4, [⟨0, 4, false, false⟩, ⟨1, 4, false, false⟩, ⟨2, 4, false,
    false⟩, ⟨3, 4, false, false⟩, ⟨4, 4, true, false⟩, ⟨5, 4, true, false⟩, ⟨7, 4, true, false⟩,
    ⟨8, 4, true, false⟩, ⟨9, 8, true, false⟩, ⟨10, 4, true, false⟩], 1, []⟩, [(1, 4, 8), (2, 4, 8),
    (4, 4, 8), (8, 4, 8), (16, 4, 4), (32, 4, 4), (128, 4, 4), (256, 4, 4), (512, 8, 8), (1024, 4,
    4)], 1983, 0, 1968, 15, 8, 32⟩),
  (760, ⟨16, 4, none, [], []⟩, ⟨⟨16, [⟨0, 16, false, false⟩, ⟨1, 16, false, false⟩, ⟨2, 16, false,
    false⟩, ⟨3, 16, false, false⟩, ⟨4, 16, true, false⟩, ⟨5, 16, true, false⟩, ⟨6, 16, true,
    false⟩, ⟨7, 16, true, false⟩, ⟨8, 16, true, false⟩, ⟨9, 16, true, false⟩], 4, []⟩, [(1, 16,
    32), (2, 16, 32), (4, 16, 32), (8, 16, 32), (16, 16, 16), (32, 16, 16), (64, 16, 16), (128, 16,
    16), (256, 16, 16), (512, 16, 16)], 1023, 0, 1008, 15, 32, 128⟩),
  (761, ⟨16, 4, none, [], []⟩, ⟨⟨16, [⟨0, 16, false, false⟩, ⟨1, 16, false, false⟩, ⟨2, 16, false,
    false⟩, ⟨3, 16, false, false⟩, ⟨4, 16, true, false⟩, ⟨5, 16, true, false⟩, ⟨6, 16, true,
    false⟩, ⟨8, 16, true, false⟩, ⟨9, 16, true, false⟩, ⟨10, 16, true, false⟩], 4, []⟩, [(1, 16,
    32), (2, 16, 32), (4, 16, 32), (8, 16, 32), (16, 16, 16), (32, 16, 16), (64, 16, 16), (256, 16,
    16), (512, 16, 16), (1024, 16, 16)], 1919, 0, 1904, 15, 32, 128⟩),
  (762, ⟨16, 4, none, [], []⟩, ⟨⟨16, [⟨0, 16, false, false⟩, ⟨1, 16, false, false⟩, ⟨2, 16, false,
    false⟩, ⟨3, 16, false, false⟩, ⟨4, 16, true, false⟩, ⟨6, 16, true, false⟩, ⟨7, 16, true,
    false⟩, ⟨8, 16, true, false⟩, ⟨9, 16, true, false⟩, ⟨10, 16, true, false⟩], 4, []⟩, [(1, 16,
    32), (2, 16, 32), (4, 16, 32), (8, 16, 32), (16, 16, 16), (64, 16, 16), (128, 16, 16), (256,
    16, 16), (512, 16, 16), (1024, 16, 16)], 2015, 0, 2000, 15, 32, 128⟩),
  (763, ⟨16, 4, none, [], []⟩, ⟨⟨16, [⟨0, 16, false, false⟩, ⟨1, 16, false, false⟩, ⟨2, 16, false,
    false⟩, ⟨3, 16, false, false⟩, ⟨5, 16, true, false⟩, ⟨6, 16, true, false⟩, ⟨7, 16, true,
    false⟩, ⟨8, 16, true, false⟩, ⟨9, 16, true, false⟩, ⟨10, 16, true, false⟩], 4, []⟩, [(1, 16,
    32), (2, 16, 32), (4, 16, 32), (8, 16, 32), (32, 16, 16), (64, 16, 16), (128, 16, 16), (256,
    16, 16), (512, 16, 16), (1024, 16, 16)], 2031, 0, 2016, 15, 32, 128⟩),
  (764, ⟨16, 4, none, [], []⟩, ⟨⟨16, [⟨0, 16, false, false⟩, ⟨1, 16, false, false⟩, ⟨3, 16, false,
    false⟩, ⟨4, 16, true, false⟩, ⟨5, 16, true, false⟩, ⟨6, 16, true, false⟩, ⟨7, 16, true, false⟩,
    ⟨8, 16, true, false⟩, ⟨9, 16, true, false⟩, ⟨10, 16, true, false⟩], 4, []⟩, [(1, 16, 32), (2,
    16, 32), (8, 16, 32), (16, 16, 16), (32, 16, 16), (64, 16, 16), (128, 16, 16), (256, 16, 16),
    (512, 16, 16), (1024, 16, 16)], 2043, 0, 2032, 11, 32, 128⟩),
  (765, ⟨16, 4, none, [], []⟩, ⟨⟨16, [⟨0, 16, false, false⟩, ⟨2, 16, false, false⟩, ⟨3, 16, false,
    false⟩, ⟨4, 16, true, false⟩, ⟨5, 16, true, false⟩, ⟨6, 16, true, false⟩, ⟨7, 16, true, false⟩,
    ⟨8, 16, true, false⟩, ⟨9, 16, true, false⟩, ⟨10, 16, true, false⟩], 4, []⟩, [(1, 16, 32), (4,
    16, 32), (8, 16, 32), (16, 16, 16), (32, 16, 16), (64, 16, 16), (128, 16, 16), (256, 16, 16),
    (512, 16, 16), (1024, 16, 16)], 2045, 0, 2032, 13, 32, 128⟩),
  (766, ⟨16, 4, none, [], []⟩, ⟨⟨16, [⟨0, 16, false, false⟩, ⟨1, 16, false, false⟩, ⟨2, 16, false,
    false⟩, ⟨3, 16, false, false⟩, ⟨4, 16, true, false⟩, ⟨6, 16, true, false⟩, ⟨7, 16, true,
    false⟩, ⟨8, 16, true, false⟩, ⟨9, 16, true, false⟩, ⟨10, 16, true, false⟩], 4, []⟩, [(1, 16,
    32), (2, 16, 32), (4, 16, 32), (8, 16, 32), (16, 16, 16), (64, 16, 16), (128, 16, 16), (256,
    16, 16), (512, 16, 16), (1024, 16, 16)], 2015, 0, 2000, 15, 32, 128⟩),
  (767, ⟨16, 4, none, [], []⟩, ⟨⟨16, [⟨0, 16, false, false⟩, ⟨1, 16, false, false⟩, ⟨2, 16, false,
    false⟩, ⟨4, 16, true, false⟩, ⟨5, 16, true, false⟩, ⟨6, 16, true, false⟩, ⟨7, 16, true, false⟩,
    ⟨8, 16, true, false⟩, ⟨9, 16, true, false⟩, ⟨10, 16, true, false⟩], 4, []⟩, [(1, 16, 32), (2,
    16, 32), (4, 16, 32), (16, 16, 16), (32, 16, 16), (64, 16, 16), (128, 16, 16), (256, 16, 16),
    (512, 16, 16), (1024, 16, 16)], 2039, 0, 2032, 7, 32, 128⟩)]

/-- All rows of this list pass their check. -/
theorem shellRows26_ok : shellRows26.all shellRow = true := by decide +kernel

end QED.FourLoop.GroupV.OtherFive
