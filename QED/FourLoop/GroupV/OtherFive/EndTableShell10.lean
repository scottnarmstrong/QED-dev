/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.OtherFive.EndChecks

/-!
# The functions of the other five sets that converge on the mass shell, part 10

* `shellRows19`, `shellRows20`: the rows of the checks, each list with its theorem.
-/

@[expose] public section

open QED.DimReg.GaussCert QED.FourLoop.Ends

namespace QED.FourLoop.GroupV.OtherFive

/-- Rows of functions that converge on the mass shell. -/
def shellRows19 : List (ℕ × Lab × Flat) := [
  (676, ⟨4, 1, none, [], []⟩, ⟨⟨4, [⟨0, 4, false, false⟩, ⟨1, 4, false, false⟩, ⟨2, 4, false,
    false⟩, ⟨3, 4, false, false⟩, ⟨4, 4, true, false⟩, ⟨5, 4, true, false⟩, ⟨6, 4, true, false⟩,
    ⟨7, 4, true, false⟩, ⟨9, 4, true, false⟩, ⟨10, 4, true, false⟩], 1, []⟩, [(1, 4, 8), (2, 4, 8),
    (4, 4, 8), (8, 4, 8), (16, 4, 4), (32, 4, 4), (64, 4, 4), (128, 4, 4), (512, 4, 4), (1024, 4,
    4)], 1791, 0, 1776, 15, 8, 32⟩),
  (677, ⟨4, 1, none, [], []⟩, ⟨⟨4, [⟨0, 4, false, false⟩, ⟨1, 4, false, false⟩, ⟨2, 4, false,
    false⟩, ⟨3, 4, false, false⟩, ⟨4, 4, true, false⟩, ⟨5, 4, true, false⟩, ⟨6, 4, true, false⟩,
    ⟨7, 4, true, false⟩, ⟨8, 4, true, false⟩, ⟨10, 4, true, false⟩], 1, []⟩, [(1, 4, 8), (2, 4, 8),
    (4, 4, 8), (8, 4, 8), (16, 4, 4), (32, 4, 4), (64, 4, 4), (128, 4, 4), (256, 4, 4), (1024, 4,
    4)], 1535, 0, 1520, 15, 8, 32⟩),
  (678, ⟨4, 1, none, [], []⟩, ⟨⟨4, [⟨0, 4, false, false⟩, ⟨2, 4, false, false⟩, ⟨3, 4, false,
    false⟩, ⟨4, 4, true, false⟩, ⟨5, 4, true, false⟩, ⟨6, 4, true, false⟩, ⟨7, 4, true, false⟩, ⟨8,
    4, true, false⟩, ⟨9, 4, true, false⟩, ⟨10, 4, true, false⟩], 1, []⟩, [(1, 4, 8), (4, 4, 8), (8,
    4, 8), (16, 4, 4), (32, 4, 4), (64, 4, 4), (128, 4, 4), (256, 4, 4), (512, 4, 4), (1024, 4,
    4)], 2045, 0, 2032, 13, 8, 32⟩),
  (679, ⟨4, 1, none, [], []⟩, ⟨⟨4, [⟨0, 4, false, false⟩, ⟨2, 4, false, false⟩, ⟨3, 4, false,
    false⟩, ⟨4, 4, true, false⟩, ⟨5, 4, true, false⟩, ⟨6, 4, true, false⟩, ⟨7, 4, true, false⟩, ⟨8,
    4, true, false⟩, ⟨9, 4, true, false⟩, ⟨10, 4, true, false⟩], 1, []⟩, [(1, 4, 8), (4, 4, 8), (8,
    4, 8), (16, 4, 4), (32, 4, 4), (64, 4, 4), (128, 4, 4), (256, 4, 4), (512, 4, 4), (1024, 4,
    4)], 2045, 0, 2032, 13, 8, 32⟩),
  (680, ⟨4, 1, none, [], []⟩, ⟨⟨4, [⟨0, 4, false, false⟩, ⟨1, 4, false, false⟩, ⟨2, 4, false,
    false⟩, ⟨3, 4, false, false⟩, ⟨4, 4, true, false⟩, ⟨5, 4, true, false⟩, ⟨6, 4, true, false⟩,
    ⟨7, 4, true, false⟩, ⟨8, 4, true, false⟩, ⟨9, 4, true, false⟩], 1, []⟩, [(1, 4, 8), (2, 4, 8),
    (4, 4, 8), (8, 4, 8), (16, 4, 4), (32, 4, 4), (64, 4, 4), (128, 4, 4), (256, 4, 4), (512, 4,
    4)], 1023, 0, 1008, 15, 8, 32⟩),
  (681, ⟨4, 1, some 11, [(2, [(5, 2), (7, -2), (9, 2), (10, -2)])], [(2, [(1, 1)])]⟩, ⟨⟨4, [⟨0, 4,
    false, false⟩, ⟨1, 4, false, false⟩, ⟨2, 4, false, false⟩, ⟨3, 4, false, false⟩, ⟨4, 4, true,
    false⟩, ⟨5, 4, true, false⟩, ⟨7, 4, true, false⟩, ⟨8, 4, true, false⟩, ⟨9, 4, true, false⟩,
    ⟨10, 4, true, false⟩], 1, [(2, 1696), (2, 2)]⟩, [(1, 4, 8), (2, 4, 8), (4, 4, 8), (8, 4, 8),
    (16, 4, 4), (32, 4, 4), (128, 4, 4), (256, 4, 4), (512, 4, 4), (1024, 4, 4)], 1983, 0, 1968,
    15, 8, 32⟩),
  (682, ⟨4, 1, some 11, [(2, [(0, 2)])], [(2, [(2, 1)])]⟩, ⟨⟨4, [⟨0, 4, false, false⟩, ⟨1, 4,
    false, false⟩, ⟨2, 4, false, false⟩, ⟨3, 4, false, false⟩, ⟨4, 4, true, false⟩, ⟨5, 4, true,
    false⟩, ⟨7, 4, true, false⟩, ⟨8, 4, true, false⟩, ⟨9, 4, true, false⟩, ⟨10, 4, true, false⟩],
    1, [(2, 1), (2, 4)]⟩, [(1, 4, 8), (2, 4, 8), (4, 4, 8), (8, 4, 8), (16, 4, 4), (32, 4, 4),
    (128, 4, 4), (256, 4, 4), (512, 4, 4), (1024, 4, 4)], 1983, 0, 1968, 15, 8, 32⟩),
  (683, ⟨4, 1, some 11, [(1, [(6, 2)]), (1, [(0, -2), (5, 2)])], [(1, [(2, -1), (8, 1), (10, -1)]),
    (1, [(3, 1), (7, 1), (9, -1)])]⟩, ⟨⟨4, [⟨0, 4, false, false⟩, ⟨2, 4, false, false⟩, ⟨3, 4,
    false, false⟩, ⟨4, 4, true, false⟩, ⟨5, 4, true, false⟩, ⟨6, 4, true, false⟩, ⟨7, 4, true,
    false⟩, ⟨8, 4, true, false⟩, ⟨9, 4, true, false⟩, ⟨10, 4, true, false⟩], 1, [(1, 64), (1, 33),
    (1, 1284), (1, 648)]⟩, [(1, 4, 8), (4, 4, 8), (8, 4, 8), (16, 4, 4), (32, 4, 4), (64, 4, 4),
    (128, 4, 4), (256, 4, 4), (512, 4, 4), (1024, 4, 4)], 2045, 0, 2032, 13, 8, 32⟩),
  (684, ⟨4, 1, some 11, [(1, [(6, 2)]), (1, [(2, -2), (8, 2), (10, -2)])], [(1, [(3, -1), (9, 1)]),
    (1, [(4, 1), (5, -1), (7, 1)])]⟩, ⟨⟨4, [⟨0, 4, false, false⟩, ⟨2, 4, false, false⟩, ⟨3, 4,
    false, false⟩, ⟨4, 4, true, false⟩, ⟨5, 4, true, false⟩, ⟨6, 4, true, false⟩, ⟨7, 4, true,
    false⟩, ⟨8, 4, true, false⟩, ⟨9, 4, true, false⟩, ⟨10, 4, true, false⟩], 1, [(1, 64), (1,
    1284), (1, 520), (1, 176)]⟩, [(1, 4, 8), (4, 4, 8), (8, 4, 8), (16, 4, 4), (32, 4, 4), (64, 4,
    4), (128, 4, 4), (256, 4, 4), (512, 4, 4), (1024, 4, 4)], 2045, 0, 2032, 13, 8, 32⟩),
  (685, ⟨4, 1, some 11, [(1, [(2, -2), (7, 2)]), (1, [(3, -2), (8, 2), (10, -2)])], [(1, [(6, 1)]),
    (1, [(0, -1), (5, 1)])]⟩, ⟨⟨4, [⟨0, 4, false, false⟩, ⟨2, 4, false, false⟩, ⟨3, 4, false,
    false⟩, ⟨4, 4, true, false⟩, ⟨5, 4, true, false⟩, ⟨6, 4, true, false⟩, ⟨7, 4, true, false⟩, ⟨8,
    4, true, false⟩, ⟨9, 4, true, false⟩, ⟨10, 4, true, false⟩], 1, [(1, 132), (1, 1288), (1, 64),
    (1, 33)]⟩, [(1, 4, 8), (4, 4, 8), (8, 4, 8), (16, 4, 4), (32, 4, 4), (64, 4, 4), (128, 4, 4),
    (256, 4, 4), (512, 4, 4), (1024, 4, 4)], 2045, 0, 2032, 13, 8, 32⟩),
  (686, ⟨4, 1, some 11, [(2, [(5, 2), (7, -2), (8, 2), (9, -2)])], [(2, [(1, 1)])]⟩, ⟨⟨4, [⟨0, 4,
    false, false⟩, ⟨1, 4, false, false⟩, ⟨2, 4, false, false⟩, ⟨3, 4, false, false⟩, ⟨4, 4, true,
    false⟩, ⟨5, 4, true, false⟩, ⟨7, 4, true, false⟩, ⟨8, 4, true, false⟩, ⟨9, 4, true, false⟩,
    ⟨10, 4, true, false⟩], 1, [(2, 928), (2, 2)]⟩, [(1, 4, 8), (2, 4, 8), (4, 4, 8), (8, 4, 8),
    (16, 4, 4), (32, 4, 4), (128, 4, 4), (256, 4, 4), (512, 4, 4), (1024, 4, 4)], 1983, 0, 1968,
    15, 8, 32⟩)]

/-- All rows of this list pass their check. -/
theorem shellRows19_ok : shellRows19.all shellRow = true := by decide +kernel

/-- Rows of functions that converge on the mass shell. -/
def shellRows20 : List (ℕ × Lab × Flat) := [
  (687, ⟨4, 1, some 11, [(2, [(6, 2)])], [(2, [(0, 1), (5, -1), (7, 1)])]⟩, ⟨⟨4, [⟨0, 4, false,
    false⟩, ⟨1, 4, false, false⟩, ⟨2, 4, false, false⟩, ⟨3, 4, false, false⟩, ⟨5, 8, true, false⟩,
    ⟨6, 4, true, false⟩, ⟨7, 4, true, false⟩, ⟨8, 4, true, false⟩, ⟨9, 4, true, false⟩, ⟨10, 4,
    true, false⟩], 1, [(2, 64), (2, 161)]⟩, [(1, 4, 8), (2, 4, 8), (4, 4, 8), (8, 4, 8), (32, 8,
    8), (64, 4, 4), (128, 4, 4), (256, 4, 4), (512, 4, 4), (1024, 4, 4)], 2031, 0, 2016, 15, 8,
    32⟩),
  (688, ⟨16, 4, none, [], []⟩, ⟨⟨16, [⟨0, 16, false, false⟩, ⟨1, 16, false, false⟩, ⟨2, 16, false,
    false⟩, ⟨3, 16, false, false⟩, ⟨4, 16, true, false⟩, ⟨5, 16, true, false⟩, ⟨6, 16, true,
    false⟩, ⟨8, 16, true, false⟩, ⟨9, 16, true, false⟩, ⟨10, 16, true, false⟩], 4, []⟩, [(1, 16,
    32), (2, 16, 32), (4, 16, 32), (8, 16, 32), (16, 16, 16), (32, 16, 16), (64, 16, 16), (256, 16,
    16), (512, 16, 16), (1024, 16, 16)], 1919, 0, 1904, 15, 32, 128⟩),
  (689, ⟨16, 4, none, [], []⟩, ⟨⟨16, [⟨0, 16, false, false⟩, ⟨1, 16, false, false⟩, ⟨2, 16, false,
    false⟩, ⟨3, 16, false, false⟩, ⟨4, 16, true, false⟩, ⟨5, 16, true, false⟩, ⟨6, 16, true,
    false⟩, ⟨7, 16, true, false⟩, ⟨8, 16, true, false⟩, ⟨9, 16, true, false⟩], 4, []⟩, [(1, 16,
    32), (2, 16, 32), (4, 16, 32), (8, 16, 32), (16, 16, 16), (32, 16, 16), (64, 16, 16), (128, 16,
    16), (256, 16, 16), (512, 16, 16)], 1023, 0, 1008, 15, 32, 128⟩),
  (690, ⟨16, 4, none, [], []⟩, ⟨⟨16, [⟨0, 16, false, false⟩, ⟨1, 16, false, false⟩, ⟨2, 16, false,
    false⟩, ⟨3, 16, false, false⟩, ⟨4, 16, true, false⟩, ⟨5, 16, true, false⟩, ⟨6, 16, true,
    false⟩, ⟨7, 16, true, false⟩, ⟨8, 16, true, false⟩, ⟨10, 16, true, false⟩], 4, []⟩, [(1, 16,
    32), (2, 16, 32), (4, 16, 32), (8, 16, 32), (16, 16, 16), (32, 16, 16), (64, 16, 16), (128, 16,
    16), (256, 16, 16), (1024, 16, 16)], 1535, 0, 1520, 15, 32, 128⟩),
  (691, ⟨16, 4, none, [], []⟩, ⟨⟨16, [⟨0, 16, false, false⟩, ⟨1, 16, false, false⟩, ⟨2, 16, false,
    false⟩, ⟨3, 16, false, false⟩, ⟨4, 16, true, false⟩, ⟨5, 16, true, false⟩, ⟨6, 16, true,
    false⟩, ⟨7, 16, true, false⟩, ⟨9, 16, true, false⟩, ⟨10, 16, true, false⟩], 4, []⟩, [(1, 16,
    32), (2, 16, 32), (4, 16, 32), (8, 16, 32), (16, 16, 16), (32, 16, 16), (64, 16, 16), (128, 16,
    16), (512, 16, 16), (1024, 16, 16)], 1791, 0, 1776, 15, 32, 128⟩),
  (692, ⟨16, 4, none, [], []⟩, ⟨⟨16, [⟨0, 16, false, false⟩, ⟨1, 16, false, false⟩, ⟨2, 16, false,
    false⟩, ⟨3, 16, false, false⟩, ⟨4, 16, true, false⟩, ⟨5, 16, true, false⟩, ⟨6, 16, true,
    false⟩, ⟨7, 16, true, false⟩, ⟨8, 16, true, false⟩, ⟨10, 16, true, false⟩], 4, []⟩, [(1, 16,
    32), (2, 16, 32), (4, 16, 32), (8, 16, 32), (16, 16, 16), (32, 16, 16), (64, 16, 16), (128, 16,
    16), (256, 16, 16), (1024, 16, 16)], 1535, 0, 1520, 15, 32, 128⟩),
  (693, ⟨16, 4, none, [], []⟩, ⟨⟨16, [⟨0, 16, false, false⟩, ⟨1, 16, false, false⟩, ⟨2, 16, false,
    false⟩, ⟨3, 16, false, false⟩, ⟨4, 16, true, false⟩, ⟨5, 16, true, false⟩, ⟨6, 16, true,
    false⟩, ⟨7, 16, true, false⟩, ⟨8, 16, true, false⟩, ⟨9, 32, true, false⟩], 4, []⟩, [(1, 16,
    32), (2, 16, 32), (4, 16, 32), (8, 16, 32), (16, 16, 16), (32, 16, 16), (64, 16, 16), (128, 16,
    16), (256, 16, 16), (512, 32, 32)], 1023, 0, 1008, 15, 32, 128⟩),
  (694, ⟨16, 4, none, [], []⟩, ⟨⟨16, [⟨0, 16, false, false⟩, ⟨1, 16, false, false⟩, ⟨2, 16, false,
    false⟩, ⟨3, 16, false, false⟩, ⟨4, 16, true, false⟩, ⟨5, 16, true, false⟩, ⟨6, 16, true,
    false⟩, ⟨8, 16, true, false⟩, ⟨9, 16, true, false⟩, ⟨10, 16, true, false⟩], 4, []⟩, [(1, 16,
    32), (2, 16, 32), (4, 16, 32), (8, 16, 32), (16, 16, 16), (32, 16, 16), (64, 16, 16), (256, 16,
    16), (512, 16, 16), (1024, 16, 16)], 1919, 0, 1904, 15, 32, 128⟩),
  (695, ⟨16, 4, none, [], []⟩, ⟨⟨16, [⟨0, 16, false, false⟩, ⟨1, 16, false, false⟩, ⟨2, 16, false,
    false⟩, ⟨3, 16, false, false⟩, ⟨4, 16, true, false⟩, ⟨5, 16, true, false⟩, ⟨6, 16, true,
    false⟩, ⟨7, 16, true, false⟩, ⟨8, 16, true, false⟩, ⟨10, 16, true, false⟩], 4, []⟩, [(1, 16,
    32), (2, 16, 32), (4, 16, 32), (8, 16, 32), (16, 16, 16), (32, 16, 16), (64, 16, 16), (128, 16,
    16), (256, 16, 16), (1024, 16, 16)], 1535, 0, 1520, 15, 32, 128⟩),
  (696, ⟨16, 4, none, [], []⟩, ⟨⟨16, [⟨0, 16, false, false⟩, ⟨1, 16, false, false⟩, ⟨2, 16, false,
    false⟩, ⟨3, 16, false, false⟩, ⟨4, 16, true, false⟩, ⟨5, 16, true, false⟩, ⟨6, 16, true,
    false⟩, ⟨7, 16, true, false⟩, ⟨9, 16, true, false⟩, ⟨10, 16, true, false⟩], 4, []⟩, [(1, 16,
    32), (2, 16, 32), (4, 16, 32), (8, 16, 32), (16, 16, 16), (32, 16, 16), (64, 16, 16), (128, 16,
    16), (512, 16, 16), (1024, 16, 16)], 1791, 0, 1776, 15, 32, 128⟩),
  (697, ⟨4, 1, some 11, [(1, [(8, 2), (9, -2)]), (1, [(0, -2), (3, -2), (7, 2), (10, -2)])], [(1,
    [(5, 1)]), (1, [(1, 1), (4, 1)])]⟩, ⟨⟨4, [⟨0, 4, false, false⟩, ⟨1, 4, false, false⟩, ⟨3, 4,
    false, false⟩, ⟨4, 4, true, false⟩, ⟨5, 4, true, false⟩, ⟨6, 4, true, false⟩, ⟨7, 4, true,
    false⟩, ⟨8, 4, true, false⟩, ⟨9, 4, true, false⟩, ⟨10, 4, true, false⟩], 1, [(1, 768), (1,
    1161), (1, 32), (1, 18)]⟩, [(1, 4, 8), (2, 4, 8), (8, 4, 8), (16, 4, 4), (32, 4, 4), (64, 4,
    4), (128, 4, 4), (256, 4, 4), (512, 4, 4), (1024, 4, 4)], 2043, 0, 2032, 11, 8, 32⟩)]

/-- All rows of this list pass their check. -/
theorem shellRows20_ok : shellRows20.all shellRow = true := by decide +kernel

end QED.FourLoop.GroupV.OtherFive
