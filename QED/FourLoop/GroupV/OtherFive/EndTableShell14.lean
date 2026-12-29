/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.OtherFive.EndChecks

/-!
# The functions of the other five sets that converge on the mass shell, part 14

* `shellRows27`, `shellRows28`: the rows of the checks, each list with its theorem.
-/

@[expose] public section

open QED.DimReg.GaussCert QED.FourLoop.Ends

namespace QED.FourLoop.GroupV.OtherFive

/-- Rows of functions that converge on the mass shell. -/
def shellRows27 : List (ℕ × Lab × Flat) := [
  (768, ⟨16, 4, none, [], []⟩, ⟨⟨16, [⟨0, 16, false, false⟩, ⟨1, 16, false, false⟩, ⟨2, 16, false,
    false⟩, ⟨3, 16, false, false⟩, ⟨4, 16, true, false⟩, ⟨5, 16, true, false⟩, ⟨6, 16, true,
    false⟩, ⟨7, 16, true, false⟩, ⟨8, 16, true, false⟩, ⟨9, 16, true, false⟩], 4, []⟩, [(1, 16,
    32), (2, 16, 32), (4, 16, 32), (8, 16, 32), (16, 16, 16), (32, 16, 16), (64, 16, 16), (128, 16,
    16), (256, 16, 16), (512, 16, 16)], 1023, 0, 1008, 15, 32, 128⟩),
  (769, ⟨16, 4, none, [], []⟩, ⟨⟨16, [⟨0, 16, false, false⟩, ⟨1, 16, false, false⟩, ⟨2, 16, false,
    false⟩, ⟨3, 16, false, false⟩, ⟨4, 16, true, false⟩, ⟨5, 16, true, false⟩, ⟨6, 16, true,
    false⟩, ⟨7, 16, true, false⟩, ⟨9, 16, true, false⟩, ⟨10, 16, true, false⟩], 4, []⟩, [(1, 16,
    32), (2, 16, 32), (4, 16, 32), (8, 16, 32), (16, 16, 16), (32, 16, 16), (64, 16, 16), (128, 16,
    16), (512, 16, 16), (1024, 16, 16)], 1791, 0, 1776, 15, 32, 128⟩),
  (770, ⟨16, 4, none, [], []⟩, ⟨⟨16, [⟨0, 16, false, false⟩, ⟨1, 16, false, false⟩, ⟨2, 16, false,
    false⟩, ⟨3, 16, false, false⟩, ⟨5, 16, true, false⟩, ⟨6, 16, true, false⟩, ⟨7, 16, true,
    false⟩, ⟨8, 16, true, false⟩, ⟨9, 16, true, false⟩, ⟨10, 16, true, false⟩], 4, []⟩, [(1, 16,
    32), (2, 16, 32), (4, 16, 32), (8, 16, 32), (32, 16, 16), (64, 16, 16), (128, 16, 16), (256,
    16, 16), (512, 16, 16), (1024, 16, 16)], 2031, 0, 2016, 15, 32, 128⟩),
  (771, ⟨16, 4, none, [], []⟩, ⟨⟨16, [⟨0, 16, false, false⟩, ⟨1, 16, false, false⟩, ⟨2, 16, false,
    false⟩, ⟨3, 16, false, false⟩, ⟨4, 16, true, false⟩, ⟨5, 16, true, false⟩, ⟨6, 16, true,
    false⟩, ⟨7, 16, true, false⟩, ⟨9, 16, true, false⟩, ⟨10, 16, true, false⟩], 4, []⟩, [(1, 16,
    32), (2, 16, 32), (4, 16, 32), (8, 16, 32), (16, 16, 16), (32, 16, 16), (64, 16, 16), (128, 16,
    16), (512, 16, 16), (1024, 16, 16)], 1791, 0, 1776, 15, 32, 128⟩),
  (772, ⟨16, 4, none, [], []⟩, ⟨⟨16, [⟨0, 16, false, false⟩, ⟨1, 16, false, false⟩, ⟨2, 16, false,
    false⟩, ⟨3, 16, false, false⟩, ⟨4, 16, true, false⟩, ⟨5, 16, true, false⟩, ⟨6, 16, true,
    false⟩, ⟨8, 16, true, false⟩, ⟨9, 16, true, false⟩, ⟨10, 16, true, false⟩], 4, []⟩, [(1, 16,
    32), (2, 16, 32), (4, 16, 32), (8, 16, 32), (16, 16, 16), (32, 16, 16), (64, 16, 16), (256, 16,
    16), (512, 16, 16), (1024, 16, 16)], 1919, 0, 1904, 15, 32, 128⟩),
  (773, ⟨16, 4, none, [], []⟩, ⟨⟨16, [⟨0, 16, false, false⟩, ⟨1, 16, false, false⟩, ⟨2, 16, false,
    false⟩, ⟨3, 16, false, false⟩, ⟨4, 16, true, false⟩, ⟨5, 16, true, false⟩, ⟨6, 16, true,
    false⟩, ⟨7, 16, true, false⟩, ⟨8, 16, true, false⟩, ⟨10, 16, true, false⟩], 4, []⟩, [(1, 16,
    32), (2, 16, 32), (4, 16, 32), (8, 16, 32), (16, 16, 16), (32, 16, 16), (64, 16, 16), (128, 16,
    16), (256, 16, 16), (1024, 16, 16)], 1535, 0, 1520, 15, 32, 128⟩),
  (774, ⟨16, 4, none, [], []⟩, ⟨⟨16, [⟨0, 16, false, false⟩, ⟨1, 16, false, false⟩, ⟨2, 16, false,
    false⟩, ⟨3, 16, false, false⟩, ⟨4, 16, true, false⟩, ⟨5, 16, true, false⟩, ⟨6, 16, true,
    false⟩, ⟨7, 16, true, false⟩, ⟨8, 16, true, false⟩, ⟨10, 16, true, false⟩], 4, []⟩, [(1, 16,
    32), (2, 16, 32), (4, 16, 32), (8, 16, 32), (16, 16, 16), (32, 16, 16), (64, 16, 16), (128, 16,
    16), (256, 16, 16), (1024, 16, 16)], 1535, 0, 1520, 15, 32, 128⟩),
  (775, ⟨4, 1, some 11, [(1, [(5, 2), (7, -2), (10, 2)]), (1, [(2, 2), (3, 2), (5, 2), (8, -2)])],
    [(1, [(2, 1)]), (1, [(3, -1), (9, 1)])]⟩, ⟨⟨4, [⟨0, 4, false, false⟩, ⟨2, 4, false, false⟩, ⟨3,
    4, false, false⟩, ⟨4, 4, true, false⟩, ⟨5, 4, true, false⟩, ⟨6, 4, true, false⟩, ⟨7, 4, true,
    false⟩, ⟨8, 4, true, false⟩, ⟨9, 4, true, false⟩, ⟨10, 4, true, false⟩], 1, [(1, 1184), (1,
    300), (1, 4), (1, 520)]⟩, [(1, 4, 8), (4, 4, 8), (8, 4, 8), (16, 4, 4), (32, 4, 4), (64, 4, 4),
    (128, 4, 4), (256, 4, 4), (512, 4, 4), (1024, 4, 4)], 2045, 0, 2032, 13, 8, 32⟩),
  (776, ⟨4, 1, some 11, [(2, [(2, 2), (5, 2), (7, -2)])], [(2, [(1, 1), (4, 1), (6, -1), (9,
    1)])]⟩, ⟨⟨4, [⟨0, 4, false, false⟩, ⟨1, 4, false, false⟩, ⟨2, 4, false, false⟩, ⟨3, 4, false,
    false⟩, ⟨4, 4, true, false⟩, ⟨5, 4, true, false⟩, ⟨6, 4, true, false⟩, ⟨7, 4, true, false⟩, ⟨8,
    4, true, false⟩, ⟨9, 4, true, false⟩], 1, [(2, 164), (2, 594)]⟩, [(1, 4, 8), (2, 4, 8), (4, 4,
    8), (8, 4, 8), (16, 4, 4), (32, 4, 4), (64, 4, 4), (128, 4, 4), (256, 4, 4), (512, 4, 4)],
    1023, 0, 1008, 15, 8, 32⟩),
  (777, ⟨4, 1, some 11, [(2, [(6, 2), (7, -2)])], [(2, [(2, -1), (8, 1), (10, -1)])]⟩, ⟨⟨4, [⟨0, 4,
    false, false⟩, ⟨1, 4, false, false⟩, ⟨2, 4, false, false⟩, ⟨3, 4, false, false⟩, ⟨4, 4, true,
    false⟩, ⟨5, 4, true, false⟩, ⟨6, 4, true, false⟩, ⟨7, 4, true, false⟩, ⟨8, 4, true, false⟩,
    ⟨10, 4, true, false⟩], 1, [(2, 192), (2, 1284)]⟩, [(1, 4, 8), (2, 4, 8), (4, 4, 8), (8, 4, 8),
    (16, 4, 4), (32, 4, 4), (64, 4, 4), (128, 4, 4), (256, 4, 4), (1024, 4, 4)], 1535, 0, 1520, 15,
    8, 32⟩),
  (778, ⟨4, 1, some 11, [(2, [(1, -2), (2, -2), (6, 2)])], [(2, [(10, 1)])]⟩, ⟨⟨4, [⟨0, 4, false,
    false⟩, ⟨1, 4, false, false⟩, ⟨2, 4, false, false⟩, ⟨3, 4, false, false⟩, ⟨4, 4, true, false⟩,
    ⟨5, 4, true, false⟩, ⟨6, 4, true, false⟩, ⟨7, 4, true, false⟩, ⟨8, 4, true, false⟩, ⟨10, 4,
    true, false⟩], 1, [(2, 70), (2, 1024)]⟩, [(1, 4, 8), (2, 4, 8), (4, 4, 8), (8, 4, 8), (16, 4,
    4), (32, 4, 4), (64, 4, 4), (128, 4, 4), (256, 4, 4), (1024, 4, 4)], 1535, 0, 1520, 15, 8, 32⟩)]

/-- All rows of this list pass their check. -/
theorem shellRows27_ok : shellRows27.all shellRow = true := by decide +kernel

/-- Rows of functions that converge on the mass shell. -/
def shellRows28 : List (ℕ × Lab × Flat) := [
  (779, ⟨4, 1, some 11, [(1, [(0, 2)]), (1, [(1, -2), (3, 2), (6, 2), (9, -2)])], [(1, [(4, -1),
    (5, 1)]), (1, [(2, -1), (8, 1), (10, -1)])]⟩, ⟨⟨4, [⟨0, 4, false, false⟩, ⟨1, 4, false, false⟩,
    ⟨2, 4, false, false⟩, ⟨3, 4, false, false⟩, ⟨4, 4, true, false⟩, ⟨5, 4, true, false⟩, ⟨6, 4,
    true, false⟩, ⟨8, 4, true, false⟩, ⟨9, 4, true, false⟩, ⟨10, 4, true, false⟩], 1, [(1, 1), (1,
    586), (1, 48), (1, 1284)]⟩, [(1, 4, 8), (2, 4, 8), (4, 4, 8), (8, 4, 8), (16, 4, 4), (32, 4,
    4), (64, 4, 4), (256, 4, 4), (512, 4, 4), (1024, 4, 4)], 1919, 0, 1904, 15, 8, 32⟩),
  (780, ⟨4, 1, some 11, [(2, [(0, 2)])], [(2, [(4, 1), (5, -1), (8, 1), (10, -1)])]⟩, ⟨⟨4, [⟨0, 4,
    false, false⟩, ⟨1, 4, false, false⟩, ⟨2, 4, false, false⟩, ⟨3, 4, false, false⟩, ⟨4, 4, true,
    false⟩, ⟨5, 4, true, false⟩, ⟨6, 4, true, false⟩, ⟨8, 4, true, false⟩, ⟨9, 4, true, false⟩,
    ⟨10, 4, true, false⟩], 1, [(2, 1), (2, 1328)]⟩, [(1, 4, 8), (2, 4, 8), (4, 4, 8), (8, 4, 8),
    (16, 4, 4), (32, 4, 4), (64, 4, 4), (256, 4, 4), (512, 4, 4), (1024, 4, 4)], 1919, 0, 1904, 15,
    8, 32⟩),
  (781, ⟨4, 1, some 11, [(1, [(2, 2)]), (1, [(5, -2), (6, 2)])], [(1, [(0, 1), (6, -1), (8, 1)]),
    (1, [(0, 1), (5, -1), (8, 1), (10, -1)])]⟩, ⟨⟨4, [⟨0, 4, false, false⟩, ⟨1, 4, false, false⟩,
    ⟨2, 4, false, false⟩, ⟨3, 4, false, false⟩, ⟨4, 4, true, false⟩, ⟨5, 4, true, false⟩, ⟨6, 4,
    true, false⟩, ⟨8, 4, true, false⟩, ⟨9, 4, true, false⟩, ⟨10, 4, true, false⟩], 1, [(1, 4), (1,
    96), (1, 321), (1, 1313)]⟩, [(1, 4, 8), (2, 4, 8), (4, 4, 8), (8, 4, 8), (16, 4, 4), (32, 4,
    4), (64, 4, 4), (256, 4, 4), (512, 4, 4), (1024, 4, 4)], 1919, 0, 1904, 15, 8, 32⟩),
  (782, ⟨4, 1, some 11, [(2, [(5, 2), (8, -2), (9, 2)])], [(2, [(1, -1), (3, -1), (4, -1), (7,
    1)])]⟩, ⟨⟨4, [⟨0, 4, false, false⟩, ⟨1, 4, false, false⟩, ⟨2, 4, false, false⟩, ⟨3, 4, false,
    false⟩, ⟨4, 4, true, false⟩, ⟨5, 4, true, false⟩, ⟨6, 4, true, false⟩, ⟨7, 4, true, false⟩, ⟨8,
    4, true, false⟩, ⟨9, 4, true, false⟩], 1, [(2, 800), (2, 154)]⟩, [(1, 4, 8), (2, 4, 8), (4, 4,
    8), (8, 4, 8), (16, 4, 4), (32, 4, 4), (64, 4, 4), (128, 4, 4), (256, 4, 4), (512, 4, 4)],
    1023, 0, 1008, 15, 8, 32⟩),
  (783, ⟨4, 1, some 11, [(2, [(0, 2)])], [(2, [(5, 1), (7, -1), (8, 1)])]⟩, ⟨⟨4, [⟨0, 4, false,
    false⟩, ⟨1, 4, false, false⟩, ⟨2, 4, false, false⟩, ⟨3, 4, false, false⟩, ⟨4, 4, true, false⟩,
    ⟨5, 4, true, false⟩, ⟨6, 4, true, false⟩, ⟨7, 4, true, false⟩, ⟨8, 4, true, false⟩, ⟨10, 4,
    true, false⟩], 1, [(2, 1), (2, 416)]⟩, [(1, 4, 8), (2, 4, 8), (4, 4, 8), (8, 4, 8), (16, 4, 4),
    (32, 4, 4), (64, 4, 4), (128, 4, 4), (256, 4, 4), (1024, 4, 4)], 1535, 0, 1520, 15, 8, 32⟩),
  (784, ⟨4, 1, some 11, [(2, [(5, 2), (7, -2), (8, 2)])], [(2, [(3, 1)])]⟩, ⟨⟨4, [⟨0, 4, false,
    false⟩, ⟨1, 4, false, false⟩, ⟨2, 4, false, false⟩, ⟨3, 4, false, false⟩, ⟨4, 4, true, false⟩,
    ⟨5, 4, true, false⟩, ⟨6, 4, true, false⟩, ⟨7, 4, true, false⟩, ⟨8, 4, true, false⟩, ⟨10, 4,
    true, false⟩], 1, [(2, 416), (2, 8)]⟩, [(1, 4, 8), (2, 4, 8), (4, 4, 8), (8, 4, 8), (16, 4, 4),
    (32, 4, 4), (64, 4, 4), (128, 4, 4), (256, 4, 4), (1024, 4, 4)], 1535, 0, 1520, 15, 8, 32⟩),
  (785, ⟨4, 1, some 11, [(2, [(0, 2)])], [(2, [(2, 1)])]⟩, ⟨⟨4, [⟨0, 4, false, false⟩, ⟨1, 4,
    false, false⟩, ⟨2, 4, false, false⟩, ⟨3, 4, false, false⟩, ⟨4, 4, true, false⟩, ⟨5, 4, true,
    false⟩, ⟨6, 4, true, false⟩, ⟨7, 4, true, false⟩, ⟨9, 4, true, false⟩, ⟨10, 4, true, false⟩],
    1, [(2, 1), (2, 4)]⟩, [(1, 4, 8), (2, 4, 8), (4, 4, 8), (8, 4, 8), (16, 4, 4), (32, 4, 4), (64,
    4, 4), (128, 4, 4), (512, 4, 4), (1024, 4, 4)], 1791, 0, 1776, 15, 8, 32⟩),
  (786, ⟨4, 1, some 11, [(2, [(1, -2), (7, 2), (9, -2)])], [(2, [(10, 1)])]⟩, ⟨⟨4, [⟨0, 4, false,
    false⟩, ⟨1, 4, false, false⟩, ⟨2, 4, false, false⟩, ⟨3, 4, false, false⟩, ⟨4, 4, true, false⟩,
    ⟨5, 4, true, false⟩, ⟨6, 4, true, false⟩, ⟨7, 4, true, false⟩, ⟨9, 4, true, false⟩, ⟨10, 4,
    true, false⟩], 1, [(2, 642), (2, 1024)]⟩, [(1, 4, 8), (2, 4, 8), (4, 4, 8), (8, 4, 8), (16, 4,
    4), (32, 4, 4), (64, 4, 4), (128, 4, 4), (512, 4, 4), (1024, 4, 4)], 1791, 0, 1776, 15, 8, 32⟩),
  (787, ⟨4, 1, some 11, [(1, [(4, 2)]), (1, [(1, -2), (5, 2)])], [(1, [(0, -1), (6, 1), (10, -1)]),
    (1, [(2, -1), (3, -1), (8, 1)])]⟩, ⟨⟨4, [⟨0, 4, false, false⟩, ⟨1, 4, false, false⟩, ⟨2, 4,
    false, false⟩, ⟨3, 4, false, false⟩, ⟨4, 4, true, false⟩, ⟨5, 4, true, false⟩, ⟨6, 4, true,
    false⟩, ⟨7, 4, true, false⟩, ⟨8, 4, true, false⟩, ⟨10, 4, true, false⟩], 1, [(1, 16), (1, 34),
    (1, 1089), (1, 268)]⟩, [(1, 4, 8), (2, 4, 8), (4, 4, 8), (8, 4, 8), (16, 4, 4), (32, 4, 4),
    (64, 4, 4), (128, 4, 4), (256, 4, 4), (1024, 4, 4)], 1535, 0, 1520, 15, 8, 32⟩),
  (788, ⟨4, 1, some 11, [(1, [(1, -2), (6, 2), (10, -2)]), (1, [(1, -2), (2, -2), (3, -2), (7,
    2)])], [(1, [(2, 1)]), (1, [(3, -1), (9, 1)])]⟩, ⟨⟨4, [⟨0, 4, false, false⟩, ⟨1, 4, false,
    false⟩, ⟨2, 4, false, false⟩, ⟨3, 4, false, false⟩, ⟨4, 4, true, false⟩, ⟨5, 4, true, false⟩,
    ⟨6, 4, true, false⟩, ⟨7, 4, true, false⟩, ⟨9, 4, true, false⟩, ⟨10, 4, true, false⟩], 1, [(1,
    1090), (1, 142), (1, 4), (1, 520)]⟩, [(1, 4, 8), (2, 4, 8), (4, 4, 8), (8, 4, 8), (16, 4, 4),
    (32, 4, 4), (64, 4, 4), (128, 4, 4), (512, 4, 4), (1024, 4, 4)], 1791, 0, 1776, 15, 8, 32⟩),
  (789, ⟨4, 1, some 11, [(1, [(0, -2), (6, 2), (10, -2)]), (1, [(4, -2), (7, 2), (9, -2)])], [(1,
    [(2, 1)]), (1, [(1, -1), (3, -1), (8, 1)])]⟩, ⟨⟨4, [⟨0, 4, false, false⟩, ⟨1, 4, false, false⟩,
    ⟨2, 4, false, false⟩, ⟨3, 4, false, false⟩, ⟨4, 4, true, false⟩, ⟨6, 4, true, false⟩, ⟨7, 4,
    true, false⟩, ⟨8, 4, true, false⟩, ⟨9, 4, true, false⟩, ⟨10, 4, true, false⟩], 1, [(1, 1089),
    (1, 656), (1, 4), (1, 266)]⟩, [(1, 4, 8), (2, 4, 8), (4, 4, 8), (8, 4, 8), (16, 4, 4), (64, 4,
    4), (128, 4, 4), (256, 4, 4), (512, 4, 4), (1024, 4, 4)], 2015, 0, 2000, 15, 8, 32⟩)]

/-- All rows of this list pass their check. -/
theorem shellRows28_ok : shellRows28.all shellRow = true := by decide +kernel

end QED.FourLoop.GroupV.OtherFive
