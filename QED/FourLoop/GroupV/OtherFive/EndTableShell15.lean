/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.OtherFive.EndChecks

/-!
# The functions of the other five sets that converge on the mass shell, part 15

* `shellRows29`, `shellRows30`: the rows of the checks, each list with its theorem.
-/

@[expose] public section

open QED.DimReg.GaussCert QED.FourLoop.Ends

namespace QED.FourLoop.GroupV.OtherFive

/-- Rows of functions that converge on the mass shell. -/
def shellRows29 : List (ℕ × Lab × Flat) := [
  (790, ⟨4, 1, some 11, [(1, [(7, 2), (8, -2)]), (1, [(1, -2), (2, -2), (6, 2)])], [(1, [(3, -1),
    (9, 1)]), (1, [(4, -1), (5, 1)])]⟩, ⟨⟨4, [⟨0, 4, false, false⟩, ⟨1, 4, false, false⟩, ⟨2, 4,
    false, false⟩, ⟨3, 4, false, false⟩, ⟨4, 4, true, false⟩, ⟨5, 4, true, false⟩, ⟨6, 4, true,
    false⟩, ⟨7, 4, true, false⟩, ⟨8, 4, true, false⟩, ⟨9, 4, true, false⟩], 1, [(1, 384), (1, 70),
    (1, 520), (1, 48)]⟩, [(1, 4, 8), (2, 4, 8), (4, 4, 8), (8, 4, 8), (16, 4, 4), (32, 4, 4), (64,
    4, 4), (128, 4, 4), (256, 4, 4), (512, 4, 4)], 1023, 0, 1008, 15, 8, 32⟩),
  (791, ⟨4, 1, some 11, [(1, [(0, 2)]), (1, [(4, 2)])], [(2, [(5, -1), (6, 1)])]⟩, ⟨⟨4, [⟨0, 4,
    false, false⟩, ⟨1, 4, false, false⟩, ⟨2, 4, false, false⟩, ⟨3, 4, false, false⟩, ⟨4, 4, true,
    false⟩, ⟨5, 4, true, false⟩, ⟨6, 4, true, false⟩, ⟨7, 4, true, false⟩, ⟨8, 4, true, false⟩, ⟨9,
    4, true, false⟩], 1, [(1, 1), (1, 16), (2, 96)]⟩, [(1, 4, 8), (2, 4, 8), (4, 4, 8), (8, 4, 8),
    (16, 4, 4), (32, 4, 4), (64, 4, 4), (128, 4, 4), (256, 4, 4), (512, 4, 4)], 1023, 0, 1008, 15,
    8, 32⟩),
  (792, ⟨4, 1, some 11, [(2, [(5, 2), (9, -2), (10, 2)])], [(2, [(1, -1), (3, -1), (4, -1), (7,
    1)])]⟩, ⟨⟨4, [⟨0, 4, false, false⟩, ⟨1, 4, false, false⟩, ⟨2, 4, false, false⟩, ⟨3, 4, false,
    false⟩, ⟨4, 4, true, false⟩, ⟨5, 4, true, false⟩, ⟨6, 4, true, false⟩, ⟨7, 4, true, false⟩, ⟨9,
    4, true, false⟩, ⟨10, 4, true, false⟩], 1, [(2, 1568), (2, 154)]⟩, [(1, 4, 8), (2, 4, 8), (4,
    4, 8), (8, 4, 8), (16, 4, 4), (32, 4, 4), (64, 4, 4), (128, 4, 4), (512, 4, 4), (1024, 4, 4)],
    1791, 0, 1776, 15, 8, 32⟩),
  (793, ⟨4, 1, some 11, [(1, [(4, 2)]), (1, [(1, -2), (2, -2), (7, 2), (10, -2)])], [(1, [(5, -1),
    (6, 1)]), (1, [(8, 1), (9, -1)])]⟩, ⟨⟨4, [⟨0, 4, false, false⟩, ⟨1, 4, false, false⟩, ⟨2, 4,
    false, false⟩, ⟨4, 4, true, false⟩, ⟨5, 4, true, false⟩, ⟨6, 4, true, false⟩, ⟨7, 4, true,
    false⟩, ⟨8, 4, true, false⟩, ⟨9, 4, true, false⟩, ⟨10, 4, true, false⟩], 1, [(1, 16), (1,
    1158), (1, 96), (1, 768)]⟩, [(1, 4, 8), (2, 4, 8), (4, 4, 8), (16, 4, 4), (32, 4, 4), (64, 4,
    4), (128, 4, 4), (256, 4, 4), (512, 4, 4), (1024, 4, 4)], 2039, 0, 2032, 7, 8, 32⟩),
  (794, ⟨16, 4, none, [], []⟩, ⟨⟨16, [⟨0, 16, false, false⟩, ⟨1, 16, false, false⟩, ⟨2, 16, false,
    false⟩, ⟨3, 16, false, false⟩, ⟨4, 16, true, false⟩, ⟨5, 16, true, false⟩, ⟨6, 16, true,
    false⟩, ⟨7, 16, true, false⟩, ⟨8, 32, true, false⟩, ⟨10, 16, true, false⟩], 4, []⟩, [(1, 16,
    32), (2, 16, 32), (4, 16, 32), (8, 16, 32), (16, 16, 16), (32, 16, 16), (64, 16, 16), (128, 16,
    16), (256, 32, 32), (1024, 16, 16)], 1535, 0, 1520, 15, 32, 128⟩),
  (795, ⟨16, 4, none, [], []⟩, ⟨⟨16, [⟨0, 16, false, false⟩, ⟨1, 16, false, false⟩, ⟨2, 16, false,
    false⟩, ⟨3, 16, false, false⟩, ⟨4, 16, true, false⟩, ⟨5, 16, true, false⟩, ⟨6, 16, true,
    false⟩, ⟨7, 32, true, false⟩, ⟨9, 16, true, false⟩, ⟨10, 16, true, false⟩], 4, []⟩, [(1, 16,
    32), (2, 16, 32), (4, 16, 32), (8, 16, 32), (16, 16, 16), (32, 16, 16), (64, 16, 16), (128, 32,
    32), (512, 16, 16), (1024, 16, 16)], 1791, 0, 1776, 15, 32, 128⟩),
  (796, ⟨16, 4, none, [], []⟩, ⟨⟨16, [⟨0, 16, false, false⟩, ⟨1, 16, false, false⟩, ⟨2, 16, false,
    false⟩, ⟨3, 16, false, false⟩, ⟨4, 16, true, false⟩, ⟨5, 32, true, false⟩, ⟨6, 16, true,
    false⟩, ⟨7, 16, true, false⟩, ⟨8, 16, true, false⟩, ⟨9, 16, true, false⟩], 4, []⟩, [(1, 16,
    32), (2, 16, 32), (4, 16, 32), (8, 16, 32), (16, 16, 16), (32, 32, 32), (64, 16, 16), (128, 16,
    16), (256, 16, 16), (512, 16, 16)], 1023, 0, 1008, 15, 32, 128⟩),
  (797, ⟨16, 4, none, [], []⟩, ⟨⟨16, [⟨0, 16, false, false⟩, ⟨1, 16, false, false⟩, ⟨2, 16, false,
    false⟩, ⟨3, 16, false, false⟩, ⟨4, 16, true, false⟩, ⟨5, 16, true, false⟩, ⟨6, 16, true,
    false⟩, ⟨7, 32, true, false⟩, ⟨8, 16, true, false⟩, ⟨9, 16, true, false⟩], 4, []⟩, [(1, 16,
    32), (2, 16, 32), (4, 16, 32), (8, 16, 32), (16, 16, 16), (32, 16, 16), (64, 16, 16), (128, 32,
    32), (256, 16, 16), (512, 16, 16)], 1023, 0, 1008, 15, 32, 128⟩),
  (798, ⟨16, 4, none, [], []⟩, ⟨⟨16, [⟨0, 16, false, false⟩, ⟨1, 16, false, false⟩, ⟨2, 16, false,
    false⟩, ⟨3, 16, false, false⟩, ⟨4, 16, true, false⟩, ⟨5, 32, true, false⟩, ⟨6, 16, true,
    false⟩, ⟨8, 16, true, false⟩, ⟨9, 16, true, false⟩, ⟨10, 16, true, false⟩], 4, []⟩, [(1, 16,
    32), (2, 16, 32), (4, 16, 32), (8, 16, 32), (16, 16, 16), (32, 32, 32), (64, 16, 16), (256, 16,
    16), (512, 16, 16), (1024, 16, 16)], 1919, 0, 1904, 15, 32, 128⟩),
  (799, ⟨16, 4, none, [], []⟩, ⟨⟨16, [⟨0, 16, false, false⟩, ⟨1, 16, false, false⟩, ⟨3, 16, false,
    false⟩, ⟨4, 16, true, false⟩, ⟨5, 16, true, false⟩, ⟨6, 32, true, false⟩, ⟨7, 16, true, false⟩,
    ⟨8, 16, true, false⟩, ⟨9, 16, true, false⟩, ⟨10, 16, true, false⟩], 4, []⟩, [(1, 16, 32), (2,
    16, 32), (8, 16, 32), (16, 16, 16), (32, 16, 16), (64, 32, 32), (128, 16, 16), (256, 16, 16),
    (512, 16, 16), (1024, 16, 16)], 2043, 0, 2032, 11, 32, 128⟩),
  (800, ⟨16, 4, none, [], []⟩, ⟨⟨16, [⟨0, 16, false, false⟩, ⟨1, 16, false, false⟩, ⟨3, 16, false,
    false⟩, ⟨4, 16, true, false⟩, ⟨5, 16, true, false⟩, ⟨6, 16, true, false⟩, ⟨7, 32, true, false⟩,
    ⟨8, 16, true, false⟩, ⟨9, 16, true, false⟩, ⟨10, 16, true, false⟩], 4, []⟩, [(1, 16, 32), (2,
    16, 32), (8, 16, 32), (16, 16, 16), (32, 16, 16), (64, 16, 16), (128, 32, 32), (256, 16, 16),
    (512, 16, 16), (1024, 16, 16)], 2043, 0, 2032, 11, 32, 128⟩)]

/-- All rows of this list pass their check. -/
theorem shellRows29_ok : shellRows29.all shellRow = true := by decide +kernel

/-- Rows of functions that converge on the mass shell. -/
def shellRows30 : List (ℕ × Lab × Flat) := [
  (801, ⟨16, 4, none, [], []⟩, ⟨⟨16, [⟨0, 16, false, false⟩, ⟨1, 16, false, false⟩, ⟨2, 16, false,
    false⟩, ⟨3, 16, false, false⟩, ⟨5, 16, true, false⟩, ⟨6, 32, true, false⟩, ⟨7, 16, true,
    false⟩, ⟨8, 16, true, false⟩, ⟨9, 16, true, false⟩, ⟨10, 16, true, false⟩], 4, []⟩, [(1, 16,
    32), (2, 16, 32), (4, 16, 32), (8, 16, 32), (32, 16, 16), (64, 32, 32), (128, 16, 16), (256,
    16, 16), (512, 16, 16), (1024, 16, 16)], 2031, 0, 2016, 15, 32, 128⟩),
  (802, ⟨16, 4, none, [], []⟩, ⟨⟨16, [⟨0, 16, false, false⟩, ⟨1, 16, false, false⟩, ⟨2, 16, false,
    false⟩, ⟨3, 16, false, false⟩, ⟨4, 16, true, false⟩, ⟨5, 32, true, false⟩, ⟨6, 16, true,
    false⟩, ⟨7, 16, true, false⟩, ⟨8, 16, true, false⟩, ⟨9, 16, true, false⟩], 4, []⟩, [(1, 16,
    32), (2, 16, 32), (4, 16, 32), (8, 16, 32), (16, 16, 16), (32, 32, 32), (64, 16, 16), (128, 16,
    16), (256, 16, 16), (512, 16, 16)], 1023, 0, 1008, 15, 32, 128⟩),
  (803, ⟨16, 4, none, [], []⟩, ⟨⟨16, [⟨0, 16, false, false⟩, ⟨1, 16, false, false⟩, ⟨2, 16, false,
    false⟩, ⟨3, 16, false, false⟩, ⟨4, 16, true, false⟩, ⟨5, 16, true, false⟩, ⟨6, 32, true,
    false⟩, ⟨7, 16, true, false⟩, ⟨8, 16, true, false⟩, ⟨9, 16, true, false⟩], 4, []⟩, [(1, 16,
    32), (2, 16, 32), (4, 16, 32), (8, 16, 32), (16, 16, 16), (32, 16, 16), (64, 32, 32), (128, 16,
    16), (256, 16, 16), (512, 16, 16)], 1023, 0, 1008, 15, 32, 128⟩),
  (804, ⟨16, 4, none, [], []⟩, ⟨⟨16, [⟨0, 16, false, false⟩, ⟨1, 16, false, false⟩, ⟨2, 16, false,
    false⟩, ⟨3, 16, false, false⟩, ⟨4, 16, true, false⟩, ⟨5, 16, true, false⟩, ⟨6, 16, true,
    false⟩, ⟨7, 32, true, false⟩, ⟨8, 16, true, false⟩, ⟨9, 16, true, false⟩], 4, []⟩, [(1, 16,
    32), (2, 16, 32), (4, 16, 32), (8, 16, 32), (16, 16, 16), (32, 16, 16), (64, 16, 16), (128, 32,
    32), (256, 16, 16), (512, 16, 16)], 1023, 0, 1008, 15, 32, 128⟩),
  (805, ⟨16, 4, none, [], []⟩, ⟨⟨16, [⟨0, 16, false, false⟩, ⟨1, 16, false, false⟩, ⟨2, 16, false,
    false⟩, ⟨3, 16, false, false⟩, ⟨4, 16, true, false⟩, ⟨5, 32, true, false⟩, ⟨6, 16, true,
    false⟩, ⟨7, 16, true, false⟩, ⟨8, 16, true, false⟩, ⟨10, 16, true, false⟩], 4, []⟩, [(1, 16,
    32), (2, 16, 32), (4, 16, 32), (8, 16, 32), (16, 16, 16), (32, 32, 32), (64, 16, 16), (128, 16,
    16), (256, 16, 16), (1024, 16, 16)], 1535, 0, 1520, 15, 32, 128⟩),
  (806, ⟨16, 4, none, [], []⟩, ⟨⟨16, [⟨0, 16, false, false⟩, ⟨1, 16, false, false⟩, ⟨2, 16, false,
    false⟩, ⟨3, 16, false, false⟩, ⟨4, 16, true, false⟩, ⟨5, 16, true, false⟩, ⟨6, 32, true,
    false⟩, ⟨7, 16, true, false⟩, ⟨8, 16, true, false⟩, ⟨10, 16, true, false⟩], 4, []⟩, [(1, 16,
    32), (2, 16, 32), (4, 16, 32), (8, 16, 32), (16, 16, 16), (32, 16, 16), (64, 32, 32), (128, 16,
    16), (256, 16, 16), (1024, 16, 16)], 1535, 0, 1520, 15, 32, 128⟩),
  (807, ⟨16, 4, none, [], []⟩, ⟨⟨16, [⟨0, 16, false, false⟩, ⟨1, 16, false, false⟩, ⟨2, 16, false,
    false⟩, ⟨3, 16, false, false⟩, ⟨4, 16, true, false⟩, ⟨5, 16, true, false⟩, ⟨6, 16, true,
    false⟩, ⟨7, 32, true, false⟩, ⟨8, 16, true, false⟩, ⟨10, 16, true, false⟩], 4, []⟩, [(1, 16,
    32), (2, 16, 32), (4, 16, 32), (8, 16, 32), (16, 16, 16), (32, 16, 16), (64, 16, 16), (128, 32,
    32), (256, 16, 16), (1024, 16, 16)], 1535, 0, 1520, 15, 32, 128⟩),
  (808, ⟨16, 4, none, [], []⟩, ⟨⟨16, [⟨0, 16, false, false⟩, ⟨1, 16, false, false⟩, ⟨2, 16, false,
    false⟩, ⟨3, 16, false, false⟩, ⟨4, 16, true, false⟩, ⟨5, 16, true, false⟩, ⟨6, 16, true,
    false⟩, ⟨7, 16, true, false⟩, ⟨8, 32, true, false⟩, ⟨10, 16, true, false⟩], 4, []⟩, [(1, 16,
    32), (2, 16, 32), (4, 16, 32), (8, 16, 32), (16, 16, 16), (32, 16, 16), (64, 16, 16), (128, 16,
    16), (256, 32, 32), (1024, 16, 16)], 1535, 0, 1520, 15, 32, 128⟩),
  (809, ⟨16, 4, none, [], []⟩, ⟨⟨16, [⟨0, 16, false, false⟩, ⟨1, 16, false, false⟩, ⟨2, 16, false,
    false⟩, ⟨3, 16, false, false⟩, ⟨4, 16, true, false⟩, ⟨5, 32, true, false⟩, ⟨6, 16, true,
    false⟩, ⟨7, 16, true, false⟩, ⟨9, 16, true, false⟩, ⟨10, 16, true, false⟩], 4, []⟩, [(1, 16,
    32), (2, 16, 32), (4, 16, 32), (8, 16, 32), (16, 16, 16), (32, 32, 32), (64, 16, 16), (128, 16,
    16), (512, 16, 16), (1024, 16, 16)], 1791, 0, 1776, 15, 32, 128⟩),
  (810, ⟨16, 4, none, [], []⟩, ⟨⟨16, [⟨0, 16, false, false⟩, ⟨1, 16, false, false⟩, ⟨2, 16, false,
    false⟩, ⟨3, 16, false, false⟩, ⟨4, 16, true, false⟩, ⟨6, 32, true, false⟩, ⟨7, 16, true,
    false⟩, ⟨8, 16, true, false⟩, ⟨9, 16, true, false⟩, ⟨10, 16, true, false⟩], 4, []⟩, [(1, 16,
    32), (2, 16, 32), (4, 16, 32), (8, 16, 32), (16, 16, 16), (64, 32, 32), (128, 16, 16), (256,
    16, 16), (512, 16, 16), (1024, 16, 16)], 2015, 0, 2000, 15, 32, 128⟩),
  (811, ⟨16, 4, none, [], []⟩, ⟨⟨16, [⟨1, 16, false, false⟩, ⟨2, 16, false, false⟩, ⟨3, 16, false,
    false⟩, ⟨4, 16, true, false⟩, ⟨5, 32, true, false⟩, ⟨6, 16, true, false⟩, ⟨7, 16, true, false⟩,
    ⟨8, 16, true, false⟩, ⟨9, 16, true, false⟩, ⟨10, 16, true, false⟩], 4, []⟩, [(2, 16, 32), (4,
    16, 32), (8, 16, 32), (16, 16, 16), (32, 32, 32), (64, 16, 16), (128, 16, 16), (256, 16, 16),
    (512, 16, 16), (1024, 16, 16)], 2046, 0, 2032, 14, 32, 128⟩)]

/-- All rows of this list pass their check. -/
theorem shellRows30_ok : shellRows30.all shellRow = true := by decide +kernel

end QED.FourLoop.GroupV.OtherFive
