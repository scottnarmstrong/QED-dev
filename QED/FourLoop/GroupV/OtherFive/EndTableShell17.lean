/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.OtherFive.EndChecks

/-!
# The functions of the other five sets that converge on the mass shell, part 17

* `shellRows33`, `shellRows34`: the rows of the checks, each list with its theorem.
-/

@[expose] public section

open QED.DimReg.GaussCert QED.FourLoop.Ends

namespace QED.FourLoop.GroupV.OtherFive

/-- Rows of functions that converge on the mass shell. -/
def shellRows33 : List (ℕ × Lab × Flat) := [
  (828, ⟨4, 1, some 11, [(1, [(5, 2), (8, -2), (9, 2)]), (1, [(2, -2), (3, -2), (4, -2), (7, 2)])],
    [(1, [(6, 1)]), (1, [(0, 1), (1, 1), (10, 1)])]⟩, ⟨⟨4, [⟨0, 4, false, false⟩, ⟨1, 4, false,
    false⟩, ⟨2, 4, false, false⟩, ⟨3, 4, false, false⟩, ⟨4, 4, true, false⟩, ⟨5, 4, true, false⟩,
    ⟨6, 4, true, false⟩, ⟨7, 4, true, false⟩, ⟨8, 4, true, false⟩, ⟨9, 4, true, false⟩, ⟨10, 4,
    true, false⟩], 1, [(1, 800), (1, 156), (1, 64), (1, 1027)]⟩, [(1, 4, 8), (2, 4, 8), (4, 4, 8),
    (8, 4, 8), (16, 4, 4), (32, 4, 4), (64, 4, 4), (128, 4, 4), (256, 4, 4), (512, 4, 4), (1024, 4,
    4)], 2047, 0, 2032, 15, 8, 32⟩),
  (837, ⟨4, 1, some 11, [(2, [(2, 2)])], [(2, [(0, -1), (5, 1), (9, 1)])]⟩, ⟨⟨4, [⟨0, 4, false,
    false⟩, ⟨1, 4, false, false⟩, ⟨2, 4, false, false⟩, ⟨3, 4, false, false⟩, ⟨4, 4, true, false⟩,
    ⟨5, 4, true, false⟩, ⟨6, 4, true, false⟩, ⟨7, 4, true, false⟩, ⟨8, 4, true, false⟩, ⟨9, 4,
    true, false⟩, ⟨10, 4, true, false⟩], 1, [(2, 4), (2, 545)]⟩, [(1, 4, 8), (2, 4, 8), (4, 4, 8),
    (8, 4, 8), (16, 4, 4), (32, 4, 4), (64, 4, 4), (128, 4, 4), (256, 4, 4), (512, 4, 4), (1024, 4,
    4)], 2047, 0, 2032, 15, 8, 32⟩),
  (838, ⟨4, 1, some 11, [(1, [(1, 2), (4, 2)]), (1, [(2, -2), (6, 2)])], [(1, [(9, 1)]), (1, [(5,
    1), (7, -1), (8, 1), (10, 1)])]⟩, ⟨⟨4, [⟨0, 4, false, false⟩, ⟨1, 4, false, false⟩, ⟨2, 4,
    false, false⟩, ⟨3, 4, false, false⟩, ⟨4, 4, true, false⟩, ⟨5, 4, true, false⟩, ⟨6, 4, true,
    false⟩, ⟨7, 4, true, false⟩, ⟨8, 4, true, false⟩, ⟨9, 4, true, false⟩, ⟨10, 4, true, false⟩],
    1, [(1, 18), (1, 68), (1, 512), (1, 1440)]⟩, [(1, 4, 8), (2, 4, 8), (4, 4, 8), (8, 4, 8), (16,
    4, 4), (32, 4, 4), (64, 4, 4), (128, 4, 4), (256, 4, 4), (512, 4, 4), (1024, 4, 4)], 2047, 0,
    2032, 15, 8, 32⟩),
  (846, ⟨4, 1, some 11, [(1, [(0, 2)]), (1, [(3, -2), (5, 2), (7, -2), (9, 2)])], [(1, [(1, 1)]),
    (1, [(2, -1), (8, 1), (10, -1)])]⟩, ⟨⟨4, [⟨0, 4, false, false⟩, ⟨1, 4, false, false⟩, ⟨2, 4,
    false, false⟩, ⟨3, 4, false, false⟩, ⟨4, 4, true, false⟩, ⟨5, 4, true, false⟩, ⟨6, 4, true,
    false⟩, ⟨7, 4, true, false⟩, ⟨8, 4, true, false⟩, ⟨9, 4, true, false⟩, ⟨10, 4, true, false⟩],
    1, [(1, 1), (1, 680), (1, 2), (1, 1284)]⟩, [(1, 4, 8), (2, 4, 8), (4, 4, 8), (8, 4, 8), (16, 4,
    4), (32, 4, 4), (64, 4, 4), (128, 4, 4), (256, 4, 4), (512, 4, 4), (1024, 4, 4)], 2047, 0,
    2032, 15, 8, 32⟩),
  (847, ⟨4, 1, some 11, [(1, [(0, 2)]), (1, [(4, 2)])], [(1, [(3, 1)]), (1, [(10, 1)])]⟩, ⟨⟨4, [⟨0,
    4, false, false⟩, ⟨1, 4, false, false⟩, ⟨2, 4, false, false⟩, ⟨3, 4, false, false⟩, ⟨4, 4,
    true, false⟩, ⟨5, 4, true, false⟩, ⟨6, 4, true, false⟩, ⟨7, 4, true, false⟩, ⟨8, 4, true,
    false⟩, ⟨9, 4, true, false⟩, ⟨10, 4, true, false⟩], 1, [(1, 1), (1, 16), (1, 8), (1, 1024)]⟩,
    [(1, 4, 8), (2, 4, 8), (4, 4, 8), (8, 4, 8), (16, 4, 4), (32, 4, 4), (64, 4, 4), (128, 4, 4),
    (256, 4, 4), (512, 4, 4), (1024, 4, 4)], 2047, 0, 2032, 15, 8, 32⟩)]

/-- All rows of this list pass their check. -/
theorem shellRows33_ok : shellRows33.all shellRow = true := by decide +kernel

/-- Rows of functions that converge on the mass shell. -/
def shellRows34 : List (ℕ × Lab × Flat) := [
  (848, ⟨4, 1, some 11, [(1, [(4, 2)]), (1, [(1, -2), (5, 2)])], [(1, [(0, -1), (2, -1), (6, 1)]),
    (1, [(7, 1), (8, -1), (9, 1)])]⟩, ⟨⟨4, [⟨0, 4, false, false⟩, ⟨1, 4, false, false⟩, ⟨2, 4,
    false, false⟩, ⟨3, 4, false, false⟩, ⟨4, 4, true, false⟩, ⟨5, 4, true, false⟩, ⟨6, 4, true,
    false⟩, ⟨7, 4, true, false⟩, ⟨8, 4, true, false⟩, ⟨9, 4, true, false⟩, ⟨10, 4, true, false⟩],
    1, [(1, 16), (1, 34), (1, 69), (1, 896)]⟩, [(1, 4, 8), (2, 4, 8), (4, 4, 8), (8, 4, 8), (16, 4,
    4), (32, 4, 4), (64, 4, 4), (128, 4, 4), (256, 4, 4), (512, 4, 4), (1024, 4, 4)], 2047, 0,
    2032, 15, 8, 32⟩),
  (849, ⟨4, 1, some 11, [(2, [(6, 2), (8, -2), (10, 2)])], [(2, [(0, -1), (2, -1), (3, -1), (7,
    1)])]⟩, ⟨⟨4, [⟨0, 4, false, false⟩, ⟨1, 4, false, false⟩, ⟨2, 4, false, false⟩, ⟨3, 4, false,
    false⟩, ⟨4, 4, true, false⟩, ⟨5, 4, true, false⟩, ⟨6, 4, true, false⟩, ⟨7, 4, true, false⟩, ⟨8,
    4, true, false⟩, ⟨9, 4, true, false⟩, ⟨10, 4, true, false⟩], 1, [(2, 1344), (2, 141)]⟩, [(1, 4,
    8), (2, 4, 8), (4, 4, 8), (8, 4, 8), (16, 4, 4), (32, 4, 4), (64, 4, 4), (128, 4, 4), (256, 4,
    4), (512, 4, 4), (1024, 4, 4)], 2047, 0, 2032, 15, 8, 32⟩),
  (850, ⟨4, 1, some 11, [(2, [(0, 2)])], [(2, [(4, -1), (5, 1)])]⟩, ⟨⟨4, [⟨0, 4, false, false⟩, ⟨1,
    4, false, false⟩, ⟨2, 4, false, false⟩, ⟨3, 4, false, false⟩, ⟨4, 4, true, false⟩, ⟨5, 4, true,
    false⟩, ⟨6, 4, true, false⟩, ⟨7, 4, true, false⟩, ⟨8, 4, true, false⟩, ⟨9, 4, true, false⟩,
    ⟨10, 4, true, false⟩], 1, [(2, 1), (2, 48)]⟩, [(1, 4, 8), (2, 4, 8), (4, 4, 8), (8, 4, 8), (16,
    4, 4), (32, 4, 4), (64, 4, 4), (128, 4, 4), (256, 4, 4), (512, 4, 4), (1024, 4, 4)], 2047, 0,
    2032, 15, 8, 32⟩),
  (851, ⟨4, 1, some 11, [(2, [(4, 2)])], [(2, [(0, -1), (2, -1), (3, -1), (7, 1)])]⟩, ⟨⟨4, [⟨0, 4,
    false, false⟩, ⟨1, 4, false, false⟩, ⟨2, 4, false, false⟩, ⟨3, 4, false, false⟩, ⟨4, 4, true,
    false⟩, ⟨5, 4, true, false⟩, ⟨6, 4, true, false⟩, ⟨7, 4, true, false⟩, ⟨8, 4, true, false⟩, ⟨9,
    4, true, false⟩, ⟨10, 4, true, false⟩], 1, [(2, 16), (2, 141)]⟩, [(1, 4, 8), (2, 4, 8), (4, 4,
    8), (8, 4, 8), (16, 4, 4), (32, 4, 4), (64, 4, 4), (128, 4, 4), (256, 4, 4), (512, 4, 4),
    (1024, 4, 4)], 2047, 0, 2032, 15, 8, 32⟩),
  (852, ⟨4, 1, some 11, [(2, [(4, 2), (5, -2), (8, 2), (10, -2)])], [(1, [(0, 1)]), (1, [(4,
    1)])]⟩, ⟨⟨4, [⟨0, 4, false, false⟩, ⟨1, 4, false, false⟩, ⟨2, 4, false, false⟩, ⟨3, 4, false,
    false⟩, ⟨4, 8, true, false⟩, ⟨5, 4, true, false⟩, ⟨6, 4, true, false⟩, ⟨7, 4, true, false⟩, ⟨8,
    4, true, false⟩, ⟨9, 4, true, false⟩, ⟨10, 4, true, false⟩], 1, [(2, 1328), (1, 1), (1, 16)]⟩,
    [(1, 4, 8), (2, 4, 8), (4, 4, 8), (8, 4, 8), (16, 8, 8), (32, 4, 4), (64, 4, 4), (128, 4, 4),
    (256, 4, 4), (512, 4, 4), (1024, 4, 4)], 2047, 0, 2032, 15, 8, 32⟩)]

/-- All rows of this list pass their check. -/
theorem shellRows34_ok : shellRows34.all shellRow = true := by decide +kernel

end QED.FourLoop.GroupV.OtherFive
