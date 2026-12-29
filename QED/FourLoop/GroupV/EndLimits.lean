/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Ends.PowerFast
public import QED.FourLoop.GroupV.EndIdent
public import QED.FourLoop.GroupV.EndRanks

/-!
# The limits of the functions with a numerator of set 3

The thirty-four functions with a numerator are single labels of further families. A finite check for
each label gives the convergence of its integral on the mass shell, and so for all `z ≤ 1`.

* `numLabels`: the labels with the data of the check;
* `tendsto_numLabel`: **the limit for `d → 4` and `z → z₀`**, for `z₀ ≤ 1`;
* `tendsto_endRows`: the limit for `d → 4` at one `z ≤ 1`, for the labels of `endRows`.
-/

@[expose] public section

open Filter Topology MeasureTheory QED.DimReg QED.DimReg.GaussCert QED.DimReg.LineCone
open QED.FourLoop.Ends QED.DimReg.DilVal
open QED.FourLoop.SetThree.Num (toFour)

namespace QED.FourLoop.GroupV

/-- The labels with a numerator, each with the data of its check. -/
def numLabels : List ((ℕ × Lab) × Flat) := [
  ((1253785716886304631, ⟨4, 1, some 11, [(2, [(1, -2), (5, 2)])], [(2, [(6, -1), (7, 1)])]⟩),
    ⟨⟨4, [⟨0, 4, false, false⟩, ⟨1, 4, false, false⟩, ⟨2, 4, false, false⟩, ⟨3, 4, false, false⟩,
    ⟨4, 4, true, false⟩, ⟨5, 4, true, false⟩, ⟨6, 4, true, false⟩, ⟨7, 4, true, false⟩, ⟨8, 4,
    true, false⟩, ⟨9, 4, true, false⟩, ⟨10, 4, true, false⟩], 1, [(2, 34), (2, 192)]⟩, [(1, 4, 8),
    (2, 4, 8), (4, 4, 8), (8, 4, 8), (16, 4, 4), (32, 4, 4), (64, 4, 4), (128, 4, 4), (256, 4, 4),
    (512, 4, 4), (1024, 4, 4)], 2047, 0, 2032, 15, 8, 32⟩),
  ((1325843310907455351, ⟨4, 1, some 11, [(2, [(5, 2), (7, -2), (9, 2), (10, -2)])], [(2, [(1,
    1)])]⟩), ⟨⟨4, [⟨0, 4, false, false⟩, ⟨1, 4, false, false⟩, ⟨2, 4, false, false⟩, ⟨3, 4, false,
    false⟩, ⟨4, 4, true, false⟩, ⟨5, 4, true, false⟩, ⟨7, 4, true, false⟩, ⟨8, 4, true, false⟩,
    ⟨9, 4, true, false⟩, ⟨10, 4, true, false⟩], 1, [(2, 1696), (2, 2)]⟩, [(1, 4, 8), (2, 4, 8),
    (4, 4, 8), (8, 4, 8), (16, 4, 4), (32, 4, 4), (128, 4, 4), (256, 4, 4), (512, 4, 4), (1024, 4,
    4)], 1983, 0, 1968, 15, 8, 32⟩),
  ((1253785716869527415, ⟨4, 1, some 11, [(2, [(0, 2)])], [(2, [(2, 1)])]⟩), ⟨⟨4, [⟨0, 4, false,
    false⟩, ⟨1, 4, false, false⟩, ⟨2, 4, false, false⟩, ⟨3, 4, false, false⟩, ⟨4, 4, true, false⟩,
    ⟨5, 4, true, false⟩, ⟨7, 4, true, false⟩, ⟨8, 4, true, false⟩, ⟨9, 4, true, false⟩, ⟨10, 4,
    true, false⟩], 1, [(2, 1), (2, 4)]⟩, [(1, 4, 8), (2, 4, 8), (4, 4, 8), (8, 4, 8), (16, 4, 4),
    (32, 4, 4), (128, 4, 4), (256, 4, 4), (512, 4, 4), (1024, 4, 4)], 1983, 0, 1968, 15, 8, 32⟩),
  ((1397900904945383287, ⟨4, 1, some 11, [(2, [(0, -2), (5, 2)])], [(2, [(2, 1)])]⟩), ⟨⟨4, [⟨0, 4,
    false, false⟩, ⟨1, 4, false, false⟩, ⟨2, 4, false, false⟩, ⟨3, 4, false, false⟩, ⟨4, 4, true,
    false⟩, ⟨5, 4, true, false⟩, ⟨7, 4, true, false⟩, ⟨8, 4, true, false⟩, ⟨9, 4, true, false⟩,
    ⟨10, 4, true, false⟩], 1, [(2, 33), (2, 4)]⟩, [(1, 4, 8), (2, 4, 8), (4, 4, 8), (8, 4, 8),
    (16, 4, 4), (32, 4, 4), (128, 4, 4), (256, 4, 4), (512, 4, 4), (1024, 4, 4)], 1983, 0, 1968,
    15, 8, 32⟩),
  ((1253785716885321591, ⟨4, 1, some 11, [(2, [(0, 2)])], [(2, [(2, 1)])]⟩), ⟨⟨4, [⟨0, 4, false,
    false⟩, ⟨1, 4, false, false⟩, ⟨2, 4, false, false⟩, ⟨3, 4, false, false⟩, ⟨4, 8, true, false⟩,
    ⟨6, 4, true, false⟩, ⟨7, 4, true, false⟩, ⟨8, 4, true, false⟩, ⟨9, 4, true, false⟩, ⟨10, 4,
    true, false⟩], 1, [(2, 1), (2, 4)]⟩, [(1, 4, 8), (2, 4, 8), (4, 4, 8), (8, 4, 8), (16, 8, 8),
    (64, 4, 4), (128, 4, 4), (256, 4, 4), (512, 4, 4), (1024, 4, 4)], 2015, 0, 2000, 15, 8, 32⟩),
  ((1397900904963143543, ⟨4, 1, some 11, [(2, [(6, 2)])], [(2, [(0, 1), (5, -1), (7, 1)])]⟩), ⟨⟨4,
    [⟨0, 4, false, false⟩, ⟨1, 4, false, false⟩, ⟨2, 4, false, false⟩, ⟨3, 4, false, false⟩, ⟨5,
    8, true, false⟩, ⟨6, 4, true, false⟩, ⟨7, 4, true, false⟩, ⟨8, 4, true, false⟩, ⟨9, 4, true,
    false⟩, ⟨10, 4, true, false⟩], 1, [(2, 64), (2, 161)]⟩, [(1, 4, 8), (2, 4, 8), (4, 4, 8), (8,
    4, 8), (32, 8, 8), (64, 4, 4), (128, 4, 4), (256, 4, 4), (512, 4, 4), (1024, 4, 4)], 2031, 0,
    2016, 15, 8, 32⟩),
  ((1469958499000088423, ⟨4, 1, some 11, [(1, [(6, 2)]), (1, [(0, -2), (5, 2)])], [(1, [(2, -1),
    (8, 1), (10, -1)]), (1, [(3, 1), (7, 1), (9, -1)])]⟩), ⟨⟨4, [⟨0, 4, false, false⟩, ⟨2, 4,
    false, false⟩, ⟨3, 4, false, false⟩, ⟨4, 4, true, false⟩, ⟨5, 4, true, false⟩, ⟨6, 4, true,
    false⟩, ⟨7, 4, true, false⟩, ⟨8, 4, true, false⟩, ⟨9, 4, true, false⟩, ⟨10, 4, true, false⟩],
    1, [(1, 64), (1, 33), (1, 1284), (1, 648)]⟩, [(1, 4, 8), (4, 4, 8), (8, 4, 8), (16, 4, 4),
    (32, 4, 4), (64, 4, 4), (128, 4, 4), (256, 4, 4), (512, 4, 4), (1024, 4, 4)], 2045, 0, 2032,
    13, 8, 32⟩),
  ((1397900904962160487, ⟨4, 1, some 11, [(1, [(6, 2)]), (1, [(2, -2), (8, 2), (10, -2)])], [(1,
    [(3, -1), (9, 1)]), (1, [(4, 1), (5, -1), (7, 1)])]⟩), ⟨⟨4, [⟨0, 4, false, false⟩, ⟨2, 4,
    false, false⟩, ⟨3, 4, false, false⟩, ⟨4, 4, true, false⟩, ⟨5, 4, true, false⟩, ⟨6, 4, true,
    false⟩, ⟨7, 4, true, false⟩, ⟨8, 4, true, false⟩, ⟨9, 4, true, false⟩, ⟨10, 4, true, false⟩],
    1, [(1, 64), (1, 1284), (1, 520), (1, 176)]⟩, [(1, 4, 8), (4, 4, 8), (8, 4, 8), (16, 4, 4),
    (32, 4, 4), (64, 4, 4), (128, 4, 4), (256, 4, 4), (512, 4, 4), (1024, 4, 4)], 2045, 0, 2032,
    13, 8, 32⟩),
  ((1542016093038016359, ⟨4, 1, some 11, [(1, [(2, -2), (7, 2)]), (1, [(3, -2), (8, 2), (10,
    -2)])], [(1, [(6, 1)]), (1, [(0, -1), (5, 1)])]⟩), ⟨⟨4, [⟨0, 4, false, false⟩, ⟨2, 4, false,
    false⟩, ⟨3, 4, false, false⟩, ⟨4, 4, true, false⟩, ⟨5, 4, true, false⟩, ⟨6, 4, true, false⟩,
    ⟨7, 4, true, false⟩, ⟨8, 4, true, false⟩, ⟨9, 4, true, false⟩, ⟨10, 4, true, false⟩], 1, [(1,
    132), (1, 1288), (1, 64), (1, 33)]⟩, [(1, 4, 8), (4, 4, 8), (8, 4, 8), (16, 4, 4), (32, 4, 4),
    (64, 4, 4), (128, 4, 4), (256, 4, 4), (512, 4, 4), (1024, 4, 4)], 2045, 0, 2032, 13, 8, 32⟩),
  ((1614073687059167095, ⟨4, 1, some 11, [(2, [(5, 2), (7, -2), (8, 2), (9, -2)])], [(2, [(1,
    1)])]⟩), ⟨⟨4, [⟨0, 4, false, false⟩, ⟨1, 4, false, false⟩, ⟨2, 4, false, false⟩, ⟨3, 4, false,
    false⟩, ⟨4, 4, true, false⟩, ⟨5, 4, true, false⟩, ⟨7, 4, true, false⟩, ⟨8, 4, true, false⟩,
    ⟨9, 4, true, false⟩, ⟨10, 4, true, false⟩], 1, [(2, 928), (2, 2)]⟩, [(1, 4, 8), (2, 4, 8), (4,
    4, 8), (8, 4, 8), (16, 4, 4), (32, 4, 4), (128, 4, 4), (256, 4, 4), (512, 4, 4), (1024, 4,
    4)], 1983, 0, 1968, 15, 8, 32⟩),
  ((1686131345521604471, ⟨4, 1, some 11, [(2, [(0, 2)])], [(2, [(3, -1), (9, 1)])]⟩), ⟨⟨4, [⟨0, 4,
    false, false⟩, ⟨1, 4, false, false⟩, ⟨2, 4, false, false⟩, ⟨3, 4, false, false⟩, ⟨4, 4, true,
    false⟩, ⟨5, 4, true, false⟩, ⟨7, 4, true, false⟩, ⟨9, 8, true, false⟩, ⟨10, 4, true, false⟩],
    1, [(2, 1), (2, 520)]⟩, [(1, 4, 8), (2, 4, 8), (4, 4, 8), (8, 4, 8), (16, 4, 4), (32, 4, 4),
    (128, 4, 4), (512, 8, 8), (1024, 4, 4)], 1727, 0, 1712, 15, 8, 32⟩),
  ((1686131281130649191, ⟨4, 1, some 11, [(2, [(4, 2)])], [(2, [(3, -1), (9, 1)])]⟩), ⟨⟨4, [⟨0, 4,
    false, false⟩, ⟨3, 4, false, false⟩, ⟨4, 4, true, false⟩, ⟨5, 4, true, false⟩, ⟨6, 8, true,
    false⟩, ⟨7, 4, true, false⟩, ⟨8, 4, true, false⟩, ⟨9, 4, true, false⟩, ⟨10, 4, true, false⟩],
    1, [(2, 16), (2, 520)]⟩, [(1, 4, 8), (8, 4, 8), (16, 4, 4), (32, 4, 4), (64, 8, 8), (128, 4,
    4), (256, 4, 4), (512, 4, 4), (1024, 4, 4)], 2041, 0, 2032, 9, 8, 32⟩),
  ((1758187779918362487, ⟨4, 1, some 11, [(2, [(5, 2), (8, -2), (9, 2)])], [(2, [(2, 1), (7, -1),
    (8, 1)])]⟩), ⟨⟨4, [⟨0, 4, false, false⟩, ⟨1, 4, false, false⟩, ⟨2, 4, false, false⟩, ⟨3, 4,
    false, false⟩, ⟨4, 4, true, false⟩, ⟨5, 4, true, false⟩, ⟨7, 4, true, false⟩, ⟨8, 8, true,
    false⟩, ⟨9, 4, true, false⟩], 1, [(2, 800), (2, 388)]⟩, [(1, 4, 8), (2, 4, 8), (4, 4, 8), (8,
    4, 8), (16, 4, 4), (32, 4, 4), (128, 4, 4), (256, 8, 8), (512, 4, 4)], 959, 0, 944, 15, 8,
    32⟩),
  ((1830247568432920423, ⟨4, 1, some 11, [(1, [(4, -2), (5, 2)]), (1, [(2, -2), (3, -2), (8,
    2)])], [(1, [(3, 1)]), (1, [(10, 1)])]⟩), ⟨⟨4, [⟨0, 4, false, false⟩, ⟨2, 4, false, false⟩,
    ⟨3, 4, false, false⟩, ⟨4, 4, true, false⟩, ⟨5, 4, true, false⟩, ⟨6, 4, true, false⟩, ⟨8, 4,
    true, false⟩, ⟨9, 4, true, false⟩, ⟨10, 8, true, false⟩], 1, [(1, 48), (1, 268), (1, 8), (1,
    1024)]⟩, [(1, 4, 8), (4, 4, 8), (8, 4, 8), (16, 4, 4), (32, 4, 4), (64, 4, 4), (256, 4, 4),
    (512, 4, 4), (1024, 8, 8)], 1917, 0, 1904, 13, 8, 32⟩),
  ((1325843310908438391, ⟨4, 1, some 11, [(2, [(0, 2)])], [(2, [(2, -1), (3, -1), (8, 1)])]⟩),
    ⟨⟨4, [⟨0, 4, false, false⟩, ⟨1, 4, false, false⟩, ⟨2, 4, false, false⟩, ⟨3, 4, false, false⟩,
    ⟨5, 8, true, false⟩, ⟨7, 4, true, false⟩, ⟨8, 4, true, false⟩, ⟨9, 4, true, false⟩, ⟨10, 4,
    true, false⟩], 1, [(2, 1), (2, 268)]⟩, [(1, 4, 8), (2, 4, 8), (4, 4, 8), (8, 4, 8), (32, 8,
    8), (128, 4, 4), (256, 4, 4), (512, 4, 4), (1024, 4, 4)], 1967, 0, 1952, 15, 8, 32⟩),
  ((1902304063211861879, ⟨4, 1, some 11, [(2, [(2, 2), (3, 2), (5, 2), (8, -2)])], [(2, [(1, 1),
    (7, -1), (9, 1)])]⟩), ⟨⟨4, [⟨0, 4, false, false⟩, ⟨1, 4, false, false⟩, ⟨2, 4, false, false⟩,
    ⟨3, 4, false, false⟩, ⟨5, 8, true, false⟩, ⟨7, 4, true, false⟩, ⟨8, 4, true, false⟩, ⟨9, 4,
    true, false⟩, ⟨10, 4, true, false⟩], 1, [(2, 300), (2, 642)]⟩, [(1, 4, 8), (2, 4, 8), (4, 4,
    8), (8, 4, 8), (32, 8, 8), (128, 4, 4), (256, 4, 4), (512, 4, 4), (1024, 4, 4)], 1967, 0,
    1952, 15, 8, 32⟩),
  ((1974361657249855335, ⟨4, 1, some 11, [(1, [(9, 2), (10, -2)]), (1, [(3, -2), (4, 2), (5, -2),
    (8, 2)])], [(1, [(7, 1)]), (1, [(0, -1), (2, 1), (5, 1)])]⟩), ⟨⟨4, [⟨0, 4, false, false⟩, ⟨2,
    4, false, false⟩, ⟨3, 4, false, false⟩, ⟨4, 4, true, false⟩, ⟨5, 8, true, false⟩, ⟨7, 4, true,
    false⟩, ⟨8, 4, true, false⟩, ⟨9, 4, true, false⟩, ⟨10, 4, true, false⟩], 1, [(1, 1536), (1,
    312), (1, 128), (1, 37)]⟩, [(1, 4, 8), (4, 4, 8), (8, 4, 8), (16, 4, 4), (32, 8, 8), (128, 4,
    4), (256, 4, 4), (512, 4, 4), (1024, 4, 4)], 1981, 0, 1968, 13, 8, 32⟩),
  ((1253786816397928295, ⟨4, 1, some 11, [(2, [(5, 2), (8, -2), (9, 2)])], [(2, [(2, 1)])]⟩), ⟨⟨4,
    [⟨0, 4, false, false⟩, ⟨2, 4, false, false⟩, ⟨4, 4, true, false⟩, ⟨5, 4, true, false⟩, ⟨6, 4,
    true, false⟩, ⟨7, 4, true, false⟩, ⟨8, 4, true, false⟩, ⟨9, 4, true, false⟩, ⟨10, 8, true,
    false⟩], 1, [(2, 800), (2, 4)]⟩, [(1, 4, 8), (4, 4, 8), (16, 4, 4), (32, 4, 4), (64, 4, 4),
    (128, 4, 4), (256, 4, 4), (512, 4, 4), (1024, 8, 8)], 2037, 0, 2032, 5, 8, 32⟩),
  ((1325843310925281126, ⟨4, 1, some 11, [(2, [(4, 2)])], [(2, [(2, -1), (3, -1), (8, 1)])]⟩),
    ⟨⟨4, [⟨2, 4, false, false⟩, ⟨3, 4, false, false⟩, ⟨4, 4, true, false⟩, ⟨5, 8, true, false⟩,
    ⟨6, 4, true, false⟩, ⟨7, 4, true, false⟩, ⟨8, 4, true, false⟩, ⟨9, 4, true, false⟩, ⟨10, 4,
    true, false⟩], 1, [(2, 16), (2, 268)]⟩, [(4, 4, 8), (8, 4, 8), (16, 4, 4), (32, 8, 8), (64, 4,
    4), (128, 4, 4), (256, 4, 4), (512, 4, 4), (1024, 4, 4)], 2044, 0, 2032, 12, 8, 32⟩),
  ((1902304063228704614, ⟨4, 1, some 11, [(2, [(2, 2), (3, 2), (5, 2), (8, -2)])], [(2, [(6, 1),
    (7, -1), (9, 1)])]⟩), ⟨⟨4, [⟨2, 4, false, false⟩, ⟨3, 4, false, false⟩, ⟨4, 4, true, false⟩,
    ⟨5, 8, true, false⟩, ⟨6, 4, true, false⟩, ⟨7, 4, true, false⟩, ⟨8, 4, true, false⟩, ⟨9, 4,
    true, false⟩, ⟨10, 4, true, false⟩], 1, [(2, 300), (2, 704)]⟩, [(4, 4, 8), (8, 4, 8), (16, 4,
    4), (32, 8, 8), (64, 4, 4), (128, 4, 4), (256, 4, 4), (512, 4, 4), (1024, 4, 4)], 2044, 0,
    2032, 12, 8, 32⟩),
  ((2046419251555170151, ⟨4, 1, some 11, [(2, [(3, -2), (4, 2), (8, 2), (10, -2)])], [(2, [(7,
    1)])]⟩), ⟨⟨4, [⟨0, 4, false, false⟩, ⟨2, 4, false, false⟩, ⟨3, 4, false, false⟩, ⟨4, 4, true,
    false⟩, ⟨5, 4, true, false⟩, ⟨7, 8, true, false⟩, ⟨8, 4, true, false⟩, ⟨9, 4, true, false⟩,
    ⟨10, 4, true, false⟩], 1, [(2, 1304), (2, 128)]⟩, [(1, 4, 8), (4, 4, 8), (8, 4, 8), (16, 4,
    4), (32, 4, 4), (128, 8, 8), (256, 4, 4), (512, 4, 4), (1024, 4, 4)], 1981, 0, 1968, 13, 8,
    32⟩),
  ((1542016161757488999, ⟨4, 1, some 11, [(1, [(7, 2), (10, -2)]), (1, [(8, 2), (9, -2)])], [(1,
    [(6, 1)]), (1, [(4, -1), (5, 1)])]⟩), ⟨⟨4, [⟨0, 4, false, false⟩, ⟨2, 4, false, false⟩, ⟨4, 4,
    true, false⟩, ⟨5, 4, true, false⟩, ⟨6, 4, true, false⟩, ⟨7, 4, true, false⟩, ⟨8, 4, true,
    false⟩, ⟨9, 8, true, false⟩, ⟨10, 4, true, false⟩], 1, [(1, 1152), (1, 768), (1, 64), (1,
    48)]⟩, [(1, 4, 8), (4, 4, 8), (16, 4, 4), (32, 4, 4), (64, 4, 4), (128, 4, 4), (256, 4, 4),
    (512, 8, 8), (1024, 4, 4)], 2037, 0, 2032, 5, 8, 32⟩),
  ((2118476845342488422, ⟨4, 1, some 11, [(2, [(4, 2)])], [(2, [(8, 1), (9, -1)])]⟩), ⟨⟨4, [⟨2, 4,
    false, false⟩, ⟨3, 4, false, false⟩, ⟨4, 4, true, false⟩, ⟨5, 8, true, false⟩, ⟨6, 4, true,
    false⟩, ⟨7, 4, true, false⟩, ⟨8, 4, true, false⟩, ⟨9, 4, true, false⟩, ⟨10, 4, true, false⟩],
    1, [(2, 16), (2, 768)]⟩, [(4, 4, 8), (8, 4, 8), (16, 4, 4), (32, 8, 8), (64, 4, 4), (128, 4,
    4), (256, 4, 4), (512, 4, 4), (1024, 4, 4)], 2044, 0, 2032, 12, 8, 32⟩),
  ((1614073687060150135, ⟨4, 1, some 11, [(2, [(0, 2)])], [(2, [(9, 1), (10, -1)])]⟩), ⟨⟨4, [⟨0,
    4, false, false⟩, ⟨1, 4, false, false⟩, ⟨2, 4, false, false⟩, ⟨3, 4, false, false⟩, ⟨5, 8,
    true, false⟩, ⟨7, 4, true, false⟩, ⟨8, 4, true, false⟩, ⟨9, 4, true, false⟩, ⟨10, 4, true,
    false⟩], 1, [(2, 1), (2, 1536)]⟩, [(1, 4, 8), (2, 4, 8), (4, 4, 8), (8, 4, 8), (32, 8, 8),
    (128, 4, 4), (256, 4, 4), (512, 4, 4), (1024, 4, 4)], 1967, 0, 1952, 15, 8, 32⟩),
  ((2190535534597076838, ⟨4, 1, some 11, [(1, [(3, 2)]), (1, [(10, 2)])], [(2, [(5, 1)])]⟩), ⟨⟨4,
    [⟨2, 4, false, false⟩, ⟨3, 4, false, false⟩, ⟨4, 4, true, false⟩, ⟨5, 8, true, false⟩, ⟨6, 4,
    true, false⟩, ⟨7, 4, true, false⟩, ⟨9, 4, true, false⟩, ⟨10, 8, true, false⟩], 1, [(1, 8), (1,
    1024), (2, 32)]⟩, [(4, 4, 8), (8, 4, 8), (16, 4, 4), (32, 8, 8), (64, 4, 4), (128, 4, 4),
    (512, 4, 4), (1024, 8, 8)], 1788, 0, 1776, 12, 8, 32⟩),
  ((2262591002626193254, ⟨4, 1, some 11, [(2, [(3, -2), (6, -2), (8, 2)])], [(2, [(4, -1), (5, 1),
    (9, 1)])]⟩), ⟨⟨4, [⟨2, 4, false, false⟩, ⟨3, 4, false, false⟩, ⟨4, 4, true, false⟩, ⟨5, 8,
    true, false⟩, ⟨6, 4, true, false⟩, ⟨7, 4, true, false⟩, ⟨8, 4, true, false⟩, ⟨9, 8, true,
    false⟩], 1, [(2, 328), (2, 560)]⟩, [(4, 4, 8), (8, 4, 8), (16, 4, 4), (32, 8, 8), (64, 4, 4),
    (128, 4, 4), (256, 4, 4), (512, 8, 8)], 1020, 0, 1008, 12, 8, 32⟩),
  ((1902304131679745894, ⟨4, 1, some 11, [(2, [(5, 2), (8, -2), (9, 2)])], [(2, [(3, 1)])]⟩), ⟨⟨4,
    [⟨2, 4, false, false⟩, ⟨3, 4, false, false⟩, ⟨4, 4, true, false⟩, ⟨5, 8, true, false⟩, ⟨6, 4,
    true, false⟩, ⟨8, 4, true, false⟩, ⟨9, 8, true, false⟩, ⟨10, 4, true, false⟩], 1, [(2, 800),
    (2, 8)]⟩, [(4, 4, 8), (8, 4, 8), (16, 4, 4), (32, 8, 8), (64, 4, 4), (256, 4, 4), (512, 8, 8),
    (1024, 4, 4)], 1916, 0, 1904, 12, 8, 32⟩),
  ((2334649760850867815, ⟨4, 1, some 11, [(2, [(0, -2), (5, 2)])], [(2, [(9, 1)])]⟩), ⟨⟨4, [⟨0, 4,
    false, false⟩, ⟨3, 4, false, false⟩, ⟨4, 4, true, false⟩, ⟨5, 4, true, false⟩, ⟨7, 8, true,
    false⟩, ⟨9, 12, true, false⟩, ⟨10, 4, true, false⟩], 1, [(2, 33), (2, 512)]⟩, [(1, 4, 8), (8,
    4, 8), (16, 4, 4), (32, 4, 4), (128, 8, 8), (512, 12, 12), (1024, 4, 4)], 1721, 0, 1712, 9, 8,
    32⟩),
  ((2406708385680946791, ⟨4, 1, some 11, [(1, [(3, -2), (9, 2)]), (1, [(4, 2), (5, -2), (7, 2)])],
    [(1, [(3, 1)]), (1, [(10, 1)])]⟩), ⟨⟨4, [⟨0, 4, false, false⟩, ⟨3, 4, false, false⟩, ⟨4, 4,
    true, false⟩, ⟨5, 4, true, false⟩, ⟨7, 8, true, false⟩, ⟨9, 8, true, false⟩, ⟨10, 8, true,
    false⟩], 1, [(1, 520), (1, 176), (1, 8), (1, 1024)]⟩, [(1, 4, 8), (8, 4, 8), (16, 4, 4), (32,
    4, 4), (128, 8, 8), (512, 8, 8), (1024, 8, 8)], 1721, 0, 1712, 9, 8, 32⟩),
  ((2478765850350810982, ⟨4, 1, some 11, [(2, [(3, 2)])], [(2, [(2, 1), (4, -1), (5, 1)])]⟩), ⟨⟨4,
    [⟨2, 4, false, false⟩, ⟨3, 4, false, false⟩, ⟨4, 4, true, false⟩, ⟨5, 8, true, false⟩, ⟨6, 4,
    true, false⟩, ⟨8, 8, true, false⟩, ⟨10, 8, true, false⟩], 1, [(2, 8), (2, 52)]⟩, [(4, 4, 8),
    (8, 4, 8), (16, 4, 4), (32, 8, 8), (64, 4, 4), (256, 8, 8), (1024, 8, 8)], 1404, 0, 1392, 12,
    8, 32⟩),
  ((2550823440613795703, ⟨4, 1, some 11, [(2, [(1, -2), (7, 2)])], [(2, [(10, 1)])]⟩), ⟨⟨4, [⟨0,
    4, false, false⟩, ⟨1, 4, false, false⟩, ⟨2, 4, false, false⟩, ⟨5, 8, true, false⟩, ⟨7, 8,
    true, false⟩, ⟨8, 4, true, false⟩, ⟨10, 8, true, false⟩], 1, [(2, 130), (2, 1024)]⟩, [(1, 4,
    8), (2, 4, 8), (4, 4, 8), (32, 8, 8), (128, 8, 8), (256, 4, 4), (1024, 8, 8)], 1447, 0, 1440,
    7, 8, 32⟩),
  ((1614072652241467255, ⟨4, 1, some 11, [(2, [(0, 2)])], [(2, [(3, -1), (9, 1)])]⟩), ⟨⟨4, [⟨0, 4,
    false, false⟩, ⟨1, 4, false, false⟩, ⟨2, 4, false, false⟩, ⟨3, 4, false, false⟩, ⟨5, 8, true,
    false⟩, ⟨7, 8, true, false⟩, ⟨9, 8, true, false⟩], 1, [(2, 1), (2, 520)]⟩, [(1, 4, 8), (2, 4,
    8), (4, 4, 8), (8, 4, 8), (32, 8, 8), (128, 8, 8), (512, 8, 8)], 687, 0, 672, 15, 8, 32⟩),
  ((1686132449094362726, ⟨4, 1, some 11, [(2, [(4, 2)])], [(2, [(8, 1)])]⟩), ⟨⟨4, [⟨4, 4, true,
    false⟩, ⟨5, 8, true, false⟩, ⟨6, 8, true, false⟩, ⟨8, 4, true, false⟩, ⟨9, 8, true, false⟩,
    ⟨10, 8, true, false⟩], 1, [(2, 16), (2, 256)]⟩, [(16, 4, 4), (32, 8, 8), (64, 8, 8), (256, 4,
    4), (512, 8, 8), (1024, 8, 8)], 1904, 0, 1904, 0, 8, 32⟩),
  ((2622881168064210534, ⟨4, 1, some 11, [(2, [(9, 2), (10, -2)])], [(2, [(7, 1)])]⟩), ⟨⟨4, [⟨4,
    4, true, false⟩, ⟨5, 8, true, false⟩, ⟨7, 12, true, false⟩, ⟨9, 8, true, false⟩, ⟨10, 8, true,
    false⟩], 1, [(2, 1536), (2, 128)]⟩, [(16, 4, 4), (32, 8, 8), (128, 12, 12), (512, 8, 8),
    (1024, 8, 8)], 1712, 0, 1712, 0, 8, 32⟩)]

/-- The check of one label. -/
def labelOk (l : ℕ × Lab) : Bool :=
  Nat.blt (l.1 / 16 ^ 14) 37 &&
    labOk (probAll.sec (l.1 / 16 ^ 14)) 4 (rankTable (hostOf (l.1 / 16 ^ 14))) l.1 l.2

/-- The faster check of one label. -/
def fastOk (l : (ℕ × Lab) × Flat) : Bool :=
  Nat.blt (l.1.1 / 16 ^ 14) 37 && labFast (probAll.sec (l.1.1 / 16 ^ 14)) 4
    (rankTable (hostOf (l.1.1 / 16 ^ 14))) l.1.1 l.1.2 l.2

/-- The fast check of a label gives the check of the label. -/
theorem labelOk_of_fast {l : (ℕ × Lab) × Flat} (h : fastOk l = true) : labelOk l.1 = true := by
  rw [fastOk, Bool.and_eq_true] at h
  rw [labelOk, Bool.and_eq_true]
  exact ⟨h.1, labOk_of_fast h.2⟩

/-- The labels with a numerator pass the fast check. -/
theorem numLabels_ok : numLabels.all fastOk = true := by decide +kernel

/-- **The limit of a label that passes the check**, as an integral at `d = 4`. -/
theorem limit_of_labelOk {l : ℕ × Lab} (h : labelOk l = true) :
    ∃ (m : ℕ) (f : Fin m ↪ Fin (probAll.sec (l.1 / 16 ^ 14)).N) (p : Fin m → ℕ)
      (b : Option (Fin ((probAll.sec (l.1 / 16 ^ 14)).N + (probAll.sec (l.1 / 16 ^ 14)).M))),
      IsLab probAll (l.1 / 16 ^ 14) f p b (QED.Algebra.CompactCert.idx _ l.1) ∧
      (b.map fun i => (i : ℕ)) = l.2.b ∧
      ∀ z₀ ≤ (1 : ℝ), IntegrableOn (labDens probAll (l.1 / 16 ^ 14) f p b 4 z₀) (orth (Fin m)) ∧
        Tendsto (fun q : ℝ × ℝ => probAll.packVal 14 q.1 q.2 l.1) (toFour ×ˢ 𝓝[Set.Iic 1] z₀)
          (𝓝 ((∫ x in orth (Fin m), labDens probAll (l.1 / 16 ^ 14) f p b 4 z₀ x : ℝ) : ℂ)) := by
  obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).to_iff.1 h
  have hk : l.1 / 16 ^ 14 < 37 := by simpa only [Nat.blt_eq] using h1
  refine exists_limit 4 (hosts ++ endHosts) (l.1 / 16 ^ 14) 14 1 _ l.1 l.2 (shellAll ⟨_, hk⟩)
    (b_probAll ⟨_, hk⟩) (fun d z hd hz => ?_) ?_ rfl (rankTable_ok ⟨_, hk⟩) h2
  · rcases hz.lt_or_eq with hz | rfl
    · exact fineAll hd hz ⟨_, hk⟩
    · exact fineAll_one hd ⟨_, hk⟩
  · exact (by decide : ∀ k : Fin 37, (probAll.sec k).N + (probAll.sec k).M = 14) ⟨_, hk⟩

/-- A label that passes the check has a limit for `d → 4` and `z → z₀`, at each `z₀ ≤ 1`. -/
theorem tendsto_of_labelOk {l : ℕ × Lab} (h : labelOk l = true) {z₀ : ℝ} (hz : z₀ ≤ 1) :
    ∃ L : ℝ, Tendsto (fun q : ℝ × ℝ => probAll.packVal 14 q.1 q.2 l.1)
      (toFour ×ˢ 𝓝[Set.Iic 1] z₀) (𝓝 (L : ℂ)) := by
  obtain ⟨m, f, p, b, h1⟩ := limit_of_labelOk h
  exact ⟨_, (h1.2.2 z₀ hz).2⟩

/-- **The functions with a numerator have a limit** for `d → 4` and `z → z₀`, at each `z₀ ≤ 1`. -/
theorem tendsto_numLabel {l : (ℕ × Lab) × Flat} (hl : l ∈ numLabels) {z₀ : ℝ} (hz : z₀ ≤ 1) :
    ∃ L : ℝ, Tendsto (fun q : ℝ × ℝ => probAll.packVal 14 q.1 q.2 l.1.1)
      (toFour ×ˢ 𝓝[Set.Iic 1] z₀) (𝓝 (L : ℂ)) :=
  tendsto_of_labelOk (labelOk_of_fast (List.all_eq_true.1 numLabels_ok l hl)) hz

/-- The rows of the identities and the checked labels have the same labels. -/
theorem endRows_labels : (endRows.map fun r => r.2.1) = numLabels.map fun l => l.1.1 := by
  decide +kernel

/-- A joint limit in `d` and `z` gives the limit in `d` at a fixed `z`. -/
theorem tendsto_fst_of_joint {f : ℝ → ℝ → ℂ} {l : Filter ℝ} {z : ℝ} (hz : z ≤ 1) {L : ℂ}
    (h : Tendsto (fun q : ℝ × ℝ => f q.1 q.2) (l ×ˢ 𝓝[Set.Iic 1] z) (𝓝 L)) :
    Tendsto (fun d => f d z) l (𝓝 L) := by
  have h1 : Tendsto (fun d : ℝ => ((d, z) : ℝ × ℝ)) l (l ×ˢ 𝓝[Set.Iic 1] z) :=
    tendsto_id.prodMk (tendsto_const_nhdsWithin (Set.mem_Iic.2 hz))
  exact h.comp h1

/-- From the limit for `d → 4` and `z → z₀` to the limit at `z₀`. -/
theorem tendsto_at {κ : ℕ} {z : ℝ} (hz : z ≤ 1) (h : ∃ L : ℝ, Tendsto
    (fun q : ℝ × ℝ => probAll.packVal 14 q.1 q.2 κ) (toFour ×ˢ 𝓝[Set.Iic 1] z) (𝓝 (L : ℂ))) :
    ∃ L : ℝ, Tendsto (fun d => probAll.packVal 14 d z κ) toFour (𝓝 (L : ℂ)) :=
  h.imp fun _ hL => tendsto_fst_of_joint (f := fun d z => probAll.packVal 14 d z κ) hz hL

/-- The label of each row is one of the checked labels. -/
theorem exists_numLabel {r : ℕ × ℕ × List (ℕ × ℕ × ℤ)} (hr : r ∈ endRows) :
    ∃ l ∈ numLabels, l.1.1 = r.2.1 := by
  have h : ∀ (A : List (ℕ × ℕ × List (ℕ × ℕ × ℤ))) (B : List ((ℕ × Lab) × Flat)),
      (A.map fun r => r.2.1) = (B.map fun l => l.1.1) → ∀ r ∈ A, ∃ l ∈ B, l.1.1 = r.2.1 :=
    fun A B h r hr => List.mem_map.1 (h ▸ List.mem_map.2 ⟨r, hr, rfl⟩)
  exact h _ _ endRows_labels r hr

/-- **The complex values of the thirty-four functions with a numerator have a limit for `d → 4`**,
at each `z ≤ 1`, and the limit is real. -/
theorem tendsto_endRows {r : ℕ × ℕ × List (ℕ × ℕ × ℤ)} (hr : r ∈ endRows) {z : ℝ} (hz : z ≤ 1) :
    ∃ L : ℝ, Tendsto (fun d => probAll.packVal 14 d z r.2.1) toFour (𝓝 (L : ℂ)) :=
  Exists.elim (exists_numLabel hr) fun _ h => h.2 ▸ tendsto_at hz (tendsto_numLabel h.1 hz)

end QED.FourLoop.GroupV

end
