/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.OtherFive.EndLabelCheck

/-!
# The labels with a numerator of the other five sets, part 6

* `numLabels11`, `numLabels12`: the labels with the data of the check `fastOk`; each list has the
  theorem that its labels pass the check.
-/

@[expose] public section

open QED.DimReg.GaussCert QED.FourLoop.Ends

namespace QED.FourLoop.GroupV.OtherFive

/-- The labels, part 11. -/
def numLabels11 : List ((ℕ × Lab) × Flat) := [
  ((2766995191682791287, ⟨4, 1, some 11, [(1, [(0, 2)]), (1, [(3, -2), (5, 2), (7, -2), (9, 2)])],
    [(1, [(1, 1)]), (1, [(2, -1), (8, 1), (10, -1)])]⟩), ⟨⟨4, [⟨0, 4, false, false⟩, ⟨1, 4, false,
    false⟩, ⟨2, 4, false, false⟩, ⟨3, 4, false, false⟩, ⟨4, 4, true, false⟩, ⟨5, 4, true, false⟩,
    ⟨6, 4, true, false⟩, ⟨7, 4, true, false⟩, ⟨8, 4, true, false⟩, ⟨9, 4, true, false⟩, ⟨10, 4,
    true, false⟩], 1, [(1, 1), (1, 680), (1, 2), (1, 1284)]⟩, [(1, 4, 8), (2, 4, 8), (4, 4, 8),
    (8, 4, 8), (16, 4, 4), (32, 4, 4), (64, 4, 4), (128, 4, 4), (256, 4, 4), (512, 4, 4), (1024,
    4, 4)], 2047, 0, 2032, 15, 8, 32⟩),
  ((3631686320137926519, ⟨4, 1, some 11, [(1, [(0, 2)]), (1, [(4, 2)])], [(1, [(3, 1)]), (1, [(10,
    1)])]⟩), ⟨⟨4, [⟨0, 4, false, false⟩, ⟨1, 4, false, false⟩, ⟨2, 4, false, false⟩, ⟨3, 4, false,
    false⟩, ⟨4, 4, true, false⟩, ⟨5, 4, true, false⟩, ⟨6, 4, true, false⟩, ⟨7, 4, true, false⟩,
    ⟨8, 4, true, false⟩, ⟨9, 4, true, false⟩, ⟨10, 4, true, false⟩], 1, [(1, 1), (1, 16), (1, 8),
    (1, 1024)]⟩, [(1, 4, 8), (2, 4, 8), (4, 4, 8), (8, 4, 8), (16, 4, 4), (32, 4, 4), (64, 4, 4),
    (128, 4, 4), (256, 4, 4), (512, 4, 4), (1024, 4, 4)], 2047, 0, 2032, 15, 8, 32⟩),
  ((8675717902792882039, ⟨4, 1, some 11, [(1, [(4, 2)]), (1, [(1, -2), (5, 2)])], [(1, [(0, -1),
    (2, -1), (6, 1)]), (1, [(7, 1), (8, -1), (9, 1)])]⟩), ⟨⟨4, [⟨0, 4, false, false⟩, ⟨1, 4,
    false, false⟩, ⟨2, 4, false, false⟩, ⟨3, 4, false, false⟩, ⟨4, 4, true, false⟩, ⟨5, 4, true,
    false⟩, ⟨6, 4, true, false⟩, ⟨7, 4, true, false⟩, ⟨8, 4, true, false⟩, ⟨9, 4, true, false⟩,
    ⟨10, 4, true, false⟩], 1, [(1, 16), (1, 34), (1, 69), (1, 896)]⟩, [(1, 4, 8), (2, 4, 8), (4,
    4, 8), (8, 4, 8), (16, 4, 4), (32, 4, 4), (64, 4, 4), (128, 4, 4), (256, 4, 4), (512, 4, 4),
    (1024, 4, 4)], 2047, 0, 2032, 15, 8, 32⟩),
  ((7306623616072251255, ⟨4, 1, some 11, [(2, [(6, 2), (8, -2), (10, 2)])], [(2, [(0, -1), (2,
    -1), (3, -1), (7, 1)])]⟩), ⟨⟨4, [⟨0, 4, false, false⟩, ⟨1, 4, false, false⟩, ⟨2, 4, false,
    false⟩, ⟨3, 4, false, false⟩, ⟨4, 4, true, false⟩, ⟨5, 4, true, false⟩, ⟨6, 4, true, false⟩,
    ⟨7, 4, true, false⟩, ⟨8, 4, true, false⟩, ⟨9, 4, true, false⟩, ⟨10, 4, true, false⟩], 1, [(2,
    1344), (2, 141)]⟩, [(1, 4, 8), (2, 4, 8), (4, 4, 8), (8, 4, 8), (16, 4, 4), (32, 4, 4), (64,
    4, 4), (128, 4, 4), (256, 4, 4), (512, 4, 4), (1024, 4, 4)], 2047, 0, 2032, 15, 8, 32⟩),
  ((4568435042630989687, ⟨4, 1, some 11, [(2, [(0, 2)])], [(2, [(4, -1), (5, 1)])]⟩), ⟨⟨4, [⟨0, 4,
    false, false⟩, ⟨1, 4, false, false⟩, ⟨2, 4, false, false⟩, ⟨3, 4, false, false⟩, ⟨4, 4, true,
    false⟩, ⟨5, 4, true, false⟩, ⟨6, 4, true, false⟩, ⟨7, 4, true, false⟩, ⟨8, 4, true, false⟩,
    ⟨9, 4, true, false⟩, ⟨10, 4, true, false⟩], 1, [(2, 1), (2, 48)]⟩, [(1, 4, 8), (2, 4, 8), (4,
    4, 8), (8, 4, 8), (16, 4, 4), (32, 4, 4), (64, 4, 4), (128, 4, 4), (256, 4, 4), (512, 4, 4),
    (1024, 4, 4)], 2047, 0, 2032, 15, 8, 32⟩)]

/-- The labels of this list pass the fast check. -/
theorem numLabels11_ok : numLabels11.all fastOk = true := by decide +kernel

/-- The labels, part 12. -/
def numLabels12 : List ((ℕ × Lab) × Flat) := [
  ((7450738804148107127, ⟨4, 1, some 11, [(2, [(4, 2)])], [(2, [(0, -1), (2, -1), (3, -1), (7,
    1)])]⟩), ⟨⟨4, [⟨0, 4, false, false⟩, ⟨1, 4, false, false⟩, ⟨2, 4, false, false⟩, ⟨3, 4, false,
    false⟩, ⟨4, 4, true, false⟩, ⟨5, 4, true, false⟩, ⟨6, 4, true, false⟩, ⟨7, 4, true, false⟩,
    ⟨8, 4, true, false⟩, ⟨9, 4, true, false⟩, ⟨10, 4, true, false⟩], 1, [(2, 16), (2, 141)]⟩, [(1,
    4, 8), (2, 4, 8), (4, 4, 8), (8, 4, 8), (16, 4, 4), (32, 4, 4), (64, 4, 4), (128, 4, 4), (256,
    4, 4), (512, 4, 4), (1024, 4, 4)], 2047, 0, 2032, 15, 8, 32⟩),
  ((8747775496830875511, ⟨4, 1, some 11, [(2, [(4, 2), (5, -2), (8, 2), (10, -2)])], [(1, [(0,
    1)]), (1, [(4, 1)])]⟩), ⟨⟨4, [⟨0, 4, false, false⟩, ⟨1, 4, false, false⟩, ⟨2, 4, false,
    false⟩, ⟨3, 4, false, false⟩, ⟨4, 8, true, false⟩, ⟨5, 4, true, false⟩, ⟨6, 4, true, false⟩,
    ⟨7, 4, true, false⟩, ⟨8, 4, true, false⟩, ⟨9, 4, true, false⟩, ⟨10, 4, true, false⟩], 1, [(2,
    1328), (1, 1), (1, 16)]⟩, [(1, 4, 8), (2, 4, 8), (4, 4, 8), (8, 4, 8), (16, 8, 8), (32, 4, 4),
    (64, 4, 4), (128, 4, 4), (256, 4, 4), (512, 4, 4), (1024, 4, 4)], 2047, 0, 2032, 15, 8, 32⟩),
  ((8819833090868803447, ⟨4, 1, some 11, [(1, [(0, 2)]), (1, [(4, 2)])], [(2, [(8, 1)])]⟩), ⟨⟨4,
    [⟨0, 4, false, false⟩, ⟨1, 4, false, false⟩, ⟨2, 4, false, false⟩, ⟨3, 4, false, false⟩, ⟨4,
    8, true, false⟩, ⟨5, 4, true, false⟩, ⟨6, 4, true, false⟩, ⟨7, 4, true, false⟩, ⟨8, 4, true,
    false⟩, ⟨9, 4, true, false⟩, ⟨10, 4, true, false⟩], 1, [(1, 1), (1, 16), (2, 256)]⟩, [(1, 4,
    8), (2, 4, 8), (4, 4, 8), (8, 4, 8), (16, 8, 8), (32, 4, 4), (64, 4, 4), (128, 4, 4), (256, 4,
    4), (512, 4, 4), (1024, 4, 4)], 2047, 0, 2032, 15, 8, 32⟩),
  ((8891890684907714423, ⟨4, 1, some 11, [(2, [(10, 2)])], [(2, [(4, -1), (7, 1)])]⟩), ⟨⟨4, [⟨0,
    4, false, false⟩, ⟨1, 4, false, false⟩, ⟨2, 4, false, false⟩, ⟨3, 4, false, false⟩, ⟨4, 4,
    true, false⟩, ⟨5, 8, true, false⟩, ⟨6, 4, true, false⟩, ⟨7, 4, true, false⟩, ⟨8, 4, true,
    false⟩, ⟨9, 4, true, false⟩, ⟨10, 4, true, false⟩], 1, [(2, 1024), (2, 144)]⟩, [(1, 4, 8), (2,
    4, 8), (4, 4, 8), (8, 4, 8), (16, 4, 4), (32, 8, 8), (64, 4, 4), (128, 4, 4), (256, 4, 4),
    (512, 4, 4), (1024, 4, 4)], 2047, 0, 2032, 15, 8, 32⟩),
  ((3127283161873479543, ⟨4, 1, some 11, [(2, [(0, 2)])], [(2, [(2, 1)])]⟩), ⟨⟨4, [⟨0, 4, false,
    false⟩, ⟨1, 4, false, false⟩, ⟨2, 4, false, false⟩, ⟨3, 4, false, false⟩, ⟨4, 4, true, false⟩,
    ⟨5, 8, true, false⟩, ⟨6, 4, true, false⟩, ⟨7, 4, true, false⟩, ⟨8, 4, true, false⟩, ⟨9, 4,
    true, false⟩, ⟨10, 4, true, false⟩], 1, [(2, 1), (2, 4)]⟩, [(1, 4, 8), (2, 4, 8), (4, 4, 8),
    (8, 4, 8), (16, 4, 4), (32, 8, 8), (64, 4, 4), (128, 4, 4), (256, 4, 4), (512, 4, 4), (1024,
    4, 4)], 2047, 0, 2032, 15, 8, 32⟩)]

/-- The labels of this list pass the fast check. -/
theorem numLabels12_ok : numLabels12.all fastOk = true := by decide +kernel

end QED.FourLoop.GroupV.OtherFive
