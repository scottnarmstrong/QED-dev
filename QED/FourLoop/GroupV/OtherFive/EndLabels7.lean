/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.OtherFive.EndLabelCheck

/-!
# The labels with a numerator of the other five sets, part 7

* `numLabels13`: the labels with the data of the check `fastOk`; each list has the theorem that its
  labels pass the check.
-/

@[expose] public section

open QED.DimReg.GaussCert QED.FourLoop.Ends

namespace QED.FourLoop.GroupV.OtherFive

/-- The labels, part 13. -/
def numLabels13 : List ((ℕ × Lab) × Flat) := [
  ((8099257150757894007, ⟨4, 1, some 11, [(1, [(2, 2), (5, 2)]), (1, [(0, 2), (7, 2), (8, -2),
    (10, 2)])], [(2, [(1, -1), (7, 1)])]⟩), ⟨⟨4, [⟨0, 4, false, false⟩, ⟨1, 4, false, false⟩, ⟨2,
    4, false, false⟩, ⟨3, 4, false, false⟩, ⟨4, 4, true, false⟩, ⟨5, 4, true, false⟩, ⟨6, 4, true,
    false⟩, ⟨7, 8, true, false⟩, ⟨8, 4, true, false⟩, ⟨9, 4, true, false⟩, ⟨10, 4, true, false⟩],
    1, [(1, 36), (1, 1409), (2, 130)]⟩, [(1, 4, 8), (2, 4, 8), (4, 4, 8), (8, 4, 8), (16, 4, 4),
    (32, 4, 4), (64, 4, 4), (128, 8, 8), (256, 4, 4), (512, 4, 4), (1024, 4, 4)], 2047, 0, 2032,
    15, 8, 32⟩)]

/-- The labels of this list pass the fast check. -/
theorem numLabels13_ok : numLabels13.all fastOk = true := by decide +kernel

end QED.FourLoop.GroupV.OtherFive
