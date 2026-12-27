/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.LineSector

/-!
# The families of lines of the graphs with a closed electron loop

There are eight families of labels with four loop momenta `k₀, k₁, k₂, k₃` and the external
momentum. Each has eleven lines and three numerators. The photons have the constant `0`, the
electrons are on the mass shell and have the constant `1`, and the lines of the closed loop have
the constant `t`. The families 0, 1, 2 have a closed loop with four photons; the families 3 and 4
have a closed loop with a photon inside; the families 5, 6, 7 have one more photon on the open
line.

* `valued`: **every label of each family has a value**, for irrational `d` and each `t > 0`;
* `val_zero`: the labels with the value `0`, from the lists `zeros`. Each list contains the largest
  sectors with the value `0`, as bit masks, with the mask of a set of photons that splits off.
-/

@[expose] public section

open QED.DimReg.GaussCert QED.DimReg.GaussForm
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.LoopB.Families

/-- The family 0. -/
def sec0 : Sec := ⟨11, 3, [
  ⟨0, 0, [1, 0, 0, 0, 0], [1, 0, 0, 0, 0]⟩, ⟨0, 0, [-1, 1, 0, 0, 0], [-1, 1, 0, 0, 0]⟩,
  ⟨0, 0, [0, -1, 1, 0, 0], [0, -1, 1, 0, 0]⟩, ⟨0, 0, [0, 0, -1, 0, 0], [0, 0, -1, 0, 0]⟩,
  ⟨1, 0, [1, 0, 0, 0, 1], [1, 0, 0, 0, 1]⟩, ⟨1, 0, [0, 1, 0, 0, 1], [0, 1, 0, 0, 1]⟩,
  ⟨1, 0, [0, 0, 1, 0, 1], [0, 0, 1, 0, 1]⟩, ⟨0, 1, [0, 0, 0, 1, 0], [0, 0, 0, 1, 0]⟩,
  ⟨0, 1, [-1, 0, 0, 1, 0], [-1, 0, 0, 1, 0]⟩, ⟨0, 1, [0, -1, 0, 1, 0], [0, -1, 0, 1, 0]⟩,
  ⟨0, 1, [0, 0, -1, 1, 0], [0, 0, -1, 1, 0]⟩, ⟨0, 0, [0, 1, 0, 0, 0], [0, 0, 0, 0, 1]⟩,
  ⟨0, 0, [0, 0, 0, 1, 0], [0, 0, 0, 0, 1]⟩, ⟨0, 0, [1, 0, 0, 0, 0], [0, 0, 1, 0, 0]⟩]⟩

/-- The family 1. -/
def sec1 : Sec := ⟨11, 3, [
  ⟨0, 0, [1, 0, 0, 0, 0], [1, 0, 0, 0, 0]⟩, ⟨0, 0, [-1, 1, 0, 0, 0], [-1, 1, 0, 0, 0]⟩,
  ⟨0, 0, [0, -1, 1, 0, 0], [0, -1, 1, 0, 0]⟩, ⟨0, 0, [0, 0, -1, 0, 0], [0, 0, -1, 0, 0]⟩,
  ⟨1, 0, [1, 0, 0, 0, 1], [1, 0, 0, 0, 1]⟩, ⟨1, 0, [0, 1, 0, 0, 1], [0, 1, 0, 0, 1]⟩,
  ⟨1, 0, [0, 0, 1, 0, 1], [0, 0, 1, 0, 1]⟩, ⟨0, 1, [0, 0, 0, 1, 0], [0, 0, 0, 1, 0]⟩,
  ⟨0, 1, [-1, 0, 0, 1, 0], [-1, 0, 0, 1, 0]⟩, ⟨0, 1, [0, -1, 0, 1, 0], [0, -1, 0, 1, 0]⟩,
  ⟨0, 1, [0, -1, 1, 1, 0], [0, -1, 1, 1, 0]⟩, ⟨0, 0, [0, 1, 0, 0, 0], [0, 0, 0, 0, 1]⟩,
  ⟨0, 0, [0, 0, 0, 1, 0], [0, 0, 0, 0, 1]⟩, ⟨0, 0, [1, 0, 0, 0, 0], [0, 0, 1, 0, 0]⟩]⟩

/-- The family 2. -/
def sec2 : Sec := ⟨11, 3, [
  ⟨0, 0, [1, 0, 0, 0, 0], [1, 0, 0, 0, 0]⟩, ⟨0, 0, [-1, 1, 0, 0, 0], [-1, 1, 0, 0, 0]⟩,
  ⟨0, 0, [0, -1, 1, 0, 0], [0, -1, 1, 0, 0]⟩, ⟨0, 0, [0, 0, -1, 0, 0], [0, 0, -1, 0, 0]⟩,
  ⟨1, 0, [1, 0, 0, 0, 1], [1, 0, 0, 0, 1]⟩, ⟨1, 0, [0, 1, 0, 0, 1], [0, 1, 0, 0, 1]⟩,
  ⟨1, 0, [0, 0, 1, 0, 1], [0, 0, 1, 0, 1]⟩, ⟨0, 1, [0, 0, 0, 1, 0], [0, 0, 0, 1, 0]⟩,
  ⟨0, 1, [-1, 0, 0, 1, 0], [-1, 0, 0, 1, 0]⟩, ⟨0, 1, [-1, 1, -1, 1, 0], [-1, 1, -1, 1, 0]⟩,
  ⟨0, 1, [0, 0, -1, 1, 0], [0, 0, -1, 1, 0]⟩, ⟨0, 0, [0, 1, 0, 0, 0], [0, 0, 0, 0, 1]⟩,
  ⟨0, 0, [0, 0, 0, 1, 0], [0, 0, 0, 0, 1]⟩, ⟨0, 0, [1, 0, 0, 0, 0], [0, 0, 1, 0, 0]⟩]⟩

/-- The family 3. -/
def sec3 : Sec := ⟨11, 3, [
  ⟨0, 0, [1, 0, 0, 0, 0], [1, 0, 0, 0, 0]⟩, ⟨0, 0, [1, -1, 0, 0, 0], [1, -1, 0, 0, 0]⟩,
  ⟨0, 0, [0, 1, 0, 0, 0], [0, 1, 0, 0, 0]⟩, ⟨0, 0, [0, 0, 1, 0, 0], [0, 0, 1, 0, 0]⟩,
  ⟨1, 0, [1, 0, 0, 0, 1], [1, 0, 0, 0, 1]⟩, ⟨1, 0, [0, 1, 0, 0, 1], [0, 1, 0, 0, 1]⟩,
  ⟨0, 1, [0, 0, 0, 1, 0], [0, 0, 0, 1, 0]⟩, ⟨0, 1, [1, 0, 0, -1, 0], [1, 0, 0, -1, 0]⟩,
  ⟨0, 1, [1, 0, 1, -1, 0], [1, 0, 1, -1, 0]⟩, ⟨0, 1, [0, 1, 1, -1, 0], [0, 1, 1, -1, 0]⟩,
  ⟨0, 1, [0, 1, 0, -1, 0], [0, 1, 0, -1, 0]⟩, ⟨0, 0, [0, 0, 1, 0, 0], [0, 0, 0, 0, 1]⟩,
  ⟨0, 0, [0, 0, 0, 1, 0], [0, 0, 0, 0, 1]⟩, ⟨0, 0, [1, 0, 0, 0, 0], [0, 0, 1, 0, 0]⟩]⟩

/-- The family 4. -/
def sec4 : Sec := ⟨11, 3, [
  ⟨0, 0, [1, 0, 0, 0, 0], [1, 0, 0, 0, 0]⟩, ⟨0, 0, [1, -1, 0, 0, 0], [1, -1, 0, 0, 0]⟩,
  ⟨0, 0, [0, 1, 0, 0, 0], [0, 1, 0, 0, 0]⟩, ⟨0, 0, [0, 0, 1, 0, 0], [0, 0, 1, 0, 0]⟩,
  ⟨1, 0, [1, 0, 0, 0, 1], [1, 0, 0, 0, 1]⟩, ⟨1, 0, [0, 1, 0, 0, 1], [0, 1, 0, 0, 1]⟩,
  ⟨0, 1, [0, 0, 0, 1, 0], [0, 0, 0, 1, 0]⟩, ⟨0, 1, [0, 0, 1, -1, 0], [0, 0, 1, -1, 0]⟩,
  ⟨0, 1, [1, 0, 1, -1, 0], [1, 0, 1, -1, 0]⟩, ⟨0, 1, [1, 0, 0, -1, 0], [1, 0, 0, -1, 0]⟩,
  ⟨0, 1, [0, 1, 0, -1, 0], [0, 1, 0, -1, 0]⟩, ⟨0, 0, [0, 0, 1, 0, 0], [0, 0, 0, 0, 1]⟩,
  ⟨0, 0, [0, 0, 0, 1, 0], [0, 0, 0, 0, 1]⟩, ⟨0, 0, [0, 1, 0, 0, 0], [0, 0, 1, 0, 0]⟩]⟩

/-- The family 5. -/
def sec5 : Sec := ⟨11, 3, [
  ⟨0, 0, [1, 0, 0, 0, 0], [1, 0, 0, 0, 0]⟩, ⟨0, 0, [1, -1, 0, 0, 0], [1, -1, 0, 0, 0]⟩,
  ⟨0, 0, [0, 1, 0, 0, 0], [0, 1, 0, 0, 0]⟩, ⟨0, 0, [0, 0, 1, 0, 0], [0, 0, 1, 0, 0]⟩,
  ⟨1, 0, [0, 0, 1, 0, 1], [0, 0, 1, 0, 1]⟩, ⟨1, 0, [1, 0, 1, 0, 1], [1, 0, 1, 0, 1]⟩,
  ⟨1, 0, [0, 1, 1, 0, 1], [0, 1, 1, 0, 1]⟩, ⟨1, 0, [0, 1, 0, 0, 1], [0, 1, 0, 0, 1]⟩,
  ⟨0, 1, [0, 0, 0, 1, 0], [0, 0, 0, 1, 0]⟩, ⟨0, 1, [1, 0, 0, 1, 0], [1, 0, 0, 1, 0]⟩,
  ⟨0, 1, [0, 1, 0, 1, 0], [0, 1, 0, 1, 0]⟩, ⟨0, 0, [1, 0, 0, 0, 0], [0, 0, 0, 0, 1]⟩,
  ⟨0, 0, [0, 0, 0, 1, 0], [0, 0, 0, 0, 1]⟩, ⟨0, 0, [0, 0, 1, 0, 0], [0, 0, 0, 1, 0]⟩]⟩

/-- The family 6. -/
def sec6 : Sec := ⟨11, 3, [
  ⟨0, 0, [1, 0, 0, 0, 0], [1, 0, 0, 0, 0]⟩, ⟨0, 0, [1, -1, 0, 0, 0], [1, -1, 0, 0, 0]⟩,
  ⟨0, 0, [0, 1, 0, 0, 0], [0, 1, 0, 0, 0]⟩, ⟨0, 0, [0, 0, 1, 0, 0], [0, 0, 1, 0, 0]⟩,
  ⟨1, 0, [0, 0, 1, 0, 1], [0, 0, 1, 0, 1]⟩, ⟨1, 0, [1, 0, 1, 0, 1], [1, 0, 1, 0, 1]⟩,
  ⟨1, 0, [1, 0, 0, 0, 1], [1, 0, 0, 0, 1]⟩, ⟨1, 0, [0, 1, 0, 0, 1], [0, 1, 0, 0, 1]⟩,
  ⟨0, 1, [0, 0, 0, 1, 0], [0, 0, 0, 1, 0]⟩, ⟨0, 1, [1, 0, 0, 1, 0], [1, 0, 0, 1, 0]⟩,
  ⟨0, 1, [0, 1, 0, 1, 0], [0, 1, 0, 1, 0]⟩, ⟨0, 0, [0, 0, 0, 1, 0], [0, 0, 0, 0, 1]⟩,
  ⟨0, 0, [0, 1, 0, 0, 0], [0, 0, 1, 0, 0]⟩, ⟨0, 0, [0, 0, 1, 0, 0], [0, 0, 0, 1, 0]⟩]⟩

/-- The family 7. -/
def sec7 : Sec := ⟨11, 3, [
  ⟨0, 0, [1, 0, 0, 0, 0], [1, 0, 0, 0, 0]⟩, ⟨0, 0, [1, -1, 0, 0, 0], [1, -1, 0, 0, 0]⟩,
  ⟨0, 0, [0, 1, 0, 0, 0], [0, 1, 0, 0, 0]⟩, ⟨0, 0, [0, 0, 1, 0, 0], [0, 0, 1, 0, 0]⟩,
  ⟨1, 0, [1, 0, 0, 0, 1], [1, 0, 0, 0, 1]⟩, ⟨1, 0, [1, 0, 1, 0, 1], [1, 0, 1, 0, 1]⟩,
  ⟨1, 0, [0, 1, 1, 0, 1], [0, 1, 1, 0, 1]⟩, ⟨1, 0, [0, 1, 0, 0, 1], [0, 1, 0, 0, 1]⟩,
  ⟨0, 1, [0, 0, 0, 1, 0], [0, 0, 0, 1, 0]⟩, ⟨0, 1, [1, 0, 0, 1, 0], [1, 0, 0, 1, 0]⟩,
  ⟨0, 1, [0, 1, 0, 1, 0], [0, 1, 0, 1, 0]⟩, ⟨0, 0, [0, 0, 1, 0, 0], [0, 0, 0, 0, 1]⟩,
  ⟨0, 0, [0, 0, 0, 1, 0], [0, 0, 0, 0, 1]⟩, ⟨0, 0, [0, 0, 1, 0, 0], [0, 0, 0, 1, 0]⟩]⟩

/-- The problem: four loop momenta, the external square `-1`, and the eight families. -/
def prob : Prob := ⟨4, -1, 0, [sec0, sec1, sec2, sec3, sec4, sec5, sec6, sec7]⟩

/-- The largest zero sectors of the family 0. -/
def zeros0 : List (ℕ × ℕ) := [
  (127, 0), (143, 15), (271, 15), (365, 1), (366, 2), (527, 15), (603, 2), (605, 4), (843, 1),
  (846, 4), (951, 4), (955, 8), (1039, 15), (1079, 4), (1083, 8), (1313, 1), (1314, 2),
  (1316, 4), (1320, 8), (1499, 2), (1501, 4), (1559, 2), (1565, 8), (1773, 1), (1774, 2),
  (1799, 1), (1806, 8)]

/-- The largest zero sectors of the family 1. -/
def zeros1 : List (ℕ × ℕ) := [
  (127, 0), (143, 15), (271, 15), (365, 1), (366, 2), (475, 2), (477, 4), (527, 15), (951, 4),
  (955, 8), (1039, 15), (1079, 4), (1083, 8), (1313, 1), (1314, 2), (1316, 4), (1320, 8),
  (1431, 2), (1437, 8), (1627, 2), (1629, 4), (1773, 1), (1774, 2), (1867, 1), (1870, 4)]

/-- The largest zero sectors of the family 2. -/
def zeros2 : List (ℕ × ℕ) := [
  (127, 0), (143, 15), (271, 15), (439, 4), (443, 8), (527, 15), (603, 2), (605, 4), (673, 1),
  (674, 2), (676, 4), (680, 8), (877, 1), (878, 2), (919, 2), (925, 8), (1039, 15), (1261, 1),
  (1262, 2), (1313, 1), (1314, 2), (1316, 4), (1320, 8), (1499, 2), (1501, 4), (1591, 4),
  (1595, 8), (1739, 1), (1742, 4), (1799, 1), (1806, 8)]

/-- The largest zero sectors of the family 3. -/
def zeros3 : List (ℕ × ℕ) := [
  (327, 7), (399, 7), (429, 1), (430, 2), (475, 2), (477, 4), (583, 7), (647, 7), (677, 1),
  (678, 2), (684, 8), (723, 2), (725, 4), (729, 8), (831, 8), (835, 1), (838, 4), (842, 8),
  (1279, 8), (1287, 7), (1299, 2), (1301, 4), (1305, 8), (1381, 1), (1382, 2), (1388, 8),
  (1551, 7), (1563, 2), (1565, 4), (1645, 1), (1646, 2), (1931, 1), (1934, 4)]

/-- The largest zero sectors of the family 4. -/
def zeros4 : List (ℕ × ℕ) := [
  (207, 7), (327, 7), (447, 8), (647, 7), (677, 1), (678, 2), (684, 8), (783, 7), (813, 1),
  (814, 2), (987, 2), (989, 4), (1159, 7), (1261, 1), (1262, 2), (1287, 7), (1381, 1),
  (1382, 2), (1388, 8), (1427, 2), (1429, 4), (1433, 8), (1663, 8), (1667, 1), (1670, 4),
  (1674, 8), (1803, 1), (1806, 4)]

/-- The largest zero sectors of the family 5. -/
def zeros5 : List (ℕ × ℕ) := [
  (255, 0), (287, 7), (295, 7), (327, 7), (355, 1), (358, 4), (362, 8), (543, 7), (551, 7),
  (583, 7), (677, 1), (678, 2), (684, 8), (733, 1), (734, 2), (827, 2), (829, 4), (835, 2),
  (837, 4), (841, 8), (1055, 7), (1063, 7), (1083, 2), (1085, 4), (1095, 7), (1445, 1),
  (1446, 2), (1452, 8), (1501, 1), (1502, 2), (1563, 1), (1566, 4), (1635, 1), (1638, 4),
  (1642, 8), (1935, 8)]

/-- The largest zero sectors of the family 6. -/
def zeros6 : List (ℕ × ℕ) := [
  (255, 0), (287, 7), (295, 7), (543, 7), (551, 7), (669, 1), (670, 2), (677, 1), (678, 2),
  (684, 8), (891, 2), (893, 4), (1055, 7), (1063, 7), (1147, 2), (1149, 4), (1437, 1),
  (1438, 2), (1445, 1), (1446, 2), (1452, 8), (1563, 1), (1566, 4), (1571, 1), (1574, 4),
  (1578, 8), (1999, 8)]

/-- The largest zero sectors of the family 7. -/
def zeros7 : List (ℕ × ℕ) := [
  (255, 0), (295, 7), (327, 7), (355, 1), (358, 4), (362, 8), (551, 7), (583, 7), (677, 1),
  (678, 2), (684, 8), (717, 1), (718, 2), (827, 2), (829, 4), (851, 2), (853, 4), (857, 8),
  (1063, 7), (1083, 2), (1085, 4), (1095, 7), (1107, 2), (1109, 4), (1113, 8), (1445, 1),
  (1446, 2), (1452, 8), (1485, 1), (1486, 2), (1635, 1), (1638, 4), (1642, 8), (1951, 8)]

/-! ### The checks -/

theorem shell0 : prob.Shell 0 0 1 :=
  Prob.shell_of_check (b := [0, 1, 2, 7]) (by decide +kernel)

theorem shell1 : prob.Shell 1 0 1 :=
  Prob.shell_of_check (b := [0, 1, 2, 7]) (by decide +kernel)

theorem shell2 : prob.Shell 2 0 1 :=
  Prob.shell_of_check (b := [0, 1, 2, 7]) (by decide +kernel)

theorem shell3 : prob.Shell 3 0 1 :=
  Prob.shell_of_check (b := [0, 1, 3, 6]) (by decide +kernel)

theorem shell4 : prob.Shell 4 0 1 :=
  Prob.shell_of_check (b := [0, 1, 3, 6]) (by decide +kernel)

theorem shell5 : prob.Shell 5 0 1 :=
  Prob.shell_of_check (b := [0, 1, 3, 8]) (by decide +kernel)

theorem shell6 : prob.Shell 6 0 1 :=
  Prob.shell_of_check (b := [0, 1, 3, 8]) (by decide +kernel)

theorem shell7 : prob.Shell 7 0 1 :=
  Prob.shell_of_check (b := [0, 1, 3, 8]) (by decide +kernel)

theorem zerosOk0 : prob.zerosOk 0 zeros0 = true := by decide +kernel

theorem zerosOk1 : prob.zerosOk 1 zeros1 = true := by decide +kernel

theorem zerosOk2 : prob.zerosOk 2 zeros2 = true := by decide +kernel

theorem zerosOk3 : prob.zerosOk 3 zeros3 = true := by decide +kernel

theorem zerosOk4 : prob.zerosOk 4 zeros4 = true := by decide +kernel

theorem zerosOk5 : prob.zerosOk 5 zeros5 = true := by decide +kernel

theorem zerosOk6 : prob.zerosOk 6 zeros6 = true := by decide +kernel

theorem zerosOk7 : prob.zerosOk 7 zeros7 = true := by decide +kernel

/-! ### Values -/

/-- The largest zero sectors of the family `k`. -/
def zeros (k : Fin 8) : List (ℕ × ℕ) :=
  match k with
  | 0 => zeros0
  | 1 => zeros1
  | 2 => zeros2
  | 3 => zeros3
  | 4 => zeros4
  | 5 => zeros5
  | 6 => zeros6
  | 7 => zeros7

theorem shell : ∀ k : Fin 8, prob.Shell k 0 1
  | 0 => shell0
  | 1 => shell1
  | 2 => shell2
  | 3 => shell3
  | 4 => shell4
  | 5 => shell5
  | 6 => shell6
  | 7 => shell7

theorem zerosOk : ∀ k : Fin 8, prob.zerosOk k (zeros k) = true
  | 0 => zerosOk0
  | 1 => zerosOk1
  | 2 => zerosOk2
  | 3 => zerosOk3
  | 4 => zerosOk4
  | 5 => zerosOk5
  | 6 => zerosOk6
  | 7 => zerosOk7

variable {d t : ℝ}

/-- **Every label of the families has a value**: for irrational `d` and each constant `t > 0` of
the closed loop. -/
theorem valued (hd : Irr d) (ht : 0 < t) (k : Fin 8) : prob.Fine d t k :=
  (shell k).fine hd (by simpa using ht)

/-- **The labels with the value `0`**: the powers of all lines outside the mask `z.1` are at most
`0`. -/
theorem val_zero (hd : Irr d) (hd0 : 0 < d) (ht : 0 < t) (k : Fin 8) {z : ℕ × ℕ} (hz : z ∈ zeros k)
    {n : Fin ((prob.sec k).N + (prob.sec k).M) → ℤ} (hn : Off (prob.sec k).lines n)
    (hp : ∀ i : Fin (prob.sec k).N, z.1.testBit i = false → n ((prob.sec k).lines i) ≤ 0) :
    prob.val d t k n = 0 :=
  Prob.val_zero (shell k).shell (shell k).base (zerosOk k) hd hd0 ht.le hz hn hp

end QED.FourLoop.LoopB.Families

end
