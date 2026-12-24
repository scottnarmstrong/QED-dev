/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1Pair4
public import QED.ThreeLoopE.SetEI1Pair1
public import QED.ThreeLoopE.SetEI1Pair3
public import QED.ThreeLoopE.SetEI1Pair7
public import QED.ThreeLoopE.SetEI1R8122
public import QED.ThreeLoopE.SetEI1R8114
public import QED.ThreeLoopE.SetEI1R1191
public import QED.ThreeLoopE.SetEI1R1293
public import QED.ThreeLoopE.SetEI1R1195
public import QED.ThreeLoopE.SetEI1R1297
public import QED.ThreeLoopE.SetEI1R8126
public import QED.ThreeLoopE.SetEI1N82
public import QED.ThreeLoopE.SetEI1N84
public import QED.ThreeLoopE.SetEI1N86
public import QED.ThreeLoopE.SetEI1N95
public import QED.ThreeLoopE.SetEI1N122
public import QED.ThreeLoopE.SetEI1N126
public import QED.ThreeLoopE.SetEI1N127
public import QED.ThreeLoopE.SetEI1N123
public import QED.ThreeLoopE.SetEI1N134
public import QED.ThreeLoopE.SetEI1N137
public import QED.ThreeLoopE.SetEI1N135
public import QED.ThreeLoopE.SetEI1N136
public import QED.ThreeLoopE.SetEI1Row1

/-!
# The values of the terms of the `t` step as functions

`i1BVal<name> h D k u` is the value in the theorem `<name>_value`: words in `u` glued at the roots,
with logarithms, dilogarithms and rational functions of `u` as coefficients. The sign of the term
in `i1J3_terms` is included. This file is generated from the text of these theorems.
-/

@[expose] public section

open Real QED.Polylog QED.Polylog.MwordTable
open QED.TwoLoop.UnitXClose (dilogI)

namespace QED.ThreeLoopE

/-- The value of the term `T(11,13;4)/δ`. -/
noncomputable def i1BValG4 (h D k u : ℝ) : ℝ :=
  (g4Words.map fun w => -g4Coef h D k w * (lkPf u h D k 0 * g4V h D k u (1 :: w) + lkPf u h D k 1 *
    g4V h D k u (4 :: w) - (lkPf u h D k 0 + lkPf u h D k 1) * g4V h D k u (3 :: w) + lkPf u h D k
    2 * if w = [] then (lkTb h D)⁻¹ else (g4V h D k u w - g4V h D k u (3 :: w.tail)) / (lkTb h D -
    (g4Rat h D k (w.headD 0)).val u))).sum

/-- The value of the term `T(11,10;1)/δ`. -/
noncomputable def i1BValP1 (h D k u : ℝ) : ℝ :=
  (p1Words.map fun w => -p1Coef h D k w * (lkPf u h D k 0 * p1V h D k u (1 :: w) + lkPf u h D k 1 *
    p1V h D k u (5 :: w) - (lkPf u h D k 0 + lkPf u h D k 1) * p1V h D k u (4 :: w) + lkPf u h D k
    2 * if w = [] then (lkTb h D)⁻¹ else (p1V h D k u w - p1V h D k u (4 :: w.tail)) / (lkTb h D -
    (p1Rat h D k (w.headD 0)).val u))).sum

/-- The value of the term `T(12,10;3)/δ`. -/
noncomputable def i1BValP3 (h D k u : ℝ) : ℝ :=
  (p3Words.map fun w => p3Coef h D k u w * (lkPf u h D k 0 * p3V h D k u (1 :: w) + lkPf u h D k 1
    * p3V h D k u (5 :: w) - (lkPf u h D k 0 + lkPf u h D k 1) * p3V h D k u (4 :: w) + lkPf u h D
    k 2 * if w = [] then (lkTb h D)⁻¹ else (p3V h D k u w - p3V h D k u (4 :: w.tail)) / (lkTb h D
    - (p3Rat h D k (w.headD 0)).val u))).sum

/-- The value of the term `T(12,13;7)/δ`. -/
noncomputable def i1BValG7 (h D k u : ℝ) : ℝ :=
  (g7Words.map fun w => -g7Coef h D k u w * (lkPf u h D k 0 * g7V h D k u (1 :: w) + lkPf u h D k 1
    * g7V h D k u (3 :: w) - (lkPf u h D k 0 + lkPf u h D k 1) * g7V h D k u (2 :: w) + lkPf u h D
    k 2 * if w = [] then (lkTb h D)⁻¹ else (g7V h D k u w - g7V h D k u (2 :: w.tail)) / (lkTb h D
    - (g7Rat h D k (w.headD 0)).val u))).sum

/-- The value of the term `T(8,12;2)`. -/
noncomputable def i1BValR8122 (h D k u : ℝ) : ℝ :=
  ((r8122Words.map fun w => r8122K u h D k w * (rPf u h D k 0 * r8122V h D k u (0 :: w) + rPf u h D
    k 1 * r8122V h D k u (1 :: w) + rPf u h D k 2 * r8122V h D k u (2 :: w) + rPf u h D k 3 * if w
    = [] then (lkTb h D)⁻¹ else (r8122V h D k u w - r8122V h D k u (2 :: w.tail)) / (lkTb h D -
    (r8122Rat h D k (w.headD 0)).val u))).sum)

/-- The value of the term `T(8,11;4)`. -/
noncomputable def i1BValR8114 (h D k u : ℝ) : ℝ :=
  ((r8114Words.map fun w => r8114K u h D k w * (rPf u h D k 0 * r8114V h D k u (0 :: w) + rPf u h D
    k 1 * r8114V h D k u (1 :: w) + rPf u h D k 2 * r8114V h D k u (3 :: w) + rPf u h D k 3 * if w
    = [] then (lkTb h D)⁻¹ else (r8114V h D k u w - r8114V h D k u (3 :: w.tail)) / (lkTb h D -
    (r8114Rat h D k (w.headD 0)).val u))).sum)

/-- The value of the term `T(11,9;1)`. -/
noncomputable def i1BValR1191 (h D k u : ℝ) : ℝ :=
  (-(r1191Words.map fun w => r1191K h D k w * (rPf u h D k 0 * r1191V h D k u (0 :: w) + rPf u h D
    k 1 * r1191V h D k u (1 :: w) + rPf u h D k 2 * r1191V h D k u (2 :: w) + rPf u h D k 3 * if w
    = [] then (lkTb h D)⁻¹ else (r1191V h D k u w - r1191V h D k u (2 :: w.tail)) / (lkTb h D -
    (r1191Rat h D k (w.headD 0)).val u))).sum)

/-- The value of the term `T(12,9;3)`. -/
noncomputable def i1BValR1293 (h D k u : ℝ) : ℝ :=
  ((r1293Words.map fun w => r1293K u h D k w * (rPf u h D k 0 * r1293V h D k u (0 :: w) + rPf u h D
    k 1 * r1293V h D k u (1 :: w) + rPf u h D k 2 * r1293V h D k u (2 :: w) + rPf u h D k 3 * if w
    = [] then (lkTb h D)⁻¹ else (r1293V h D k u w - r1293V h D k u (2 :: w.tail)) / (lkTb h D -
    (r1293Rat h D k (w.headD 0)).val u))).sum)

/-- The value of the term `T(11,9;5)`. -/
noncomputable def i1BValR1195 (h D k u : ℝ) : ℝ :=
  ((r1195Words.map fun w => r1195K h D k w * (rPf u h D k 0 * r1195V h D k u (0 :: w) + rPf u h D k
    1 * r1195V h D k u (1 :: w) + rPf u h D k 2 * r1195V h D k u (2 :: w) + rPf u h D k 3 * if w =
    [] then (lkTb h D)⁻¹ else (r1195V h D k u w - r1195V h D k u (2 :: w.tail)) / (lkTb h D -
    (r1195Rat h D k (w.headD 0)).val u))).sum)

/-- The value of the term `T(12,9;7)`. -/
noncomputable def i1BValR1297 (h D k u : ℝ) : ℝ :=
  (-(r1297Words.map fun w => r1297K u h D k w * (rPf u h D k 0 * r1297V h D k u (0 :: w) + rPf u h
    D k 1 * r1297V h D k u (1 :: w) + rPf u h D k 2 * r1297V h D k u (2 :: w) + rPf u h D k 3 * if
    w = [] then (lkTb h D)⁻¹ else (r1297V h D k u w - r1297V h D k u (2 :: w.tail)) / (lkTb h D -
    (r1297Rat h D k (w.headD 0)).val u))).sum)

/-- The value of the term `N(8;2)`. -/
noncomputable def i1BValN82 (h D k u : ℝ) : ℝ :=
  (-(([[], [0], [1], [7]].map fun w => n82Log1 u h D k w * ((n82Pole1 u h D k).map fun p => p.1 *
    n82V h D k u (p.2 :: w)).sum).sum + ([[], [4], [5], [7]].map fun w => n82Log2 u h D k w *
    ((n82Pole2 u h D k).map fun p => p.1 * n82V h D k u (p.2 :: w)).sum).sum))

/-- The value of the term `N(8;4)`. -/
noncomputable def i1BValN84 (h D k u : ℝ) : ℝ :=
  (-(([[], [1], [4], [5]].map fun w => n84Log1 h D k w * ((n84Pole1 u h D k).map fun p => p.1 *
    n84V h D k u (p.2 :: w)).sum).sum + ([[], [5]].map fun w => n84Log2 u h D k w * ((n84Pole2 u h
    D k).map fun p => p.1 * n84V h D k u (p.2 :: w)).sum).sum))

/-- The value of the term `N(9;5)`. -/
noncomputable def i1BValN95 (h D k u : ℝ) : ℝ :=
  (-(([[], [1]].map fun w => n95Log1 h D k w * ((n95Pole1 u h D k).map fun p => p.1 * n95V h D k u
    (p.2 :: w)).sum).sum))

/-- The value of the term `N(12;2)`. -/
noncomputable def i1BValN122 (h D k u : ℝ) : ℝ :=
  (([[], [0], [1], [6]].map fun w => n122Log1 u h D k w * ((n122Pole1 u h D k).map fun p => p.1 *
    n122V h D k u (p.2 :: w)).sum).sum + ([[], [4], [6]].map fun w => n122Log2 u h D k w *
    ((n122Pole2 u h D k).map fun p => p.1 * n122V h D k u (p.2 :: w)).sum).sum)

/-- The value of the term `N(12;6)`, with the sign of `i1J3_terms`. The parameter `m` is the root of
`k (D + k)`. -/
noncomputable def i1BValN126 (h D k m u : ℝ) : ℝ :=
  -(([[], [0], [1], [6]].map fun w => n126Log1 u h D k w * ((n126Pole1 u h D k).map fun p => p.1 *
    n126V h D k m u (p.2 :: w)).sum).sum + ([[], [4], [6]].map fun w => n126Log2 u h D k w *
    ((n126Pole2 u h D k).map fun p => p.1 * n126V h D k m u (p.2 :: w)).sum).sum)

/-- The value of the term `N(8;6)`. The parameter `m` is the root of `k (D + k)`. -/
noncomputable def i1BValN86 (h D k m u : ℝ) : ℝ :=
  ([[], [0], [1], [5]].map fun w => n86Log1 u h D k w *
    ((n86Pole1 u h D k).map fun p => p.1 * n86V h D k m u (p.2 :: w)).sum).sum +
  ([[], [5]].map fun w => n86Log2 u h D k w *
    ((n86Pole2 u h D k).map fun p => p.1 * n86V h D k m u (p.2 :: w)).sum).sum

/-- The value of the term `N(13;6)`, with the sign of `i1J3_terms`. The parameter `m` is the root of
`k (D + k)`. -/
noncomputable def i1BValN136 (h D k m u : ℝ) : ℝ :=
  -(([[], [0], [1], [5]].map fun w => n136Log1 u h D k w *
      ((n136Pole1 u h D k).map fun p => p.1 * n136V h D k m u (p.2 :: w)).sum).sum +
    ([[4], [5]].map fun w => n136Log2 w *
      ((n136Pole2 u h D k).map fun p => p.1 * n136V h D k m u (p.2 :: w)).sum).sum)

/-- The value of the term `T(8,12;6)` without the pole `δ`, with the sign of `i1J3_terms`. The
parameter `m` is the root of `k (D + k)`. -/
noncomputable def i1BValR8126 (h D k m u : ℝ) : ℝ :=
  -(r8126Words.map fun w => r8126K u h D k w * (rPf u h D k 0 * r8126V h D k m u (0 :: w) +
    rPf u h D k 1 * r8126V h D k m u (1 :: w) + rPf u h D k 2 * r8126V h D k m u (2 :: w) +
    rPf u h D k 3 * if w = [] then (lkTb h D)⁻¹ else
      (r8126V h D k m u w - r8126V h D k m u (2 :: w.tail)) /
        (lkTb h D - (r8126Rat h D k (w.headD 0)).val u))).sum

/-- The value of the term `N(12;7)`. -/
noncomputable def i1BValN127 (h D k u : ℝ) : ℝ :=
  (([[], [1]].map fun w => n127Log1 h D k w * ((n127Pole1 u h D k).map fun p => p.1 * n127V h D k u
    (p.2 :: w)).sum).sum + ([[], ].map fun w => n127Log2 u h D k w * ((n127Pole2 u h D k).map fun p
    => p.1 * n127V h D k u (p.2 :: w)).sum).sum)

/-- The value of the term `N(12;3)`. -/
noncomputable def i1BValN123 (h D k u : ℝ) : ℝ :=
  (-(([[], [1]].map fun w => n123Log1 h D k w * ((n123Pole1 u h D k).map fun p => p.1 * n123V h D k
    u (p.2 :: w)).sum).sum + ([[], ].map fun w => n123Log2 u h D k w * ((n123Pole2 u h D k).map fun
    p => p.1 * n123V h D k u (p.2 :: w)).sum).sum))

/-- The value of the term `N(13;4)`. -/
noncomputable def i1BValN134 (h D k u : ℝ) : ℝ :=
  (([[], [1], [4], [5]].map fun w => n134Log1 h D k w * ((n134Pole1 u h D k).map fun p => p.1 *
    n134V h D k u (p.2 :: w)).sum).sum + ([[5], [6]].map fun w => n134Log2 w * ((n134Pole2 u h D
    k).map fun p => p.1 * n134V h D k u (p.2 :: w)).sum).sum)

/-- The value of the term `N(13;7)`. -/
noncomputable def i1BValN137 (h D k u : ℝ) : ℝ :=
  (([[], [1]].map fun w => n137Log1 h D k w * ((n137Pole1 u h D k).map fun p => p.1 * n137V h D k u
    (p.2 :: w)).sum).sum + ([[4], [5]].map fun w => n137Log2 w * ((n137Pole2 u h D k).map fun p =>
    p.1 * n137V h D k u (p.2 :: w)).sum).sum)

/-- The value of the term `N(13;5)`. -/
noncomputable def i1BValN135 (h D k u : ℝ) : ℝ :=
  (-(([[], [1]].map fun w => n135Log1 h D k w * ((n135Pole1 u h D k).map fun p => p.1 * n135V h D k
    u (p.2 :: w)).sum).sum))

/-- The value of the term `N(9; i)`, `i = 1, 3, 7` for `j = 0, 1, 2`, without the sign. -/
noncomputable def i1BValN9 (j : Fin 3) (h D k u : ℝ) : ℝ :=
  (-(D + k) ^ 4 / (2 * (h + (D + k)) ^ 2 * (u * (D + k) + h) * D) * ((k / h * log (n9Data h D k
    j).1 + log (h / k / (n9Data h D k j).2.1) / (h / k - (n9Data h D k j).2.1)) * log (lkTb h D) -
    (n9Data h D k j).2.2 * (k / h) * mwordInf [lkTb h D, 1]))

end QED.ThreeLoopE

end
