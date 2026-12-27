/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.WordRelF
public import QED.FourLoop.SetOneD.Num.WordData012012
public import QED.FourLoop.SetOneD.Num.Red.Data012012_0
public import QED.FourLoop.SetOneD.Num.Red.Data012012_1
public import QED.FourLoop.SetOneD.Num.Red.Data012012_2
public import QED.FourLoop.SetOneD.Num.Red.Data012012_3
public import QED.FourLoop.SetOneD.Num.Red.Data012012_4
public import QED.FourLoop.SetOneD.Num.Red.Data012012_5
public import QED.FourLoop.SetOneD.Num.Red.Data012012_6
public import QED.FourLoop.SetOneD.Num.Red.Data012012_7
public import QED.FourLoop.SetOneD.Num.Red.Data012012_8

/-!
# The word 012012: reduction

The function `H` of the word at the momentum `s` as a combination of values of labels of the 44
sectors.
-/

@[expose] public section

open QED.DimReg.GaussCert QED.Algebra.CompactCert QED.FourLoop.QuenchedLoop.Num.Rel


namespace QED.FourLoop.QuenchedLoop.Num.W012012

/-- The scalar products of the word in the variables of the sector 43. -/
def redR : Route := ⟨44, 43, [.kept 0, .kept 1, .kept 2, .kept 3, .kept 4, .kept 5, .kept 6, .kept
  7, .lin ⟨[(1, 2)], 0, 0, 0⟩, .lin ⟨[(8, 1)], 0, 0, 0⟩, .lin ⟨[(1, -1), (4, -1), (6, 1), (8, 1)],
  0, 0, 0⟩, .lin ⟨[(0, 2)], 0, 0, 0⟩, .lin ⟨[(0, 1), (3, 1), (4, -1)], 0, 0, 0⟩, .lin ⟨[(3, 2)],
  0, -2, 0⟩, .lin ⟨[(2, 1), (4, -1), (6, 1), (7, -1), (8, 1)], 0, 0, 0⟩, .lin ⟨[(3, 1), (4, -1),
  (5, 1), (7, -1), (8, 1)], 0, 0, 0⟩, .lin ⟨[(2, -1), (3, 1)], 1, 0, 0⟩], [0, 1, 2, 3, 4, 5, 6,
  7], [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]], [[1, 0, 0], [0, 1, 0], [0, 0, 1]],
  [([0, 1, 0, 0], [0, 1, 0, 0]), ([1, 0, 0, 0], [1, 0, 0, 0]), ([0, 0, 1, -1], [0, 0, 1, -1]),
  ([0, 0, 1, 0], [0, 0, 1, 0]), ([0, 1, -1, 0], [0, 1, -1, 0]), ([1, -1, 1, -1], [1, -1, 1, -1]),
  ([1, -1, 1, 0], [1, -1, 1, 0]), ([1, 0, 1, -1], [1, 0, 1, -1]), ([2, 0, 0, 0], [0, 1, 0, 0])]⟩

theorem redOK : wordData.redOK redR 2982711621495 = true := by decide +kernel

theorem redC : checkF 82 23 17 redT 2982711621495 redQ (wordData.redTerms redR) redE [(9, redF1,
  redS0), (6, redF2, redS1), (10, redF3, redS2), (6, redF4, redS3), (9, redF5, redS4 ++ redS5),
  (12, redF6, redS6), (9, redF7, redS7 ++ redS8), (11, redF8, redS9), (11, redF9, redS10 ++
  redS11), (10, redF10, redS12), (6, redF11, redS13 ++ redS14), (7, redF12, redS15), (7, redF13,
  redS16 ++ redS17), (11, redF14, redS18), (15, redF15, redS19 ++ redS20 ++ redS21), (10, redF16,
  redS22), (7, redF17, redS23 ++ redS24 ++ redS25), (12, redF18, redS26 ++ redS27), (10, redF19,
  redS28 ++ redS29), (8, redF20, redS30), (13, redF21, redS31 ++ redS32), (12, redF22, redS33),
  (10, redF23, redS34), (8, redF24, redS35), (0, redF0, redS36 ++ redS37 ++ redS38 ++ redS39 ++
  redS40 ++ redS41 ++ redS42 ++ redS43 ++ redS44 ++ redS45 ++ redS46 ++ redS47)] = true :=
  by decide +kernel

/-- **The reduction of the word 012012**: `16 q` times its function `H` at the momentum `s` is a
combination of values of labels of the 44 sectors. -/
theorem reduction {d s : ℝ} (hd : d ∈ Dims) (hs : 0 < s) : 16 * evL redQ d s *
    wordData.top.val d s = (combOf sectors false redE).val d s :=
  WordData.reductionF redOK (D₀ := -1)
    (A₀ := [[0, -1, 0, 0, 0, 0, 0, 0], [-1, 0, 0, 0, 0, 0, 0, 0], [0, 0, -1, 0, 0, 0, 0, 0]])
    (by decide +kernel)
    (j := 43) (by decide +kernel) fams43 (by decide +kernel) (by decide +kernel) redC hd hs

end QED.FourLoop.QuenchedLoop.Num.W012012
