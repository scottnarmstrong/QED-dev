/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.WordRel
public import QED.FourLoop.SetOneD.Num.WordData012021
public import QED.FourLoop.SetOneD.Num.Red.Data012021_0
public import QED.FourLoop.SetOneD.Num.Red.Data012021_1
public import QED.FourLoop.SetOneD.Num.Red.Data012021_2
public import QED.FourLoop.SetOneD.Num.Red.Data012021_3

/-!
# The word 012021: reduction

The function `H` of the word at the momentum `s` as a combination of values of labels of the 44
sectors.
-/

@[expose] public section

open QED.DimReg.GaussCert QED.Algebra.CompactCert QED.FourLoop.QuenchedLoop.Num.Rel


namespace QED.FourLoop.QuenchedLoop.Num.W012021

/-- The scalar products of the word in the variables of the sector 41. -/
def redR : Route := ⟨44, 41, [.kept 0, .kept 1, .kept 2, .kept 3, .kept 4, .kept 5, .kept 6, .kept
  7, .lin ⟨[(1, 2)], 0, 0, 0⟩, .lin ⟨[(8, 1)], 0, 0, 0⟩, .lin ⟨[(1, -1), (4, -1), (7, 1), (8, 1)],
  0, 0, 0⟩, .lin ⟨[(0, 2)], 0, 0, 0⟩, .lin ⟨[(0, 1), (3, 1), (4, -1)], 0, 0, 0⟩, .lin ⟨[(3, 2)],
  0, -2, 0⟩, .lin ⟨[(4, -1), (5, 1), (6, -1), (7, 1)], 0, 0, 0⟩, .lin ⟨[(2, -1), (3, 1), (4, -1),
  (5, 1)], 0, 0, 0⟩, .lin ⟨[(2, -1), (3, 1)], 1, 0, 0⟩], [0, 1, 2, 3, 4, 5, 6, 7], [[1, 0, 0, 0],
  [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]], [[1, 0, 0], [0, 1, 0], [0, 0, 1]], [([0, 1, 0, 0],
  [0, 1, 0, 0]), ([1, 0, 0, 0], [1, 0, 0, 0]), ([0, 0, 1, -1], [0, 0, 1, -1]), ([0, 0, 1, 0], [0,
  0, 1, 0]), ([0, 1, -1, 0], [0, 1, -1, 0]), ([0, 1, -1, 1], [0, 1, -1, 1]), ([1, -1, 1, -1], [1,
  -1, 1, -1]), ([1, -1, 1, 0], [1, -1, 1, 0]), ([2, 0, 0, 0], [0, 1, 0, 0])]⟩

theorem redOK : wordData.redOK redR 2845272668023 = true := by decide +kernel

theorem redC : checkT 48 13 8 redT 2845272668023 redQ (wordData.redTerms redR) redE (redS0 ++
  redS1 ++ redS2 ++ redS3 ++ redS4 ++ redS5 ++ redS6 ++ redS7 ++ redS8 ++ redS9 ++ redS10 ++
  redS11 ++ redS12 ++ redS13 ++ redS14) = true := by decide +kernel

/-- **The reduction of the word 012021**: `16 q` times its function `H` at the momentum `s` is a
combination of values of labels of the 44 sectors. -/
theorem reduction {d s : ℝ} (hd : d ∈ Dims) (hs : 0 < s) : 16 * evL redQ d s *
    wordData.top.val d s = (combOf sectors false redE).val d s :=
  WordData.reduction redOK (D₀ := -1)
    (A₀ := [[0, -1, 0, 0, 0, 0, 0, 0], [-1, 0, 0, 0, 0, 0, 0, 0], [0, 0, -1, 0, 0, 0, 0, 0]])
    (by decide +kernel)
    (j := 41) (by decide +kernel) fams41 (by decide +kernel) (by decide +kernel) redC hd hs

end QED.FourLoop.QuenchedLoop.Num.W012021
