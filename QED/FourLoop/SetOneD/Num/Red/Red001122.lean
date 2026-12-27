/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.WordRel
public import QED.FourLoop.SetOneD.Num.WordData001122
public import QED.FourLoop.SetOneD.Num.Red.Data001122_0
public import QED.FourLoop.SetOneD.Num.Red.Data001122_1

/-!
# The word 001122: reduction

The function `H` of the word at the momentum `s` as a combination of values of labels of the 44
sectors.
-/

@[expose] public section

open QED.DimReg.GaussCert QED.Algebra.CompactCert QED.FourLoop.QuenchedLoop.Num.Rel


namespace QED.FourLoop.QuenchedLoop.Num.W001122

/-- The scalar products of the word in the variables of the sector 22. -/
def redR : Route := ⟨44, 22, [.kept 0, .kept 1, .kept 2, .kept 3, .kept 4, .kept 5, .lin ⟨[(1,
  2)], 0, 0, 0⟩, .lin ⟨[(6, 1)], 0, 0, 0⟩, .lin ⟨[(1, 1), (3, 1), (5, -1)], 0, 0, 0⟩, .lin ⟨[(0,
  2)], 0, 0, 0⟩, .lin ⟨[(0, 1), (3, 1), (4, -1)], 0, 0, 0⟩, .lin ⟨[(3, 2)], 0, -2, 0⟩, .lin ⟨[(7,
  1)], 0, 0, 0⟩, .lin ⟨[(8, 1)], 0, 0, 0⟩, .lin ⟨[(2, -1), (3, 1)], 1, 0, 0⟩], [0, 1, 2, 3, 4, 5],
  [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]], [[1, 0, 0], [0, 1, 0], [0, 0, 1]],
  [([0, 1, 0, 0], [0, 1, 0, 0]), ([1, 0, 0, 0], [1, 0, 0, 0]), ([0, 0, 1, -1], [0, 0, 1, -1]),
  ([0, 0, 1, 0], [0, 0, 1, 0]), ([0, 1, -1, 0], [0, 1, -1, 0]), ([1, 0, -1, 0], [1, 0, -1, 0]),
  ([2, 0, 0, 0], [0, 1, 0, 0]), ([2, 0, 0, 0], [0, 0, 0, 1]), ([0, 2, 0, 0], [0, 0, 0, 1])]⟩

theorem redOK : wordData.redOK redR 1539317405559 = true := by decide +kernel

theorem redC : checkT 43 13 7 redT 1539317405559 redQ (wordData.redTerms redR) redE (redS0 ++
  redS1 ++ redS2 ++ redS3 ++ redS4) = true := by decide +kernel

/-- **The reduction of the word 001122**: `16 q` times its function `H` at the momentum `s` is a
combination of values of labels of the 44 sectors. -/
theorem reduction {d s : ℝ} (hd : d ∈ Dims) (hs : 0 < s) : 16 * evL redQ d s *
    wordData.top.val d s = (combOf sectors false redE).val d s :=
  WordData.reduction redOK (D₀ := -1)
    (A₀ := [[0, -1, 0, 0, 0, 0], [-1, 0, 0, 0, 0, 0], [0, 0, -1, 0, 0, 0]])
    (by decide +kernel)
    (j := 22) (by decide +kernel) fams22 (by decide +kernel) (by decide +kernel) redC hd hs

end QED.FourLoop.QuenchedLoop.Num.W001122
