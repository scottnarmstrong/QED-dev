/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SetTerms

/-!
# The terms of set 6

All four photons cross the external vertex.

Set 6 is a sum of 38 terms: 17 words of its diagrams with their weights (a word and its mirror
image are counted together), and 21 words of the counterterm products. `setSixMoves` sends the
47 terms of `termsOfSet 5` to them.
-/

@[expose] public section

open QED QED.FourLoop QED.DimReg
open scoped Classical

namespace QED.FourLoop.GroupV.Word

noncomputable section

/-- A part of the terms. -/
def setSixTerms₁ : List (Fin 17 × ReadingTerm) := [
  (8, 1, [.vertex true [0, 1, 2, 3, 0, 1, 2, 3] 4 0 0]),
  (9, 2, [.vertex true [0, 1, 2, 3, 0, 1, 3, 2] 4 0 0]),
  (10, 1, [.vertex true [0, 1, 2, 3, 0, 2, 1, 3] 4 0 0]),
  (12, 2, [.vertex true [0, 1, 2, 3, 0, 2, 3, 1] 4 0 0]),
  (11, 2, [.vertex true [0, 1, 2, 3, 0, 3, 1, 2] 4 0 0]),
  (13, 2, [.vertex true [0, 1, 2, 3, 0, 3, 2, 1] 4 0 0]),
  (15, 1, [.vertex true [0, 1, 2, 3, 1, 0, 3, 2] 4 0 0]),
  (12, 1, [.vertex true [1, 0, 2, 3, 0, 2, 3, 1] 4 0 0]),
  (13, 2, [.vertex true [1, 0, 2, 3, 0, 3, 2, 1] 4 0 0]),
  (16, 2, [.vertex true [0, 1, 2, 3, 2, 0, 3, 1] 4 0 0]),
  (16, 1, [.vertex true [0, 1, 2, 3, 2, 3, 0, 1] 4 0 0]),
  (11, 1, [.vertex true [2, 1, 0, 3, 0, 3, 1, 2] 4 0 0]),
  (11, 1, [.vertex true [0, 1, 2, 3, 3, 0, 1, 2] 4 0 0]),
  (13, 2, [.vertex true [0, 1, 2, 3, 3, 0, 2, 1] 4 0 0]),
  (13, 1, [.vertex true [1, 0, 2, 3, 3, 0, 2, 1] 4 0 0]),
  (12, 1, [.vertex true [0, 1, 2, 3, 3, 2, 0, 1] 4 0 0]),
  (8, 1, [.vertex true [0, 1, 2, 3, 3, 2, 1, 0] 4 0 0]),
  (1, -1, [.vertex false [1, 2, 3, 1, 2, 3] 3 0 0, .vertex true [0, 0] 1 0 0]),
  (2, -1, [.vertex false [1, 2, 3, 1, 3, 2] 3 0 0, .vertex true [0, 0] 1 0 0]),
  (2, -1, [.vertex false [2, 3, 1, 3, 2, 1] 3 0 0, .vertex true [0, 0] 1 0 0]),
  (2, -1, [.vertex false [2, 1, 3, 1, 3, 2] 3 0 0, .vertex true [0, 0] 1 0 0]),
  (2, -1, [.vertex false [1, 2, 3, 3, 1, 2] 3 0 0, .vertex true [0, 0] 1 0 0]),
  (1, -1, [.vertex false [1, 2, 3, 3, 2, 1] 3 0 0, .vertex true [0, 0] 1 0 0]),
  (0, 2, [.vertex false [0, 0] 1 0 0, .vertex false [1, 2, 1, 2] 2 0 0, .vertex true [3, 3] 1 0 0]),
  (0, 2, [.vertex false [0, 0] 1 0 0, .vertex false [1, 2, 2, 1] 2 0 0, .vertex true [3, 3] 1 0 0]),
  (0, -1, [.vertex false [0, 0] 1 0 0, .vertex false [1, 1] 1 0 0, .vertex false [2, 2] 1 0 0,
    .vertex true [3, 3] 1 0 0]),
  (0, -1, [.vertex false [0, 1, 0, 1] 2 0 0, .vertex true [2, 3, 2, 3] 2 0 0]),
  (0, -1, [.vertex false [0, 1, 1, 0] 2 0 0, .vertex true [2, 3, 2, 3] 2 0 0]),
  (0, 1, [.vertex false [0, 0] 1 0 0, .vertex false [1, 1] 1 0 0, .vertex true [2, 3, 2, 3] 2 0 0]),
  (0, -1, [.vertex false [0, 1, 0, 1] 2 0 0, .vertex true [2, 3, 3, 2] 2 0 0])]

/-- A part of the terms. -/
def setSixTerms₂ : List (Fin 17 × ReadingTerm) := [
  (0, -1, [.vertex false [0, 1, 1, 0] 2 0 0, .vertex true [2, 3, 3, 2] 2 0 0]),
  (0, 1, [.vertex false [0, 0] 1 0 0, .vertex false [1, 1] 1 0 0, .vertex true [2, 3, 3, 2] 2 0 0]),
  (1, -1, [.vertex false [0, 0] 1 0 0, .vertex true [1, 2, 3, 1, 2, 3] 3 0 0]),
  (2, -1, [.vertex false [0, 0] 1 0 0, .vertex true [1, 2, 3, 1, 3, 2] 3 0 0]),
  (2, -1, [.vertex false [0, 0] 1 0 0, .vertex true [2, 3, 1, 3, 2, 1] 3 0 0]),
  (2, -1, [.vertex false [0, 0] 1 0 0, .vertex true [2, 1, 3, 1, 3, 2] 3 0 0]),
  (2, -1, [.vertex false [0, 0] 1 0 0, .vertex true [1, 2, 3, 3, 1, 2] 3 0 0]),
  (1, -1, [.vertex false [0, 0] 1 0 0, .vertex true [1, 2, 3, 3, 2, 1] 3 0 0])]

/-- **The terms of set 6.** -/
def setSixTerms : List (Fin 17 × ReadingTerm) := setSixTerms₁ ++ setSixTerms₂

/-- A part of the moves. -/
def setSixMoves₁ : List (ℕ × List Photon × List Bool) := [
  (17, [0, 1, 2, 3], [false, false]),
  (18, [0, 1, 2, 3], [false, false]),
  (19, [0, 2, 3, 1], [false, false]),
  (20, [0, 2, 1, 3], [false, false]),
  (21, [0, 1, 2, 3], [false, false]),
  (22, [0, 1, 2, 3], [false, false]),
  (23, [3, 0, 1, 2], [false, false, false]),
  (24, [3, 0, 1, 2], [false, false, false]),
  (23, [3, 1, 2, 0], [false, false, false]),
  (24, [3, 1, 2, 0], [false, false, false]),
  (25, [3, 0, 1, 2], [false, false, false, false]),
  (26, [2, 3, 0, 1], [false, false]),
  (27, [2, 3, 0, 1], [false, false]),
  (28, [2, 3, 0, 1], [false, false, false]),
  (29, [2, 3, 0, 1], [false, false]),
  (30, [2, 3, 0, 1], [false, false]),
  (31, [2, 3, 0, 1], [false, false, false]),
  (32, [1, 2, 3, 0], [false, false]),
  (33, [1, 2, 3, 0], [false, false]),
  (34, [2, 3, 1, 0], [false, false]),
  (35, [2, 1, 3, 0], [false, false]),
  (36, [1, 2, 3, 0], [false, false]),
  (37, [1, 2, 3, 0], [false, false]),
  (0, [0, 1, 2, 3], [false]),
  (1, [0, 1, 2, 3], [false]),
  (2, [0, 1, 2, 3], [false]),
  (3, [0, 1, 2, 3], [false]),
  (4, [0, 1, 2, 3], [false]),
  (5, [0, 1, 2, 3], [false]),
  (1, [2, 3, 1, 0], [true])]

/-- A part of the moves. -/
def setSixMoves₂ : List (ℕ × List Photon × List Bool) := [
  (6, [0, 1, 2, 3], [false]),
  (3, [1, 3, 2, 0], [true]),
  (7, [1, 0, 2, 3], [false]),
  (9, [1, 3, 0, 2], [true]),
  (8, [1, 0, 2, 3], [false]),
  (4, [2, 1, 3, 0], [true]),
  (9, [0, 1, 2, 3], [false]),
  (5, [1, 2, 3, 0], [true]),
  (8, [1, 2, 3, 0], [true]),
  (10, [0, 1, 2, 3], [false]),
  (11, [2, 1, 0, 3], [false]),
  (12, [0, 1, 2, 3], [false]),
  (13, [0, 1, 2, 3], [false]),
  (13, [1, 2, 0, 3], [true]),
  (14, [1, 0, 2, 3], [false]),
  (15, [0, 1, 2, 3], [false]),
  (16, [0, 1, 2, 3], [false])]

/-- The moves of the terms of set 6: number of the target, names of the letters, mirror images of
the factors. -/
def setSixMoves : List (ℕ × List Photon × List Bool) := setSixMoves₁ ++ setSixMoves₂

/-- The moves pass their test. -/
theorem setSixMoves_mergesB :
    mergesB (integerTerms 5) (setSixTerms.map Prod.snd) setSixMoves = true := by decide +kernel

/-- The terms fit their hosts. -/
theorem setSixTerms_fitsHostB :
    (setSixTerms.all fun κ => fitsHostB (hostPhotonBits κ.1) κ.2) = true := by decide +kernel

/-- **The 38 terms stand for set 6.** -/
theorem setSixTerms_representSet : RepresentsSet 5 setSixTerms :=
  RepresentsSet.of_tests setSixMoves_mergesB setSixTerms_fitsHostB

end

end QED.FourLoop.GroupV.Word
