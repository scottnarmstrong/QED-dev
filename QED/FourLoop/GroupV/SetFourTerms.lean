/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SetTerms

/-!
# The terms of set 4

Two photons cross the external vertex, and one photon lies on each side of it.

Set 4 is a sum of 88 terms: 30 words of its diagrams with their weights (a word and its mirror
image are counted together), and 58 words of the counterterm products. `setFourMoves` sends the
108 terms of `termsOfSet 3` to them.
-/

@[expose] public section

open QED QED.FourLoop QED.DimReg
open scoped Classical

namespace QED.FourLoop.GroupV.Word

noncomputable section

/-- A part of the terms. -/
def setFourTerms₁ : List (Fin 17 × ReadingTerm) := [
  (0, 1, [.vertex true [0, 1, 0, 2, 1, 3, 2, 3] 4 0 0]),
  (0, 2, [.vertex true [0, 1, 0, 2, 1, 3, 3, 2] 4 0 0]),
  (3, 1, [.vertex true [0, 1, 0, 2, 2, 3, 1, 3] 4 0 0]),
  (3, 2, [.vertex true [0, 1, 0, 2, 2, 3, 3, 1] 4 0 0]),
  (1, 2, [.vertex true [0, 1, 0, 2, 3, 1, 2, 3] 4 0 0]),
  (2, 2, [.vertex true [0, 1, 0, 2, 3, 1, 3, 2] 4 0 0]),
  (3, 2, [.vertex true [0, 1, 0, 2, 3, 2, 1, 3] 4 0 0]),
  (3, 2, [.vertex true [0, 1, 0, 2, 3, 2, 3, 1] 4 0 0]),
  (2, 2, [.vertex true [0, 1, 0, 2, 3, 3, 1, 2] 4 0 0]),
  (1, 2, [.vertex true [0, 1, 0, 2, 3, 3, 2, 1] 4 0 0]),
  (0, 1, [.vertex true [1, 0, 0, 2, 1, 3, 3, 2] 4 0 0]),
  (3, 1, [.vertex true [1, 0, 0, 2, 2, 3, 3, 1] 4 0 0]),
  (3, 2, [.vertex true [1, 0, 0, 2, 3, 2, 3, 1] 4 0 0]),
  (1, 2, [.vertex true [1, 0, 0, 2, 3, 3, 2, 1] 4 0 0]),
  (1, 2, [.vertex true [3, 2, 1, 3, 2, 0, 0, 1] 4 0 0]),
  (3, 2, [.vertex true [3, 1, 2, 3, 2, 0, 0, 1] 4 0 0]),
  (4, 1, [.vertex true [0, 1, 2, 0, 3, 1, 2, 3] 4 0 0]),
  (5, 2, [.vertex true [0, 1, 2, 0, 3, 1, 3, 2] 4 0 0]),
  (6, 1, [.vertex true [0, 1, 2, 0, 3, 2, 1, 3] 4 0 0]),
  (7, 2, [.vertex true [0, 1, 2, 0, 3, 2, 3, 1] 4 0 0]),
  (5, 2, [.vertex true [0, 1, 2, 0, 3, 3, 1, 2] 4 0 0]),
  (7, 2, [.vertex true [0, 1, 2, 0, 3, 3, 2, 1] 4 0 0]),
  (2, 2, [.vertex true [2, 3, 1, 3, 2, 0, 0, 1] 4 0 0]),
  (14, 1, [.vertex true [0, 1, 2, 1, 3, 0, 3, 2] 4 0 0]),
  (7, 1, [.vertex true [1, 0, 2, 0, 3, 2, 3, 1] 4 0 0]),
  (5, 2, [.vertex true [2, 3, 1, 3, 0, 0, 1, 2] 4 0 0]),
  (2, 2, [.vertex true [2, 1, 3, 3, 2, 0, 0, 1] 4 0 0]),
  (14, 2, [.vertex true [0, 2, 1, 1, 3, 0, 3, 2] 4 0 0]),
  (14, 1, [.vertex true [0, 2, 1, 1, 3, 3, 0, 2] 4 0 0]),
  (5, 1, [.vertex true [2, 1, 0, 0, 3, 3, 1, 2] 4 0 0])]

/-- A part of the terms. -/
def setFourTerms₂ : List (Fin 17 × ReadingTerm) := [
  (0, -1, [.vertex false [1, 0, 0, 2, 1, 2] 3 0 0, .vertex true [3, 3] 1 0 0]),
  (0, -1, [.vertex false [1, 0, 0, 2, 2, 1] 3 0 0, .vertex true [3, 3] 1 0 0]),
  (0, -1, [.vertex false [0, 1, 0, 2, 1, 2] 3 0 0, .vertex true [3, 3] 1 0 0]),
  (0, -1, [.vertex false [0, 1, 0, 2, 2, 1] 3 0 0, .vertex true [3, 3] 1 0 0]),
  (0, 1, [.vertex false [0, 1, 1, 0] 3 0 1, .vertex true [2, 2] 1 0 0, .mass [3, 3] 0]),
  (0, 1, [.vertex false [0, 1, 0, 1] 3 0 1, .vertex true [2, 2] 1 0 0, .mass [3, 3] 0]),
  (0, 1, [.vertex false [0, 1, 0, 1] 1 1 0, .vertex true [2, 2] 1 0 0, .mass [3, 3] 0]),
  (0, 1, [.vertex false [0, 1, 1, 0] 1 1 0, .vertex true [2, 2] 1 0 0, .mass [3, 3] 0]),
  (0, -1, [.vertex false [0, 0] 1 1 1, .vertex true [1, 1] 1 0 0, .mass [2, 2] 0, .mass [3, 3] 0]),
  (0, -1, [.vertex false [0, 1, 0, 1] 1 0 0, .vertex true [2, 3, 3, 2] 3 0 0]),
  (0, -1, [.vertex false [0, 1, 1, 0] 1 0 0, .vertex true [2, 3, 3, 2] 3 0 0]),
  (0, 1, [.vertex false [0, 0] 1 0 1, .vertex true [1, 2, 2, 1] 3 0 0, .mass [3, 3] 0]),
  (0, -1, [.vertex false [0, 1, 0, 1] 1 0 0, .vertex true [2, 3, 2, 3] 3 0 0]),
  (0, -1, [.vertex false [0, 1, 1, 0] 1 0 0, .vertex true [2, 3, 2, 3] 3 0 0]),
  (0, 1, [.vertex false [0, 0] 1 0 1, .vertex true [1, 2, 1, 2] 3 0 0, .mass [3, 3] 0]),
  (0, 1, [.vertex false [0, 1, 0, 1] 1 0 0, .vertex true [2, 2] 1 1 0, .mass [3, 3] 0]),
  (0, 1, [.vertex false [0, 1, 1, 0] 1 0 0, .vertex true [2, 2] 1 1 0, .mass [3, 3] 0]),
  (0, -1, [.vertex false [0, 0] 1 0 1, .vertex true [1, 1] 1 1 0, .mass [2, 2] 0, .mass [3, 3] 0]),
  (0, -1, [.vertex false [0, 1, 1, 0] 3 0 0, .vertex true [2, 3, 2, 3] 1 0 0]),
  (0, -1, [.vertex false [0, 1, 0, 1] 3 0 0, .vertex true [2, 3, 2, 3] 1 0 0]),
  (0, 1, [.vertex false [0, 0] 1 1 0, .vertex true [1, 2, 1, 2] 1 0 0, .mass [3, 3] 0]),
  (0, -1, [.vertex false [0, 1, 1, 0] 3 0 0, .vertex true [2, 3, 3, 2] 1 0 0]),
  (0, -1, [.vertex false [0, 1, 0, 1] 3 0 0, .vertex true [2, 3, 3, 2] 1 0 0]),
  (0, 1, [.vertex false [0, 0] 1 1 0, .vertex true [1, 2, 2, 1] 1 0 0, .mass [3, 3] 0]),
  (0, 1, [.vertex false [0, 1, 1, 0] 3 0 0, .vertex true [2, 2] 1 0 1, .mass [3, 3] 0]),
  (0, 1, [.vertex false [0, 1, 0, 1] 3 0 0, .vertex true [2, 2] 1 0 1, .mass [3, 3] 0]),
  (0, -1, [.vertex false [0, 0] 1 1 0, .vertex true [1, 1] 1 0 1, .mass [2, 2] 0, .mass [3, 3] 0]),
  (0, -1, [.vertex false [0, 0] 1 0 0, .vertex true [2, 1, 1, 3, 2, 3] 3 0 0]),
  (0, -1, [.vertex false [0, 0] 1 0 0, .vertex true [2, 1, 1, 3, 3, 2] 3 0 0]),
  (0, -1, [.vertex false [0, 0] 1 0 0, .vertex true [1, 2, 1, 3, 2, 3] 3 0 0])]

/-- A part of the terms. -/
def setFourTerms₃ : List (Fin 17 × ReadingTerm) := [
  (0, -1, [.vertex false [0, 0] 1 0 0, .vertex true [1, 2, 1, 3, 3, 2] 3 0 0]),
  (0, 1, [.vertex false [0, 0] 1 0 0, .vertex true [1, 2, 2, 1] 3 0 1, .mass [3, 3] 0]),
  (0, 1, [.vertex false [0, 0] 1 0 0, .vertex true [1, 2, 1, 2] 3 0 1, .mass [3, 3] 0]),
  (0, 1, [.vertex false [0, 0] 1 0 0, .vertex true [1, 2, 1, 2] 1 1 0, .mass [3, 3] 0]),
  (0, 1, [.vertex false [0, 0] 1 0 0, .vertex true [1, 2, 2, 1] 1 1 0, .mass [3, 3] 0]),
  (0, -1, [.vertex false [0, 0] 1 0 0, .vertex true [1, 1] 1 1 1, .mass [2, 2] 0, .mass [3, 3] 0]),
  (2, -1, [.vertex true [1, 2, 3, 3, 1, 2] 4 0 1, .mass [0, 0] 0]),
  (1, -1, [.vertex true [1, 2, 3, 3, 2, 1] 4 0 1, .mass [0, 0] 0]),
  (2, -1, [.vertex true [2, 3, 1, 3, 2, 1] 4 0 1, .mass [0, 0] 0]),
  (2, -1, [.vertex true [2, 1, 3, 1, 3, 2] 4 0 1, .mass [0, 0] 0]),
  (0, -1, [.vertex true [1, 0, 0, 2, 1, 2] 4 0 1, .mass [3, 3] 0]),
  (0, -1, [.vertex true [1, 0, 0, 2, 2, 1] 4 0 1, .mass [3, 3] 0]),
  (1, -1, [.vertex true [1, 2, 3, 1, 2, 3] 4 0 1, .mass [0, 0] 0]),
  (2, -1, [.vertex true [1, 2, 3, 1, 3, 2] 4 0 1, .mass [0, 0] 0]),
  (0, -1, [.vertex true [0, 1, 0, 2, 1, 2] 4 0 1, .mass [3, 3] 0]),
  (0, -1, [.vertex true [0, 1, 0, 2, 2, 1] 4 0 1, .mass [3, 3] 0]),
  (1, -1, [.vertex true [1, 2, 3, 1, 2, 3] 2 1 0, .mass [0, 0] 0]),
  (2, -1, [.vertex true [1, 2, 3, 1, 3, 2] 2 1 0, .mass [0, 0] 0]),
  (2, -1, [.vertex true [2, 3, 1, 3, 2, 1] 2 1 0, .mass [0, 0] 0]),
  (2, -1, [.vertex true [2, 1, 3, 1, 3, 2] 2 1 0, .mass [0, 0] 0]),
  (2, -1, [.vertex true [1, 2, 3, 3, 1, 2] 2 1 0, .mass [0, 0] 0]),
  (1, -1, [.vertex true [1, 2, 3, 3, 2, 1] 2 1 0, .mass [0, 0] 0]),
  (0, -1, [.vertex true [0, 1, 0, 2, 1, 2] 2 1 0, .mass [3, 3] 0]),
  (0, -1, [.vertex true [0, 1, 0, 2, 2, 1] 2 1 0, .mass [3, 3] 0]),
  (0, -1, [.vertex true [1, 0, 0, 2, 1, 2] 2 1 0, .mass [3, 3] 0]),
  (0, -1, [.vertex true [1, 0, 0, 2, 2, 1] 2 1 0, .mass [3, 3] 0]),
  (0, 1, [.vertex true [0, 1, 0, 1] 2 1 1, .mass [2, 2] 0, .mass [3, 3] 0]),
  (0, 1, [.vertex true [0, 1, 1, 0] 2 1 1, .mass [2, 2] 0, .mass [3, 3] 0])]

/-- **The terms of set 4.** -/
def setFourTerms : List (Fin 17 × ReadingTerm) := setFourTerms₁ ++ setFourTerms₂ ++ setFourTerms₃

/-- A part of the moves. -/
def setFourMoves₁ : List (ℕ × List Photon × List Bool) := [
  (32, [3, 0, 1, 2], [false, false]),
  (33, [3, 0, 1, 2], [false, false]),
  (30, [3, 1, 0, 2], [false, false]),
  (31, [3, 1, 0, 2], [false, false]),
  (35, [2, 0, 1, 3], [false, false, false]),
  (34, [2, 0, 1, 3], [false, false, false]),
  (36, [2, 0, 1, 3], [false, false, false]),
  (37, [2, 0, 1, 3], [false, false, false]),
  (38, [1, 0, 2, 3], [false, false, false, false]),
  (49, [2, 3, 0, 1], [false, false]),
  (48, [2, 3, 0, 1], [false, false]),
  (50, [1, 2, 0, 3], [false, false, false]),
  (42, [2, 3, 0, 1], [false, false]),
  (43, [2, 3, 0, 1], [false, false]),
  (44, [1, 2, 0, 3], [false, false, false]),
  (52, [2, 3, 0, 1], [false, false]),
  (51, [2, 3, 0, 1], [false, false]),
  (53, [1, 2, 0, 3], [false, false, false]),
  (39, [2, 3, 0, 1], [false, false]),
  (40, [2, 3, 0, 1], [false, false]),
  (41, [1, 2, 0, 3], [false, false, false]),
  (55, [2, 3, 0, 1], [false, false, false]),
  (54, [2, 3, 0, 1], [false, false, false]),
  (56, [1, 2, 0, 3], [false, false, false, false]),
  (45, [2, 3, 0, 1], [false, false, false]),
  (46, [2, 3, 0, 1], [false, false, false]),
  (47, [1, 2, 0, 3], [false, false, false, false]),
  (59, [1, 2, 3, 0], [false, false]),
  (60, [1, 2, 3, 0], [false, false]),
  (57, [2, 1, 3, 0], [false, false])]

/-- A part of the moves. -/
def setFourMoves₂ : List (ℕ × List Photon × List Bool) := [
  (58, [2, 1, 3, 0], [false, false]),
  (62, [1, 2, 3, 0], [false, false, false]),
  (61, [1, 2, 3, 0], [false, false, false]),
  (63, [1, 2, 3, 0], [false, false, false]),
  (64, [1, 2, 3, 0], [false, false, false]),
  (65, [1, 2, 3, 0], [false, false, false, false]),
  (16, [0, 1, 2, 3], [false]),
  (17, [0, 1, 2, 3], [false]),
  (18, [0, 1, 2, 3], [false]),
  (19, [0, 1, 2, 3], [false]),
  (20, [0, 1, 2, 3], [false]),
  (21, [0, 1, 2, 3], [false]),
  (4, [3, 2, 1, 0], [true]),
  (14, [3, 2, 1, 0], [false]),
  (6, [3, 1, 2, 0], [true]),
  (15, [3, 1, 2, 0], [false]),
  (17, [2, 3, 1, 0], [true]),
  (23, [0, 1, 2, 3], [false]),
  (19, [1, 3, 2, 0], [true]),
  (24, [1, 0, 2, 3], [false]),
  (27, [2, 3, 0, 1], [true]),
  (25, [2, 3, 1, 0], [false]),
  (5, [2, 3, 1, 0], [true]),
  (22, [2, 3, 1, 0], [false]),
  (7, [1, 3, 2, 0], [true]),
  (12, [1, 3, 2, 0], [true]),
  (20, [2, 1, 3, 0], [true]),
  (27, [0, 2, 1, 3], [false]),
  (21, [1, 2, 3, 0], [true]),
  (25, [2, 1, 0, 3], [true])]

/-- A part of the moves. -/
def setFourMoves₃ : List (ℕ × List Photon × List Bool) := [
  (28, [0, 2, 1, 3], [false]),
  (29, [2, 1, 0, 3], [false]),
  (8, [2, 1, 3, 0], [true]),
  (26, [2, 1, 3, 0], [false]),
  (9, [1, 2, 3, 0], [true]),
  (13, [1, 2, 3, 0], [true]),
  (4, [0, 1, 2, 3], [false]),
  (5, [0, 1, 2, 3], [false]),
  (6, [0, 1, 2, 3], [false]),
  (7, [0, 1, 2, 3], [false]),
  (8, [0, 1, 2, 3], [false]),
  (9, [0, 1, 2, 3], [false]),
  (0, [0, 1, 2, 3], [false]),
  (1, [0, 1, 2, 3], [false]),
  (2, [0, 1, 2, 3], [false]),
  (3, [0, 1, 2, 3], [false]),
  (14, [1, 0, 2, 3], [true]),
  (22, [1, 0, 2, 3], [true]),
  (15, [1, 0, 2, 3], [true]),
  (12, [1, 0, 2, 3], [false]),
  (26, [1, 0, 2, 3], [true]),
  (13, [1, 0, 2, 3], [false]),
  (1, [2, 3, 1, 0], [true]),
  (10, [1, 0, 2, 3], [false]),
  (3, [1, 3, 2, 0], [true]),
  (11, [1, 0, 2, 3], [false]),
  (72, [1, 2, 3, 0], [false, false]),
  (73, [1, 2, 3, 0], [false, false]),
  (68, [2, 3, 1, 0], [false, false]),
  (69, [2, 1, 3, 0], [false, false])]

/-- A part of the moves. -/
def setFourMoves₄ : List (ℕ × List Photon × List Bool) := [
  (66, [1, 2, 3, 0], [false, false]),
  (67, [1, 2, 3, 0], [false, false]),
  (74, [0, 1, 2, 3], [false, false]),
  (75, [0, 1, 2, 3], [false, false]),
  (70, [1, 0, 2, 3], [false, false]),
  (71, [1, 0, 2, 3], [false, false]),
  (76, [1, 2, 3, 0], [false, false]),
  (77, [1, 2, 3, 0], [false, false]),
  (78, [2, 3, 1, 0], [false, false]),
  (79, [2, 1, 3, 0], [false, false]),
  (80, [1, 2, 3, 0], [false, false]),
  (81, [1, 2, 3, 0], [false, false]),
  (82, [0, 1, 2, 3], [false, false]),
  (83, [0, 1, 2, 3], [false, false]),
  (84, [1, 0, 2, 3], [false, false]),
  (85, [1, 0, 2, 3], [false, false]),
  (86, [0, 1, 2, 3], [false, false, false]),
  (87, [0, 1, 2, 3], [false, false, false])]

/-- The moves of the terms of set 4: number of the target, names of the letters, mirror images of
the factors. -/
def setFourMoves : List (ℕ × List Photon × List Bool) := setFourMoves₁ ++ setFourMoves₂ ++
  setFourMoves₃ ++ setFourMoves₄

/-- The moves pass their test. -/
theorem setFourMoves_mergesB :
    mergesB (integerTerms 3) (setFourTerms.map Prod.snd) setFourMoves = true := by decide +kernel

/-- The terms fit their hosts. -/
theorem setFourTerms_fitsHostB :
    (setFourTerms.all fun κ => fitsHostB (hostPhotonBits κ.1) κ.2) = true := by decide +kernel

/-- **The 88 terms stand for set 4.** -/
theorem setFourTerms_representSet : RepresentsSet 3 setFourTerms :=
  RepresentsSet.of_tests setFourMoves_mergesB setFourTerms_fitsHostB

end

end QED.FourLoop.GroupV.Word
