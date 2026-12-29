/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SetTerms

/-!
# The terms of set 3

Set 3 is a sum of 76 terms: 20 words of the 40 diagrams with their weights (a word and its mirror
image are counted together), and 56 words of the counterterm products. `setThreeMoves` sends the 96
terms of `termsOfSet 2` to them.
-/

@[expose] public section

open QED QED.FourLoop QED.DimReg
open scoped Classical

namespace QED.FourLoop.GroupV.Word

noncomputable section

/-- **The terms of set 3.** -/
def setThreeTerms : List (Fin 17 × ReadingTerm) := [
  (0, 2, [.vertex true [0, 1, 0, 2, 1, 3, 2, 3] 3 0 0]),
  (0, 2, [.vertex true [0, 1, 0, 2, 1, 3, 3, 2] 3 0 0]),
  (0, 2, [.vertex true [0, 1, 0, 2, 1, 3, 3, 2] 5 0 0]),
  (3, 2, [.vertex true [0, 1, 0, 2, 2, 3, 1, 3] 3 0 0]),
  (3, 2, [.vertex true [0, 1, 0, 2, 2, 3, 3, 1] 3 0 0]),
  (3, 2, [.vertex true [0, 1, 0, 2, 2, 3, 3, 1] 5 0 0]),
  (1, 2, [.vertex true [0, 1, 0, 2, 3, 1, 2, 3] 3 0 0]),
  (2, 2, [.vertex true [0, 1, 0, 2, 3, 1, 3, 2] 3 0 0]),
  (3, 2, [.vertex true [0, 1, 0, 2, 3, 2, 1, 3] 3 0 0]),
  (3, 2, [.vertex true [0, 1, 0, 2, 3, 2, 3, 1] 3 0 0]),
  (2, 2, [.vertex true [0, 1, 0, 2, 3, 3, 1, 2] 3 0 0]),
  (1, 2, [.vertex true [0, 1, 0, 2, 3, 3, 2, 1] 3 0 0]),
  (0, 2, [.vertex true [1, 0, 0, 2, 1, 3, 3, 2] 3 0 0]),
  (3, 2, [.vertex true [1, 0, 0, 2, 2, 3, 3, 1] 3 0 0]),
  (3, 2, [.vertex true [1, 0, 0, 2, 3, 2, 3, 1] 3 0 0]),
  (1, 2, [.vertex true [1, 0, 0, 2, 3, 3, 2, 1] 3 0 0]),
  (1, 2, [.vertex true [3, 2, 1, 3, 2, 0, 0, 1] 5 0 0]),
  (3, 2, [.vertex true [3, 1, 2, 3, 2, 0, 0, 1] 5 0 0]),
  (2, 2, [.vertex true [2, 3, 1, 3, 2, 0, 0, 1] 5 0 0]),
  (2, 2, [.vertex true [2, 1, 3, 3, 2, 0, 0, 1] 5 0 0]),
  (0, -1, [.vertex true [1, 0, 0, 2, 2, 1] 5 0 1, .mass [3, 3] 0]),
  (2, -1, [.vertex true [2, 1, 3, 1, 3, 2] 5 0 1, .mass [0, 0] 0]),
  (1, -1, [.vertex true [1, 2, 3, 3, 2, 1] 5 0 1, .mass [0, 0] 0]),
  (0, -1, [.vertex true [0, 1, 0, 2, 2, 1] 5 0 1, .mass [3, 3] 0]),
  (2, -1, [.vertex true [1, 2, 3, 1, 3, 2] 5 0 1, .mass [0, 0] 0]),
  (2, -1, [.vertex true [1, 2, 3, 3, 1, 2] 5 0 1, .mass [0, 0] 0]),
  (1, -1, [.vertex true [1, 2, 3, 1, 2, 3] 5 0 1, .mass [0, 0] 0]),
  (2, -1, [.vertex true [2, 3, 1, 3, 2, 1] 5 0 1, .mass [0, 0] 0]),
  (0, -1, [.vertex true [0, 1, 0, 2, 1, 2] 5 0 1, .mass [3, 3] 0]),
  (0, -1, [.vertex true [1, 0, 0, 2, 1, 2] 5 0 1, .mass [3, 3] 0]),
  (0, -1, [.vertex true [1, 0, 0, 2, 2, 1] 3 1 0, .mass [3, 3] 0]),
  (0, -1, [.vertex true [1, 0, 0, 2, 1, 2] 3 1 0, .mass [3, 3] 0]),
  (0, 1, [.vertex true [0, 1, 1, 0] 3 1 1, .mass [2, 2] 0, .mass [3, 3] 0]),
  (0, -1, [.vertex true [0, 1, 0, 2, 2, 1] 3 1 0, .mass [3, 3] 0]),
  (0, -1, [.vertex true [0, 1, 0, 2, 1, 2] 3 1 0, .mass [3, 3] 0]),
  (0, 1, [.vertex true [0, 1, 0, 1] 3 1 1, .mass [2, 2] 0, .mass [3, 3] 0]),
  (0, -1, [.vertex true [0, 1, 1, 0] 1 1 0, .mass [2, 3, 2, 3] 0]),
  (0, -1, [.vertex true [0, 1, 0, 1] 1 1 0, .mass [2, 3, 2, 3] 0]),
  (0, 1, [.vertex true [0, 0] 1 1 1, .mass [1, 2, 1, 2] 0, .mass [3, 3] 0]),
  (0, -1, [.vertex true [0, 1, 1, 0] 1 1 0, .mass [2, 3, 3, 2] 0]),
  (0, -1, [.vertex true [0, 1, 0, 1] 1 1 0, .mass [2, 3, 3, 2] 0]),
  (0, 1, [.vertex true [0, 0] 1 1 1, .mass [1, 2, 2, 1] 0, .mass [3, 3] 0]),
  (0, 1, [.vertex true [0, 1, 1, 0] 1 1 0, .mass [2, 2] 0, .mass [3, 3] 1]),
  (0, 1, [.vertex true [0, 1, 0, 1] 1 1 0, .mass [2, 2] 0, .mass [3, 3] 1]),
  (0, -1, [.vertex true [0, 0] 1 1 1, .mass [1, 1] 0, .mass [2, 2] 1, .mass [3, 3] 0]),
  (0, 1, [.vertex true [0, 1, 1, 0] 1 2 0, .mass [2, 2] 0, .mass [3, 3] 0]),
  (0, 1, [.vertex true [0, 1, 0, 1] 1 2 0, .mass [2, 2] 0, .mass [3, 3] 0]),
  (0, -1, [.vertex true [0, 0] 1 2 1, .mass [1, 1] 0, .mass [2, 2] 0, .mass [3, 3] 0]),
  (0, -1, [.vertex true [1, 0, 0, 2, 2, 1] 1 1 0, .mass [3, 3] 0]),
  (2, -1, [.vertex true [2, 1, 3, 1, 3, 2] 1 1 0, .mass [0, 0] 0]),
  (1, -1, [.vertex true [1, 2, 3, 3, 2, 1] 1 1 0, .mass [0, 0] 0]),
  (0, -1, [.vertex true [1, 0, 0, 2, 1, 2] 1 1 0, .mass [3, 3] 0]),
  (2, -1, [.vertex true [2, 3, 1, 3, 2, 1] 1 1 0, .mass [0, 0] 0]),
  (2, -1, [.vertex true [1, 2, 3, 3, 1, 2] 1 1 0, .mass [0, 0] 0]),
  (1, -1, [.vertex true [1, 2, 3, 1, 2, 3] 1 1 0, .mass [0, 0] 0]),
  (2, -1, [.vertex true [1, 2, 3, 1, 3, 2] 1 1 0, .mass [0, 0] 0]),
  (0, -1, [.vertex true [0, 1, 0, 2, 1, 2] 1 1 0, .mass [3, 3] 0]),
  (0, -1, [.vertex true [0, 1, 0, 2, 2, 1] 1 1 0, .mass [3, 3] 0]),
  (0, -1, [.vertex true [1, 0, 0, 2, 2, 1] 3 0 1, .mass [3, 3] 0]),
  (0, -1, [.vertex true [0, 1, 0, 2, 2, 1] 3 0 1, .mass [3, 3] 0]),
  (0, 1, [.vertex true [0, 1, 1, 0] 1 1 1, .mass [2, 2] 0, .mass [3, 3] 0]),
  (0, -1, [.vertex true [1, 0, 0, 2, 1, 2] 3 0 1, .mass [3, 3] 0]),
  (0, -1, [.vertex true [0, 1, 0, 2, 1, 2] 3 0 1, .mass [3, 3] 0]),
  (0, 1, [.vertex true [0, 1, 0, 1] 1 1 1, .mass [2, 2] 0, .mass [3, 3] 0]),
  (0, -1, [.vertex true [0, 1, 1, 0] 3 0 1, .mass [2, 3, 2, 3] 0]),
  (0, -1, [.vertex true [0, 1, 0, 1] 3 0 1, .mass [2, 3, 2, 3] 0]),
  (0, 1, [.vertex true [0, 0] 1 1 1, .mass [1, 1] 0, .mass [2, 3, 2, 3] 0]),
  (0, -1, [.vertex true [0, 1, 1, 0] 3 0 1, .mass [2, 3, 3, 2] 0]),
  (0, -1, [.vertex true [0, 1, 0, 1] 3 0 1, .mass [2, 3, 3, 2] 0]),
  (0, 1, [.vertex true [0, 0] 1 1 1, .mass [1, 1] 0, .mass [2, 3, 3, 2] 0]),
  (0, 1, [.vertex true [0, 1, 1, 0] 3 0 1, .mass [2, 2] 0, .mass [3, 3] 1]),
  (0, 1, [.vertex true [0, 1, 0, 1] 3 0 1, .mass [2, 2] 0, .mass [3, 3] 1]),
  (0, -1, [.vertex true [0, 0] 1 1 1, .mass [1, 1] 0, .mass [2, 2] 0, .mass [3, 3] 1]),
  (0, 1, [.vertex true [0, 1, 1, 0] 3 0 2, .mass [2, 2] 0, .mass [3, 3] 0]),
  (0, 1, [.vertex true [0, 1, 0, 1] 3 0 2, .mass [2, 2] 0, .mass [3, 3] 0]),
  (0, -1, [.vertex true [0, 0] 1 1 2, .mass [1, 1] 0, .mass [2, 2] 0, .mass [3, 3] 0])]

/-- A part of the moves. -/
def setThreeMoves₁ : List (ℕ × List Photon × List Bool) := [
  (6, [3,2,1,0], [true]),
  (16, [3,2,1,0], [false]),
  (8, [3,1,2,0], [true]),
  (17, [3,1,2,0], [false]),
  (7, [2,3,1,0], [true]),
  (18, [2,3,1,0], [false]),
  (9, [1,3,2,0], [true]),
  (14, [1,3,2,0], [true]),
  (10, [2,1,3,0], [true]),
  (19, [2,1,3,0], [false]),
  (11, [1,2,3,0], [true]),
  (15, [1,2,3,0], [true]),
  (6, [0,1,2,3], [false]),
  (7, [0,1,2,3], [false]),
  (8, [0,1,2,3], [false]),
  (9, [0,1,2,3], [false]),
  (10, [0,1,2,3], [false]),
  (11, [0,1,2,3], [false]),
  (0, [0,1,2,3], [false]),
  (0, [3,2,1,0], [true]),
  (1, [0,1,2,3], [false]),
  (2, [0,1,2,3], [false]),
  (3, [0,1,2,3], [false]),
  (3, [3,1,2,0], [true]),
  (4, [0,1,2,3], [false]),
  (5, [0,1,2,3], [false]),
  (16, [1,0,2,3], [true]),
  (18, [1,0,2,3], [true]),
  (17, [1,0,2,3], [true]),
  (14, [1,0,2,3], [false])]

/-- A part of the moves. -/
def setThreeMoves₂ : List (ℕ × List Photon × List Bool) := [
  (19, [1,0,2,3], [true]),
  (15, [1,0,2,3], [false]),
  (2, [2,3,1,0], [true]),
  (1, [2,3,1,0], [true]),
  (12, [1,0,2,3], [false]),
  (12, [2,3,1,0], [true]),
  (5, [1,3,2,0], [true]),
  (4, [1,3,2,0], [true]),
  (13, [1,0,2,3], [false]),
  (13, [1,3,2,0], [true]),
  (65, [0,1,2,3], [false, false]),
  (68, [0,1,2,3], [false, false]),
  (71, [0,1,3,2], [false, false, false]),
  (64, [0,1,2,3], [false, false]),
  (67, [0,1,2,3], [false, false]),
  (70, [0,1,3,2], [false, false, false]),
  (26, [1,2,3,0], [false, false]),
  (24, [1,2,3,0], [false, false]),
  (27, [2,3,1,0], [false, false]),
  (21, [2,1,3,0], [false, false]),
  (25, [1,2,3,0], [false, false]),
  (22, [1,2,3,0], [false, false]),
  (62, [0,1,2,3], [false, false]),
  (28, [0,1,2,3], [false, false]),
  (59, [0,1,2,3], [false, false]),
  (23, [0,1,2,3], [false, false]),
  (61, [1,0,2,3], [false, false]),
  (29, [1,0,2,3], [false, false]),
  (58, [1,0,2,3], [false, false]),
  (20, [1,0,2,3], [false, false])]

/-- A part of the moves. -/
def setThreeMoves₃ : List (ℕ × List Photon × List Bool) := [
  (74, [0,1,2,3], [false, false, false]),
  (73, [0,1,2,3], [false, false, false]),
  (37, [0,1,2,3], [false, false]),
  (40, [0,1,2,3], [false, false]),
  (43, [0,1,3,2], [false, false, false]),
  (36, [0,1,2,3], [false, false]),
  (39, [0,1,2,3], [false, false]),
  (42, [0,1,3,2], [false, false, false]),
  (54, [1,2,3,0], [false, false]),
  (55, [1,2,3,0], [false, false]),
  (52, [2,3,1,0], [false, false]),
  (49, [2,1,3,0], [false, false]),
  (53, [1,2,3,0], [false, false]),
  (50, [1,2,3,0], [false, false]),
  (56, [0,1,2,3], [false, false]),
  (34, [0,1,2,3], [false, false]),
  (57, [0,1,2,3], [false, false]),
  (33, [0,1,2,3], [false, false]),
  (51, [1,0,2,3], [false, false]),
  (31, [1,0,2,3], [false, false]),
  (48, [1,0,2,3], [false, false]),
  (30, [1,0,2,3], [false, false]),
  (66, [0,1,2,3], [false, false, false]),
  (69, [0,1,2,3], [false, false, false]),
  (72, [0,1,3,2], [false, false, false, false]),
  (38, [0,1,2,3], [false, false, false]),
  (41, [0,1,2,3], [false, false, false]),
  (44, [0,2,1,3], [false, false, false, false]),
  (63, [0,1,2,3], [false, false, false]),
  (35, [0,1,2,3], [false, false, false])]

/-- A part of the moves. -/
def setThreeMoves₄ : List (ℕ × List Photon × List Bool) := [
  (60, [0,1,2,3], [false, false, false]),
  (32, [0,1,2,3], [false, false, false]),
  (75, [0,1,2,3], [false, false, false, false]),
  (46, [0,1,2,3], [false, false, false]),
  (45, [0,1,2,3], [false, false, false]),
  (47, [0,1,2,3], [false, false, false, false])]

/-- The moves of the terms of set 3: number of the target, names of the letters, mirror images of
the
factors. -/
def setThreeMoves : List (ℕ × List Photon × List Bool) := setThreeMoves₁ ++ setThreeMoves₂ ++
    setThreeMoves₃ ++ setThreeMoves₄

/-- The moves pass their test. -/
theorem setThreeMoves_mergesB :
    mergesB (integerTerms 2) (setThreeTerms.map Prod.snd) setThreeMoves = true := by decide +kernel

/-- The terms fit their hosts. -/
theorem setThreeTerms_fitsHostB : (setThreeTerms.all fun κ => fitsHostB (hostPhotonBits κ.1) κ.2) =
    true := by decide +kernel

/-- **The 76 terms stand for set 3.** -/
theorem setThreeTerms_representSet : RepresentsSet 2 setThreeTerms :=
    RepresentsSet.of_tests setThreeMoves_mergesB setThreeTerms_fitsHostB

end

end QED.FourLoop.GroupV.Word

end
