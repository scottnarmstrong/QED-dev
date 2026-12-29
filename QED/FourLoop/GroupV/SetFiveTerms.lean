/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SetTerms

/-!
# The terms of set 5

Three photons cross the external vertex, and one photon lies on one side of it.

Set 5 is a sum of 150 terms: 54 words of its diagrams with their weights (a word and its mirror
image are counted together), and 96 words of the counterterm products. `setFiveMoves` sends the
210 terms of `termsOfSet 4` to them.
-/

@[expose] public section

open QED QED.FourLoop QED.DimReg
open scoped Classical

namespace QED.FourLoop.GroupV.Word

noncomputable section

/-- A part of the terms. -/
def setFiveTerms₁ : List (Fin 17 × ReadingTerm) := [
  (1, 2, [.vertex true [0, 1, 0, 2, 3, 1, 2, 3] 5 0 0]),
  (2, 2, [.vertex true [0, 1, 0, 2, 3, 1, 3, 2] 5 0 0]),
  (3, 2, [.vertex true [0, 1, 0, 2, 3, 2, 1, 3] 5 0 0]),
  (3, 2, [.vertex true [0, 1, 0, 2, 3, 2, 3, 1] 5 0 0]),
  (2, 2, [.vertex true [0, 1, 0, 2, 3, 3, 1, 2] 5 0 0]),
  (1, 2, [.vertex true [0, 1, 0, 2, 3, 3, 2, 1] 5 0 0]),
  (3, 2, [.vertex true [1, 0, 0, 2, 3, 2, 3, 1] 5 0 0]),
  (1, 2, [.vertex true [1, 0, 0, 2, 3, 3, 2, 1] 5 0 0]),
  (1, 2, [.vertex true [3, 2, 1, 3, 2, 0, 0, 1] 3 0 0]),
  (3, 2, [.vertex true [3, 1, 2, 3, 2, 0, 0, 1] 3 0 0]),
  (4, 2, [.vertex true [0, 1, 2, 0, 3, 1, 2, 3] 3 0 0]),
  (5, 2, [.vertex true [0, 1, 2, 0, 3, 1, 3, 2] 3 0 0]),
  (5, 2, [.vertex true [0, 1, 2, 0, 3, 1, 3, 2] 5 0 0]),
  (6, 2, [.vertex true [0, 1, 2, 0, 3, 2, 1, 3] 3 0 0]),
  (7, 2, [.vertex true [0, 1, 2, 0, 3, 2, 3, 1] 3 0 0]),
  (7, 2, [.vertex true [0, 1, 2, 0, 3, 2, 3, 1] 5 0 0]),
  (5, 2, [.vertex true [0, 1, 2, 0, 3, 3, 1, 2] 3 0 0]),
  (5, 2, [.vertex true [0, 1, 2, 0, 3, 3, 1, 2] 5 0 0]),
  (7, 2, [.vertex true [0, 1, 2, 0, 3, 3, 2, 1] 3 0 0]),
  (7, 2, [.vertex true [0, 1, 2, 0, 3, 3, 2, 1] 5 0 0]),
  (2, 2, [.vertex true [2, 3, 1, 3, 2, 0, 0, 1] 3 0 0]),
  (14, 2, [.vertex true [0, 1, 2, 1, 3, 0, 3, 2] 3 0 0]),
  (7, 2, [.vertex true [1, 0, 2, 0, 3, 2, 3, 1] 3 0 0]),
  (5, 2, [.vertex true [2, 3, 1, 3, 0, 0, 1, 2] 3 0 0]),
  (5, 2, [.vertex true [2, 3, 1, 3, 0, 0, 1, 2] 5 0 0]),
  (2, 2, [.vertex true [2, 1, 3, 3, 2, 0, 0, 1] 3 0 0]),
  (14, 2, [.vertex true [0, 2, 1, 1, 3, 0, 3, 2] 3 0 0]),
  (14, 2, [.vertex true [0, 2, 1, 1, 3, 0, 3, 2] 5 0 0]),
  (14, 2, [.vertex true [0, 2, 1, 1, 3, 3, 0, 2] 3 0 0]),
  (5, 2, [.vertex true [2, 1, 0, 0, 3, 3, 1, 2] 3 0 0])]

/-- A part of the terms. -/
def setFiveTerms₂ : List (Fin 17 × ReadingTerm) := [
  (8, 2, [.vertex true [0, 1, 2, 3, 0, 1, 2, 3] 3 0 0]),
  (9, 2, [.vertex true [0, 1, 2, 3, 0, 1, 3, 2] 3 0 0]),
  (9, 2, [.vertex true [0, 1, 2, 3, 0, 1, 3, 2] 5 0 0]),
  (10, 2, [.vertex true [0, 1, 2, 3, 0, 2, 1, 3] 3 0 0]),
  (12, 2, [.vertex true [0, 1, 2, 3, 0, 2, 3, 1] 3 0 0]),
  (12, 2, [.vertex true [0, 1, 2, 3, 0, 2, 3, 1] 5 0 0]),
  (11, 2, [.vertex true [0, 1, 2, 3, 0, 3, 1, 2] 3 0 0]),
  (11, 2, [.vertex true [0, 1, 2, 3, 0, 3, 1, 2] 5 0 0]),
  (13, 2, [.vertex true [0, 1, 2, 3, 0, 3, 2, 1] 3 0 0]),
  (13, 2, [.vertex true [0, 1, 2, 3, 0, 3, 2, 1] 5 0 0]),
  (15, 2, [.vertex true [0, 1, 2, 3, 1, 0, 3, 2] 3 0 0]),
  (12, 2, [.vertex true [1, 0, 2, 3, 0, 2, 3, 1] 3 0 0]),
  (13, 2, [.vertex true [1, 0, 2, 3, 0, 3, 2, 1] 3 0 0]),
  (13, 2, [.vertex true [1, 0, 2, 3, 0, 3, 2, 1] 5 0 0]),
  (16, 2, [.vertex true [0, 1, 2, 3, 2, 0, 3, 1] 3 0 0]),
  (16, 2, [.vertex true [0, 1, 2, 3, 2, 0, 3, 1] 5 0 0]),
  (16, 2, [.vertex true [0, 1, 2, 3, 2, 3, 0, 1] 3 0 0]),
  (11, 2, [.vertex true [2, 1, 0, 3, 0, 3, 1, 2] 3 0 0]),
  (11, 2, [.vertex true [0, 1, 2, 3, 3, 0, 1, 2] 3 0 0]),
  (13, 2, [.vertex true [0, 1, 2, 3, 3, 0, 2, 1] 3 0 0]),
  (13, 2, [.vertex true [0, 1, 2, 3, 3, 0, 2, 1] 5 0 0]),
  (13, 2, [.vertex true [1, 0, 2, 3, 3, 0, 2, 1] 3 0 0]),
  (12, 2, [.vertex true [0, 1, 2, 3, 3, 2, 0, 1] 3 0 0]),
  (8, 2, [.vertex true [0, 1, 2, 3, 3, 2, 1, 0] 3 0 0]),
  (2, -1, [.vertex false [1, 2, 3, 3, 1, 2] 4 0 0, .vertex true [0, 0] 1 0 0]),
  (1, -1, [.vertex false [1, 2, 3, 3, 2, 1] 4 0 0, .vertex true [0, 0] 1 0 0]),
  (2, -1, [.vertex false [2, 3, 1, 3, 2, 1] 4 0 0, .vertex true [0, 0] 1 0 0]),
  (2, -1, [.vertex false [2, 1, 3, 1, 3, 2] 4 0 0, .vertex true [0, 0] 1 0 0]),
  (0, -1, [.vertex false [1, 0, 0, 2, 1, 2] 4 0 0, .vertex true [3, 3] 1 0 0]),
  (0, -1, [.vertex false [1, 0, 0, 2, 2, 1] 4 0 0, .vertex true [3, 3] 1 0 0])]

/-- A part of the terms. -/
def setFiveTerms₃ : List (Fin 17 × ReadingTerm) := [
  (1, -1, [.vertex false [1, 2, 3, 1, 2, 3] 4 0 0, .vertex true [0, 0] 1 0 0]),
  (2, -1, [.vertex false [1, 2, 3, 1, 3, 2] 4 0 0, .vertex true [0, 0] 1 0 0]),
  (0, -1, [.vertex false [0, 1, 0, 2, 1, 2] 4 0 0, .vertex true [3, 3] 1 0 0]),
  (0, -1, [.vertex false [0, 1, 0, 2, 2, 1] 4 0 0, .vertex true [3, 3] 1 0 0]),
  (0, 1, [.vertex false [0, 1, 0, 1] 2 1 0, .vertex true [2, 2] 1 0 0, .mass [3, 3] 0]),
  (0, 1, [.vertex false [0, 1, 1, 0] 2 1 0, .vertex true [2, 2] 1 0 0, .mass [3, 3] 0]),
  (0, 2, [.vertex false [0, 0] 1 0 0, .vertex false [1, 2, 2, 1] 3 0 0, .vertex true [3, 3] 1 0 0]),
  (0, 2, [.vertex false [0, 0] 1 0 0, .vertex false [1, 2, 1, 2] 3 0 0, .vertex true [3, 3] 1 0 0]),
  (0, -2, [.vertex false [0, 0] 1 0 0, .vertex false [1, 1] 1 1 0, .vertex true [2, 2] 1 0 0,
    .mass [3, 3] 0]),
  (0, -1, [.vertex false [0, 1, 1, 0] 3 0 0, .vertex true [2, 3, 2, 3] 2 0 0]),
  (0, -1, [.vertex false [0, 1, 0, 1] 3 0 0, .vertex true [2, 3, 2, 3] 2 0 0]),
  (0, 1, [.vertex false [0, 0] 1 1 0, .vertex true [1, 2, 1, 2] 2 0 0, .mass [3, 3] 0]),
  (0, -1, [.vertex false [0, 1, 1, 0] 3 0 0, .vertex true [2, 3, 3, 2] 2 0 0]),
  (0, -1, [.vertex false [0, 1, 0, 1] 3 0 0, .vertex true [2, 3, 3, 2] 2 0 0]),
  (0, 1, [.vertex false [0, 0] 1 1 0, .vertex true [1, 2, 2, 1] 2 0 0, .mass [3, 3] 0]),
  (0, -1, [.vertex false [0, 1, 0, 1] 2 0 0, .vertex true [2, 3, 3, 2] 3 0 0]),
  (0, -1, [.vertex false [0, 1, 1, 0] 2 0 0, .vertex true [2, 3, 3, 2] 3 0 0]),
  (0, 1, [.vertex false [0, 0] 1 0 0, .vertex false [1, 1] 1 0 0, .vertex true [2, 3, 3, 2] 3 0 0]),
  (0, -1, [.vertex false [0, 1, 0, 1] 2 0 0, .vertex true [2, 3, 2, 3] 3 0 0]),
  (0, -1, [.vertex false [0, 1, 1, 0] 2 0 0, .vertex true [2, 3, 2, 3] 3 0 0]),
  (0, 1, [.vertex false [0, 0] 1 0 0, .vertex false [1, 1] 1 0 0, .vertex true [2, 3, 2, 3] 3 0 0]),
  (0, 1, [.vertex false [0, 1, 0, 1] 2 0 0, .vertex true [2, 2] 1 1 0, .mass [3, 3] 0]),
  (0, 1, [.vertex false [0, 1, 1, 0] 2 0 0, .vertex true [2, 2] 1 1 0, .mass [3, 3] 0]),
  (0, -1, [.vertex false [0, 0] 1 0 0, .vertex false [1, 1] 1 0 0, .vertex true [2, 2] 1 1 0,
    .mass [3, 3] 0]),
  (2, -1, [.vertex false [0, 0] 1 0 0, .vertex true [1, 2, 3, 3, 1, 2] 4 0 0]),
  (1, -1, [.vertex false [0, 0] 1 0 0, .vertex true [1, 2, 3, 3, 2, 1] 4 0 0]),
  (2, -1, [.vertex false [0, 0] 1 0 0, .vertex true [2, 3, 1, 3, 2, 1] 4 0 0]),
  (2, -1, [.vertex false [0, 0] 1 0 0, .vertex true [2, 1, 3, 1, 3, 2] 4 0 0]),
  (0, -1, [.vertex false [0, 0] 1 0 0, .vertex true [2, 1, 1, 3, 2, 3] 4 0 0]),
  (0, -1, [.vertex false [0, 0] 1 0 0, .vertex true [2, 1, 1, 3, 3, 2] 4 0 0])]

/-- A part of the terms. -/
def setFiveTerms₄ : List (Fin 17 × ReadingTerm) := [
  (1, -1, [.vertex false [0, 0] 1 0 0, .vertex true [1, 2, 3, 1, 2, 3] 4 0 0]),
  (2, -1, [.vertex false [0, 0] 1 0 0, .vertex true [1, 2, 3, 1, 3, 2] 4 0 0]),
  (0, -1, [.vertex false [0, 0] 1 0 0, .vertex true [1, 2, 1, 3, 2, 3] 4 0 0]),
  (0, -1, [.vertex false [0, 0] 1 0 0, .vertex true [1, 2, 1, 3, 3, 2] 4 0 0]),
  (0, 1, [.vertex false [0, 0] 1 0 0, .vertex true [1, 2, 1, 2] 2 1 0, .mass [3, 3] 0]),
  (0, 1, [.vertex false [0, 0] 1 0 0, .vertex true [1, 2, 2, 1] 2 1 0, .mass [3, 3] 0]),
  (1, -1, [.vertex true [1, 2, 3, 1, 2, 3] 3 1 0, .mass [0, 0] 0]),
  (2, -1, [.vertex true [1, 2, 3, 1, 3, 2] 3 1 0, .mass [0, 0] 0]),
  (2, -1, [.vertex true [2, 3, 1, 3, 2, 1] 3 1 0, .mass [0, 0] 0]),
  (2, -1, [.vertex true [2, 1, 3, 1, 3, 2] 3 1 0, .mass [0, 0] 0]),
  (2, -1, [.vertex true [1, 2, 3, 3, 1, 2] 3 1 0, .mass [0, 0] 0]),
  (1, -1, [.vertex true [1, 2, 3, 3, 2, 1] 3 1 0, .mass [0, 0] 0]),
  (1, -1, [.vertex false [1, 2, 3, 1, 2, 3] 2 0 0, .vertex true [0, 0] 1 0 0]),
  (2, -1, [.vertex false [1, 2, 3, 1, 3, 2] 2 0 0, .vertex true [0, 0] 1 0 0]),
  (2, -1, [.vertex false [2, 3, 1, 3, 2, 1] 2 0 0, .vertex true [0, 0] 1 0 0]),
  (2, -1, [.vertex false [2, 1, 3, 1, 3, 2] 2 0 0, .vertex true [0, 0] 1 0 0]),
  (2, -1, [.vertex false [1, 2, 3, 3, 1, 2] 2 0 0, .vertex true [0, 0] 1 0 0]),
  (1, -1, [.vertex false [1, 2, 3, 3, 2, 1] 2 0 0, .vertex true [0, 0] 1 0 0]),
  (0, -1, [.vertex false [0, 1, 0, 2, 1, 2] 2 0 0, .vertex true [3, 3] 1 0 0]),
  (0, -1, [.vertex false [0, 1, 0, 2, 2, 1] 2 0 0, .vertex true [3, 3] 1 0 0]),
  (0, -1, [.vertex false [1, 0, 0, 2, 1, 2] 2 0 0, .vertex true [3, 3] 1 0 0]),
  (0, -1, [.vertex false [1, 0, 0, 2, 2, 1] 2 0 0, .vertex true [3, 3] 1 0 0]),
  (0, 1, [.vertex false [0, 1, 0, 1] 2 0 1, .vertex true [2, 2] 1 0 0, .mass [3, 3] 0]),
  (0, 1, [.vertex false [0, 1, 1, 0] 2 0 1, .vertex true [2, 2] 1 0 0, .mass [3, 3] 0]),
  (0, 2, [.vertex false [0, 0] 1 0 0, .vertex false [1, 2, 1, 2] 1 0 0, .vertex true [3, 3] 1 0 0]),
  (0, 2, [.vertex false [0, 0] 1 0 0, .vertex false [1, 2, 2, 1] 1 0 0, .vertex true [3, 3] 1 0 0]),
  (0, -2, [.vertex false [0, 0] 1 0 0, .vertex false [1, 1] 1 0 1, .vertex true [2, 2] 1 0 0,
    .mass [3, 3] 0]),
  (0, -1, [.vertex false [0, 1, 0, 1] 1 0 0, .vertex true [2, 3, 2, 3] 2 0 0]),
  (0, -1, [.vertex false [0, 1, 1, 0] 1 0 0, .vertex true [2, 3, 2, 3] 2 0 0]),
  (0, 1, [.vertex false [0, 0] 1 0 1, .vertex true [1, 2, 1, 2] 2 0 0, .mass [3, 3] 0])]

/-- A part of the terms. -/
def setFiveTerms₅ : List (Fin 17 × ReadingTerm) := [
  (0, -1, [.vertex false [0, 1, 0, 1] 1 0 0, .vertex true [2, 3, 3, 2] 2 0 0]),
  (0, -1, [.vertex false [0, 1, 1, 0] 1 0 0, .vertex true [2, 3, 3, 2] 2 0 0]),
  (0, 1, [.vertex false [0, 0] 1 0 1, .vertex true [1, 2, 2, 1] 2 0 0, .mass [3, 3] 0]),
  (0, -1, [.vertex false [0, 1, 0, 1] 2 0 0, .vertex true [2, 3, 2, 3] 1 0 0]),
  (0, -1, [.vertex false [0, 1, 1, 0] 2 0 0, .vertex true [2, 3, 2, 3] 1 0 0]),
  (0, 1, [.vertex false [0, 0] 1 0 0, .vertex false [1, 1] 1 0 0, .vertex true [2, 3, 2, 3] 1 0 0]),
  (0, -1, [.vertex false [0, 1, 0, 1] 2 0 0, .vertex true [2, 3, 3, 2] 1 0 0]),
  (0, -1, [.vertex false [0, 1, 1, 0] 2 0 0, .vertex true [2, 3, 3, 2] 1 0 0]),
  (0, 1, [.vertex false [0, 0] 1 0 0, .vertex false [1, 1] 1 0 0, .vertex true [2, 3, 3, 2] 1 0 0]),
  (0, 1, [.vertex false [0, 1, 0, 1] 2 0 0, .vertex true [2, 2] 1 0 1, .mass [3, 3] 0]),
  (0, 1, [.vertex false [0, 1, 1, 0] 2 0 0, .vertex true [2, 2] 1 0 1, .mass [3, 3] 0]),
  (0, -1, [.vertex false [0, 0] 1 0 0, .vertex false [1, 1] 1 0 0, .vertex true [2, 2] 1 0 1,
    .mass [3, 3] 0]),
  (1, -1, [.vertex false [0, 0] 1 0 0, .vertex true [1, 2, 3, 1, 2, 3] 2 0 0]),
  (2, -1, [.vertex false [0, 0] 1 0 0, .vertex true [1, 2, 3, 1, 3, 2] 2 0 0]),
  (2, -1, [.vertex false [0, 0] 1 0 0, .vertex true [2, 3, 1, 3, 2, 1] 2 0 0]),
  (2, -1, [.vertex false [0, 0] 1 0 0, .vertex true [2, 1, 3, 1, 3, 2] 2 0 0]),
  (2, -1, [.vertex false [0, 0] 1 0 0, .vertex true [1, 2, 3, 3, 1, 2] 2 0 0]),
  (1, -1, [.vertex false [0, 0] 1 0 0, .vertex true [1, 2, 3, 3, 2, 1] 2 0 0]),
  (0, -1, [.vertex false [0, 0] 1 0 0, .vertex true [1, 2, 1, 3, 2, 3] 2 0 0]),
  (0, -1, [.vertex false [0, 0] 1 0 0, .vertex true [1, 2, 1, 3, 3, 2] 2 0 0]),
  (0, -1, [.vertex false [0, 0] 1 0 0, .vertex true [2, 1, 1, 3, 2, 3] 2 0 0]),
  (0, -1, [.vertex false [0, 0] 1 0 0, .vertex true [2, 1, 1, 3, 3, 2] 2 0 0]),
  (0, 1, [.vertex false [0, 0] 1 0 0, .vertex true [1, 2, 1, 2] 2 0 1, .mass [3, 3] 0]),
  (0, 1, [.vertex false [0, 0] 1 0 0, .vertex true [1, 2, 2, 1] 2 0 1, .mass [3, 3] 0]),
  (1, -1, [.vertex true [1, 2, 3, 1, 2, 3] 3 0 1, .mass [0, 0] 0]),
  (2, -1, [.vertex true [1, 2, 3, 1, 3, 2] 3 0 1, .mass [0, 0] 0]),
  (2, -1, [.vertex true [2, 3, 1, 3, 2, 1] 3 0 1, .mass [0, 0] 0]),
  (2, -1, [.vertex true [2, 1, 3, 1, 3, 2] 3 0 1, .mass [0, 0] 0]),
  (2, -1, [.vertex true [1, 2, 3, 3, 1, 2] 3 0 1, .mass [0, 0] 0]),
  (1, -1, [.vertex true [1, 2, 3, 3, 2, 1] 3 0 1, .mass [0, 0] 0])]

/-- **The terms of set 5.** -/
def setFiveTerms : List (Fin 17 × ReadingTerm) := setFiveTerms₁ ++ setFiveTerms₂ ++ setFiveTerms₃ ++
  setFiveTerms₄ ++ setFiveTerms₅

/-- A part of the moves. -/
def setFiveMoves₁ : List (ℕ × List Photon × List Bool) := [
  (102, [0, 1, 2, 3], [false, false]),
  (60, [0, 1, 2, 3], [false, false]),
  (103, [0, 1, 2, 3], [false, false]),
  (61, [0, 1, 2, 3], [false, false]),
  (104, [0, 2, 3, 1], [false, false]),
  (56, [0, 2, 3, 1], [false, false]),
  (105, [0, 2, 1, 3], [false, false]),
  (57, [0, 2, 1, 3], [false, false]),
  (106, [0, 1, 2, 3], [false, false]),
  (54, [0, 1, 2, 3], [false, false]),
  (107, [0, 1, 2, 3], [false, false]),
  (55, [0, 1, 2, 3], [false, false]),
  (108, [3, 0, 1, 2], [false, false]),
  (62, [3, 0, 1, 2], [false, false]),
  (109, [3, 0, 1, 2], [false, false]),
  (63, [3, 0, 1, 2], [false, false]),
  (110, [3, 1, 0, 2], [false, false]),
  (58, [3, 1, 0, 2], [false, false]),
  (111, [3, 1, 0, 2], [false, false]),
  (59, [3, 1, 0, 2], [false, false]),
  (112, [2, 0, 1, 3], [false, false, false]),
  (113, [2, 0, 1, 3], [false, false, false]),
  (64, [2, 0, 1, 3], [false, false, false]),
  (65, [2, 0, 1, 3], [false, false, false]),
  (114, [3, 0, 1, 2], [false, false, false]),
  (67, [3, 0, 1, 2], [false, false, false]),
  (115, [3, 0, 1, 2], [false, false, false]),
  (66, [3, 0, 1, 2], [false, false, false]),
  (116, [2, 0, 1, 3], [false, false, false, false]),
  (68, [2, 0, 1, 3], [false, false, false, false])]

/-- A part of the moves. -/
def setFiveMoves₂ : List (ℕ × List Photon × List Bool) := [
  (114, [3, 1, 2, 0], [false, false, false]),
  (67, [3, 1, 2, 0], [false, false, false]),
  (115, [3, 1, 2, 0], [false, false, false]),
  (66, [3, 1, 2, 0], [false, false, false]),
  (116, [2, 1, 3, 0], [false, false, false, false]),
  (68, [2, 1, 3, 0], [false, false, false, false]),
  (123, [2, 3, 0, 1], [false, false]),
  (124, [2, 3, 0, 1], [false, false]),
  (125, [2, 3, 0, 1], [false, false, false]),
  (117, [2, 3, 0, 1], [false, false]),
  (70, [2, 3, 0, 1], [false, false]),
  (118, [2, 3, 0, 1], [false, false]),
  (69, [2, 3, 0, 1], [false, false]),
  (119, [1, 2, 0, 3], [false, false, false]),
  (71, [1, 2, 0, 3], [false, false, false]),
  (78, [2, 3, 0, 1], [false, false]),
  (79, [2, 3, 0, 1], [false, false]),
  (80, [2, 3, 0, 1], [false, false, false]),
  (126, [2, 3, 0, 1], [false, false]),
  (127, [2, 3, 0, 1], [false, false]),
  (128, [2, 3, 0, 1], [false, false, false]),
  (120, [2, 3, 0, 1], [false, false]),
  (73, [2, 3, 0, 1], [false, false]),
  (121, [2, 3, 0, 1], [false, false]),
  (72, [2, 3, 0, 1], [false, false]),
  (122, [1, 2, 0, 3], [false, false, false]),
  (74, [1, 2, 0, 3], [false, false, false]),
  (75, [2, 3, 0, 1], [false, false]),
  (76, [2, 3, 0, 1], [false, false]),
  (77, [2, 3, 0, 1], [false, false, false])]

/-- A part of the moves. -/
def setFiveMoves₃ : List (ℕ × List Photon × List Bool) := [
  (129, [2, 3, 0, 1], [false, false, false]),
  (130, [2, 3, 0, 1], [false, false, false]),
  (131, [2, 3, 0, 1], [false, false, false, false]),
  (81, [2, 3, 0, 1], [false, false, false]),
  (82, [2, 3, 0, 1], [false, false, false]),
  (83, [2, 3, 0, 1], [false, false, false, false]),
  (132, [1, 2, 3, 0], [false, false]),
  (90, [1, 2, 3, 0], [false, false]),
  (133, [1, 2, 3, 0], [false, false]),
  (91, [1, 2, 3, 0], [false, false]),
  (134, [2, 3, 1, 0], [false, false]),
  (86, [2, 3, 1, 0], [false, false]),
  (135, [2, 1, 3, 0], [false, false]),
  (87, [2, 1, 3, 0], [false, false]),
  (136, [1, 2, 3, 0], [false, false]),
  (84, [1, 2, 3, 0], [false, false]),
  (137, [1, 2, 3, 0], [false, false]),
  (85, [1, 2, 3, 0], [false, false]),
  (138, [1, 2, 3, 0], [false, false]),
  (92, [1, 2, 3, 0], [false, false]),
  (139, [1, 2, 3, 0], [false, false]),
  (93, [1, 2, 3, 0], [false, false]),
  (140, [2, 1, 3, 0], [false, false]),
  (88, [2, 1, 3, 0], [false, false]),
  (141, [2, 1, 3, 0], [false, false]),
  (89, [2, 1, 3, 0], [false, false]),
  (142, [1, 2, 3, 0], [false, false, false]),
  (143, [1, 2, 3, 0], [false, false, false]),
  (94, [1, 2, 3, 0], [false, false, false]),
  (95, [1, 2, 3, 0], [false, false, false])]

/-- A part of the moves. -/
def setFiveMoves₄ : List (ℕ × List Photon × List Bool) := [
  (30, [0, 1, 2, 3], [false]),
  (30, [3, 2, 1, 0], [true]),
  (31, [0, 1, 2, 3], [false]),
  (32, [0, 1, 2, 3], [false]),
  (33, [0, 1, 2, 3], [false]),
  (33, [3, 1, 2, 0], [true]),
  (34, [0, 1, 2, 3], [false]),
  (35, [0, 1, 2, 3], [false]),
  (36, [0, 1, 2, 3], [false]),
  (37, [0, 1, 2, 3], [false]),
  (38, [0, 1, 2, 3], [false]),
  (39, [0, 1, 2, 3], [false]),
  (32, [2, 3, 1, 0], [true]),
  (31, [2, 3, 1, 0], [true]),
  (40, [0, 1, 2, 3], [false]),
  (40, [2, 3, 0, 1], [true]),
  (35, [1, 3, 2, 0], [true]),
  (34, [1, 3, 2, 0], [true]),
  (41, [1, 0, 2, 3], [false]),
  (41, [1, 3, 2, 0], [true]),
  (45, [1, 3, 0, 2], [true]),
  (44, [1, 3, 0, 2], [true]),
  (42, [1, 0, 2, 3], [false]),
  (43, [1, 0, 2, 3], [false]),
  (37, [2, 1, 3, 0], [true]),
  (36, [2, 1, 3, 0], [true]),
  (44, [0, 1, 2, 3], [false]),
  (45, [0, 1, 2, 3], [false]),
  (39, [1, 2, 3, 0], [true]),
  (38, [1, 2, 3, 0], [true])]

/-- A part of the moves. -/
def setFiveMoves₅ : List (ℕ × List Photon × List Bool) := [
  (43, [1, 2, 3, 0], [true]),
  (42, [1, 2, 3, 0], [true]),
  (46, [0, 1, 2, 3], [false]),
  (46, [1, 0, 3, 2], [true]),
  (47, [2, 1, 0, 3], [false]),
  (47, [2, 1, 3, 0], [true]),
  (48, [0, 1, 2, 3], [false]),
  (48, [2, 1, 0, 3], [true]),
  (49, [0, 1, 2, 3], [false]),
  (50, [0, 1, 2, 3], [false]),
  (50, [1, 2, 0, 3], [true]),
  (49, [1, 2, 0, 3], [true]),
  (51, [1, 0, 2, 3], [false]),
  (51, [1, 2, 0, 3], [true]),
  (52, [0, 1, 2, 3], [false]),
  (52, [1, 0, 2, 3], [true]),
  (53, [0, 1, 2, 3], [false]),
  (53, [0, 1, 2, 3], [true]),
  (10, [0, 1, 2, 3], [false]),
  (10, [3, 2, 1, 0], [true]),
  (11, [0, 1, 2, 3], [false]),
  (12, [0, 1, 2, 3], [false]),
  (13, [0, 1, 2, 3], [false]),
  (13, [3, 1, 2, 0], [true]),
  (14, [0, 1, 2, 3], [false]),
  (15, [0, 1, 2, 3], [false]),
  (16, [0, 1, 2, 3], [false]),
  (17, [0, 1, 2, 3], [false]),
  (18, [0, 1, 2, 3], [false]),
  (19, [0, 1, 2, 3], [false])]

/-- A part of the moves. -/
def setFiveMoves₆ : List (ℕ × List Photon × List Bool) := [
  (0, [3, 2, 1, 0], [true]),
  (8, [3, 2, 1, 0], [false]),
  (2, [3, 1, 2, 0], [true]),
  (9, [3, 1, 2, 0], [false]),
  (12, [2, 3, 1, 0], [true]),
  (11, [2, 3, 1, 0], [true]),
  (21, [0, 1, 2, 3], [false]),
  (21, [2, 3, 0, 1], [true]),
  (15, [1, 3, 2, 0], [true]),
  (14, [1, 3, 2, 0], [true]),
  (22, [1, 0, 2, 3], [false]),
  (22, [1, 3, 2, 0], [true]),
  (27, [2, 3, 0, 1], [true]),
  (26, [2, 3, 0, 1], [true]),
  (23, [2, 3, 1, 0], [false]),
  (24, [2, 3, 1, 0], [false]),
  (1, [2, 3, 1, 0], [true]),
  (20, [2, 3, 1, 0], [false]),
  (3, [1, 3, 2, 0], [true]),
  (6, [1, 3, 2, 0], [true]),
  (17, [2, 1, 3, 0], [true]),
  (16, [2, 1, 3, 0], [true]),
  (26, [0, 2, 1, 3], [false]),
  (27, [0, 2, 1, 3], [false]),
  (19, [1, 2, 3, 0], [true]),
  (18, [1, 2, 3, 0], [true]),
  (24, [2, 1, 0, 3], [true]),
  (23, [2, 1, 0, 3], [true]),
  (28, [0, 2, 1, 3], [false]),
  (28, [2, 0, 3, 1], [true])]

/-- A part of the moves. -/
def setFiveMoves₇ : List (ℕ × List Photon × List Bool) := [
  (29, [2, 1, 0, 3], [false]),
  (29, [2, 1, 3, 0], [true]),
  (4, [2, 1, 3, 0], [true]),
  (25, [2, 1, 3, 0], [false]),
  (5, [1, 2, 3, 0], [true]),
  (7, [1, 2, 3, 0], [true]),
  (0, [0, 1, 2, 3], [false]),
  (1, [0, 1, 2, 3], [false]),
  (2, [0, 1, 2, 3], [false]),
  (3, [0, 1, 2, 3], [false]),
  (4, [0, 1, 2, 3], [false]),
  (5, [0, 1, 2, 3], [false]),
  (8, [1, 0, 2, 3], [true]),
  (20, [1, 0, 2, 3], [true]),
  (9, [1, 0, 2, 3], [true]),
  (6, [1, 0, 2, 3], [false]),
  (25, [1, 0, 2, 3], [true]),
  (7, [1, 0, 2, 3], [false]),
  (144, [1, 2, 3, 0], [false, false]),
  (145, [1, 2, 3, 0], [false, false]),
  (146, [2, 3, 1, 0], [false, false]),
  (147, [2, 1, 3, 0], [false, false]),
  (148, [1, 2, 3, 0], [false, false]),
  (149, [1, 2, 3, 0], [false, false]),
  (96, [1, 2, 3, 0], [false, false]),
  (97, [1, 2, 3, 0], [false, false]),
  (98, [2, 3, 1, 0], [false, false]),
  (99, [2, 1, 3, 0], [false, false]),
  (100, [1, 2, 3, 0], [false, false]),
  (101, [1, 2, 3, 0], [false, false])]

/-- The moves of the terms of set 5: number of the target, names of the letters, mirror images of
the factors. -/
def setFiveMoves : List (ℕ × List Photon × List Bool) := setFiveMoves₁ ++ setFiveMoves₂ ++
  setFiveMoves₃ ++ setFiveMoves₄ ++ setFiveMoves₅ ++ setFiveMoves₆ ++ setFiveMoves₇

/-- The moves pass their test. -/
theorem setFiveMoves_mergesB :
    mergesB (integerTerms 4) (setFiveTerms.map Prod.snd) setFiveMoves = true := by decide +kernel

/-- The terms fit their hosts. -/
theorem setFiveTerms_fitsHostB :
    (setFiveTerms.all fun κ => fitsHostB (hostPhotonBits κ.1) κ.2) = true := by decide +kernel

/-- **The 150 terms stand for set 5.** -/
theorem setFiveTerms_representSet : RepresentsSet 4 setFiveTerms :=
  RepresentsSet.of_tests setFiveMoves_mergesB setFiveTerms_fitsHostB

end

end QED.FourLoop.GroupV.Word
