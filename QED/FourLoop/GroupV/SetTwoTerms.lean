/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SetTerms

/-!
# The terms of set 2

Two photons cross the external vertex, and two photons lie on one side of it.

Set 2 is a sum of 192 terms: 74 words of its diagrams with their weights (a word and its mirror
image are counted together), and 118 words of the counterterm products. `setTwoMoves` sends the
266 terms of `termsOfSet 1` to them.
-/

@[expose] public section

open QED QED.FourLoop QED.DimReg
open scoped Classical

namespace QED.FourLoop.GroupV.Word

noncomputable section

/-- A part of the terms. -/
def setTwoTerms₁ : List (Fin 17 × ReadingTerm) := [
  (0, 2, [.vertex true [0, 1, 0, 2, 1, 3, 2, 3] 2 0 0]),
  (0, 2, [.vertex true [0, 1, 0, 2, 1, 3, 3, 2] 2 0 0]),
  (0, 2, [.vertex true [0, 1, 0, 2, 1, 3, 3, 2] 6 0 0]),
  (3, 2, [.vertex true [0, 1, 0, 2, 2, 3, 1, 3] 2 0 0]),
  (3, 2, [.vertex true [0, 1, 0, 2, 2, 3, 3, 1] 2 0 0]),
  (3, 2, [.vertex true [0, 1, 0, 2, 2, 3, 3, 1] 6 0 0]),
  (1, 2, [.vertex true [0, 1, 0, 2, 3, 1, 2, 3] 2 0 0]),
  (1, 2, [.vertex true [0, 1, 0, 2, 3, 1, 2, 3] 6 0 0]),
  (2, 2, [.vertex true [0, 1, 0, 2, 3, 1, 3, 2] 2 0 0]),
  (2, 2, [.vertex true [0, 1, 0, 2, 3, 1, 3, 2] 6 0 0]),
  (3, 2, [.vertex true [0, 1, 0, 2, 3, 2, 1, 3] 2 0 0]),
  (3, 2, [.vertex true [0, 1, 0, 2, 3, 2, 1, 3] 6 0 0]),
  (3, 2, [.vertex true [0, 1, 0, 2, 3, 2, 3, 1] 2 0 0]),
  (3, 2, [.vertex true [0, 1, 0, 2, 3, 2, 3, 1] 6 0 0]),
  (2, 2, [.vertex true [0, 1, 0, 2, 3, 3, 1, 2] 2 0 0]),
  (2, 2, [.vertex true [0, 1, 0, 2, 3, 3, 1, 2] 6 0 0]),
  (1, 2, [.vertex true [0, 1, 0, 2, 3, 3, 2, 1] 2 0 0]),
  (1, 2, [.vertex true [0, 1, 0, 2, 3, 3, 2, 1] 6 0 0]),
  (0, 2, [.vertex true [1, 0, 0, 2, 1, 3, 3, 2] 2 0 0]),
  (3, 2, [.vertex true [1, 0, 0, 2, 2, 3, 3, 1] 2 0 0]),
  (3, 2, [.vertex true [1, 0, 0, 2, 3, 2, 3, 1] 2 0 0]),
  (3, 2, [.vertex true [1, 0, 0, 2, 3, 2, 3, 1] 6 0 0]),
  (1, 2, [.vertex true [1, 0, 0, 2, 3, 3, 2, 1] 2 0 0]),
  (1, 2, [.vertex true [1, 0, 0, 2, 3, 3, 2, 1] 6 0 0]),
  (1, 2, [.vertex true [3, 2, 1, 3, 2, 0, 0, 1] 2 0 0]),
  (1, 2, [.vertex true [3, 2, 1, 3, 2, 0, 0, 1] 6 0 0]),
  (3, 2, [.vertex true [3, 1, 2, 3, 2, 0, 0, 1] 2 0 0]),
  (3, 2, [.vertex true [3, 1, 2, 3, 2, 0, 0, 1] 6 0 0]),
  (4, 2, [.vertex true [0, 1, 2, 0, 3, 1, 2, 3] 2 0 0]),
  (5, 2, [.vertex true [0, 1, 2, 0, 3, 1, 3, 2] 2 0 0])]

/-- A part of the terms. -/
def setTwoTerms₂ : List (Fin 17 × ReadingTerm) := [
  (5, 2, [.vertex true [0, 1, 2, 0, 3, 1, 3, 2] 6 0 0]),
  (6, 2, [.vertex true [0, 1, 2, 0, 3, 2, 1, 3] 2 0 0]),
  (7, 2, [.vertex true [0, 1, 2, 0, 3, 2, 3, 1] 2 0 0]),
  (7, 2, [.vertex true [0, 1, 2, 0, 3, 2, 3, 1] 6 0 0]),
  (5, 2, [.vertex true [0, 1, 2, 0, 3, 3, 1, 2] 2 0 0]),
  (5, 2, [.vertex true [0, 1, 2, 0, 3, 3, 1, 2] 6 0 0]),
  (7, 2, [.vertex true [0, 1, 2, 0, 3, 3, 2, 1] 2 0 0]),
  (7, 2, [.vertex true [0, 1, 2, 0, 3, 3, 2, 1] 6 0 0]),
  (2, 2, [.vertex true [2, 3, 1, 3, 2, 0, 0, 1] 2 0 0]),
  (2, 2, [.vertex true [2, 3, 1, 3, 2, 0, 0, 1] 6 0 0]),
  (14, 2, [.vertex true [0, 1, 2, 1, 3, 0, 3, 2] 2 0 0]),
  (7, 2, [.vertex true [1, 0, 2, 0, 3, 2, 3, 1] 2 0 0]),
  (5, 2, [.vertex true [2, 3, 1, 3, 0, 0, 1, 2] 2 0 0]),
  (5, 2, [.vertex true [2, 3, 1, 3, 0, 0, 1, 2] 6 0 0]),
  (2, 2, [.vertex true [2, 1, 3, 3, 2, 0, 0, 1] 2 0 0]),
  (2, 2, [.vertex true [2, 1, 3, 3, 2, 0, 0, 1] 6 0 0]),
  (14, 2, [.vertex true [0, 2, 1, 1, 3, 0, 3, 2] 2 0 0]),
  (14, 2, [.vertex true [0, 2, 1, 1, 3, 0, 3, 2] 6 0 0]),
  (14, 2, [.vertex true [0, 2, 1, 1, 3, 3, 0, 2] 2 0 0]),
  (5, 2, [.vertex true [2, 1, 0, 0, 3, 3, 1, 2] 2 0 0]),
  (8, 2, [.vertex true [0, 1, 2, 3, 0, 1, 2, 3] 2 0 0]),
  (9, 2, [.vertex true [0, 1, 2, 3, 0, 1, 3, 2] 2 0 0]),
  (9, 2, [.vertex true [0, 1, 2, 3, 0, 1, 3, 2] 6 0 0]),
  (10, 2, [.vertex true [0, 1, 2, 3, 0, 2, 1, 3] 2 0 0]),
  (12, 2, [.vertex true [0, 1, 2, 3, 0, 2, 3, 1] 2 0 0]),
  (12, 2, [.vertex true [0, 1, 2, 3, 0, 2, 3, 1] 6 0 0]),
  (11, 2, [.vertex true [0, 1, 2, 3, 0, 3, 1, 2] 2 0 0]),
  (11, 2, [.vertex true [0, 1, 2, 3, 0, 3, 1, 2] 6 0 0]),
  (13, 2, [.vertex true [0, 1, 2, 3, 0, 3, 2, 1] 2 0 0]),
  (13, 2, [.vertex true [0, 1, 2, 3, 0, 3, 2, 1] 6 0 0])]

/-- A part of the terms. -/
def setTwoTerms₃ : List (Fin 17 × ReadingTerm) := [
  (15, 2, [.vertex true [0, 1, 2, 3, 1, 0, 3, 2] 2 0 0]),
  (12, 2, [.vertex true [1, 0, 2, 3, 0, 2, 3, 1] 2 0 0]),
  (13, 2, [.vertex true [1, 0, 2, 3, 0, 3, 2, 1] 2 0 0]),
  (13, 2, [.vertex true [1, 0, 2, 3, 0, 3, 2, 1] 6 0 0]),
  (16, 2, [.vertex true [0, 1, 2, 3, 2, 0, 3, 1] 2 0 0]),
  (16, 2, [.vertex true [0, 1, 2, 3, 2, 0, 3, 1] 6 0 0]),
  (16, 2, [.vertex true [0, 1, 2, 3, 2, 3, 0, 1] 2 0 0]),
  (11, 2, [.vertex true [2, 1, 0, 3, 0, 3, 1, 2] 2 0 0]),
  (11, 2, [.vertex true [0, 1, 2, 3, 3, 0, 1, 2] 2 0 0]),
  (13, 2, [.vertex true [0, 1, 2, 3, 3, 0, 2, 1] 2 0 0]),
  (13, 2, [.vertex true [0, 1, 2, 3, 3, 0, 2, 1] 6 0 0]),
  (13, 2, [.vertex true [1, 0, 2, 3, 3, 0, 2, 1] 2 0 0]),
  (12, 2, [.vertex true [0, 1, 2, 3, 3, 2, 0, 1] 2 0 0]),
  (8, 2, [.vertex true [0, 1, 2, 3, 3, 2, 1, 0] 2 0 0]),
  (2, -1, [.vertex false [2, 1, 3, 1, 3, 2] 5 0 0, .vertex true [0, 0] 1 0 0]),
  (1, -1, [.vertex false [1, 2, 3, 3, 2, 1] 5 0 0, .vertex true [0, 0] 1 0 0]),
  (0, -1, [.vertex false [1, 0, 0, 2, 2, 1] 5 0 0, .vertex true [3, 3] 1 0 0]),
  (2, -1, [.vertex false [1, 2, 3, 1, 3, 2] 5 0 0, .vertex true [0, 0] 1 0 0]),
  (2, -1, [.vertex false [1, 2, 3, 3, 1, 2] 5 0 0, .vertex true [0, 0] 1 0 0]),
  (0, -1, [.vertex false [0, 1, 0, 2, 2, 1] 5 0 0, .vertex true [3, 3] 1 0 0]),
  (1, -1, [.vertex false [1, 2, 3, 1, 2, 3] 5 0 0, .vertex true [0, 0] 1 0 0]),
  (2, -1, [.vertex false [2, 3, 1, 3, 2, 1] 5 0 0, .vertex true [0, 0] 1 0 0]),
  (0, -1, [.vertex false [0, 1, 0, 2, 1, 2] 5 0 0, .vertex true [3, 3] 1 0 0]),
  (0, -1, [.vertex false [1, 0, 0, 2, 1, 2] 5 0 0, .vertex true [3, 3] 1 0 0]),
  (0, 1, [.vertex false [0, 0] 1 1 0, .vertex true [1, 1] 1 0 0, .mass [2, 3, 2, 3] 0]),
  (0, 1, [.vertex false [0, 0] 1 1 0, .vertex true [1, 1] 1 0 0, .mass [2, 3, 3, 2] 0]),
  (0, -1, [.vertex false [0, 0] 1 1 0, .vertex true [1, 1] 1 0 0, .mass [2, 2] 0, .mass [3, 3] 1]),
  (0, 1, [.vertex false [0, 1, 1, 0] 3 1 0, .vertex true [2, 2] 1 0 0, .mass [3, 3] 0]),
  (0, 1, [.vertex false [0, 1, 0, 1] 3 1 0, .vertex true [2, 2] 1 0 0, .mass [3, 3] 0]),
  (0, -1, [.vertex false [0, 0] 1 2 0, .vertex true [1, 1] 1 0 0, .mass [2, 2] 0, .mass [3, 3] 0])]

/-- A part of the terms. -/
def setTwoTerms₄ : List (Fin 17 × ReadingTerm) := [
  (0, -1, [.vertex false [0, 1, 1, 0] 3 0 0, .vertex true [2, 3, 3, 2] 3 0 0]),
  (0, -1, [.vertex false [0, 1, 0, 1] 3 0 0, .vertex true [2, 3, 3, 2] 3 0 0]),
  (0, 1, [.vertex false [0, 0] 1 1 0, .vertex true [1, 2, 2, 1] 3 0 0, .mass [3, 3] 0]),
  (0, -1, [.vertex false [0, 1, 1, 0] 3 0 0, .vertex true [2, 3, 2, 3] 3 0 0]),
  (0, -1, [.vertex false [0, 1, 0, 1] 3 0 0, .vertex true [2, 3, 2, 3] 3 0 0]),
  (0, 1, [.vertex false [0, 0] 1 1 0, .vertex true [1, 2, 1, 2] 3 0 0, .mass [3, 3] 0]),
  (0, 1, [.vertex false [0, 1, 1, 0] 3 0 0, .vertex true [2, 2] 1 1 0, .mass [3, 3] 0]),
  (0, 1, [.vertex false [0, 1, 0, 1] 3 0 0, .vertex true [2, 2] 1 1 0, .mass [3, 3] 0]),
  (0, -1, [.vertex false [0, 0] 1 1 0, .vertex true [1, 1] 1 1 0, .mass [2, 2] 0, .mass [3, 3] 0]),
  (2, -1, [.vertex false [0, 0] 1 0 0, .vertex true [2, 1, 3, 1, 3, 2] 5 0 0]),
  (1, -1, [.vertex false [0, 0] 1 0 0, .vertex true [1, 2, 3, 3, 2, 1] 5 0 0]),
  (0, -1, [.vertex false [0, 0] 1 0 0, .vertex true [2, 1, 1, 3, 3, 2] 5 0 0]),
  (2, -1, [.vertex false [0, 0] 1 0 0, .vertex true [1, 2, 3, 1, 3, 2] 5 0 0]),
  (2, -1, [.vertex false [0, 0] 1 0 0, .vertex true [1, 2, 3, 3, 1, 2] 5 0 0]),
  (0, -1, [.vertex false [0, 0] 1 0 0, .vertex true [1, 2, 1, 3, 3, 2] 5 0 0]),
  (1, -1, [.vertex false [0, 0] 1 0 0, .vertex true [1, 2, 3, 1, 2, 3] 5 0 0]),
  (2, -1, [.vertex false [0, 0] 1 0 0, .vertex true [2, 3, 1, 3, 2, 1] 5 0 0]),
  (0, -1, [.vertex false [0, 0] 1 0 0, .vertex true [1, 2, 1, 3, 2, 3] 5 0 0]),
  (0, -1, [.vertex false [0, 0] 1 0 0, .vertex true [2, 1, 1, 3, 2, 3] 5 0 0]),
  (0, 1, [.vertex false [0, 0] 1 0 0, .vertex true [1, 1] 1 1 0, .mass [2, 3, 2, 3] 0]),
  (0, 1, [.vertex false [0, 0] 1 0 0, .vertex true [1, 1] 1 1 0, .mass [2, 3, 3, 2] 0]),
  (0, -1, [.vertex false [0, 0] 1 0 0, .vertex true [1, 1] 1 1 0, .mass [2, 2] 0, .mass [3, 3] 1]),
  (0, 1, [.vertex false [0, 0] 1 0 0, .vertex true [1, 2, 2, 1] 3 1 0, .mass [3, 3] 0]),
  (0, 1, [.vertex false [0, 0] 1 0 0, .vertex true [1, 2, 1, 2] 3 1 0, .mass [3, 3] 0]),
  (0, -1, [.vertex false [0, 0] 1 0 0, .vertex true [1, 1] 1 2 0, .mass [2, 2] 0, .mass [3, 3] 0]),
  (0, -1, [.vertex true [0, 1, 0, 1] 2 1 0, .mass [2, 3, 2, 3] 0]),
  (0, -1, [.vertex true [0, 1, 0, 1] 2 1 0, .mass [2, 3, 3, 2] 0]),
  (0, 1, [.vertex true [0, 1, 0, 1] 2 1 0, .mass [2, 2] 0, .mass [3, 3] 1]),
  (0, -1, [.vertex true [0, 1, 1, 0] 2 1 0, .mass [2, 3, 2, 3] 0]),
  (0, -1, [.vertex true [0, 1, 1, 0] 2 1 0, .mass [2, 3, 3, 2] 0])]

/-- A part of the terms. -/
def setTwoTerms₅ : List (Fin 17 × ReadingTerm) := [
  (0, 1, [.vertex true [0, 1, 1, 0] 2 1 0, .mass [2, 2] 0, .mass [3, 3] 1]),
  (2, -1, [.vertex true [1, 2, 3, 3, 1, 2] 4 1 0, .mass [0, 0] 0]),
  (1, -1, [.vertex true [1, 2, 3, 3, 2, 1] 4 1 0, .mass [0, 0] 0]),
  (2, -1, [.vertex true [2, 3, 1, 3, 2, 1] 4 1 0, .mass [0, 0] 0]),
  (2, -1, [.vertex true [2, 1, 3, 1, 3, 2] 4 1 0, .mass [0, 0] 0]),
  (0, -1, [.vertex true [1, 0, 0, 2, 1, 2] 4 1 0, .mass [3, 3] 0]),
  (0, -1, [.vertex true [1, 0, 0, 2, 2, 1] 4 1 0, .mass [3, 3] 0]),
  (1, -1, [.vertex true [1, 2, 3, 1, 2, 3] 4 1 0, .mass [0, 0] 0]),
  (2, -1, [.vertex true [1, 2, 3, 1, 3, 2] 4 1 0, .mass [0, 0] 0]),
  (0, -1, [.vertex true [0, 1, 0, 2, 1, 2] 4 1 0, .mass [3, 3] 0]),
  (0, -1, [.vertex true [0, 1, 0, 2, 2, 1] 4 1 0, .mass [3, 3] 0]),
  (0, 1, [.vertex true [0, 1, 0, 1] 2 2 0, .mass [2, 2] 0, .mass [3, 3] 0]),
  (0, 1, [.vertex true [0, 1, 1, 0] 2 2 0, .mass [2, 2] 0, .mass [3, 3] 0]),
  (1, -1, [.vertex false [1, 2, 3, 1, 2, 3] 1 0 0, .vertex true [0, 0] 1 0 0]),
  (2, -1, [.vertex false [1, 2, 3, 1, 3, 2] 1 0 0, .vertex true [0, 0] 1 0 0]),
  (2, -1, [.vertex false [2, 3, 1, 3, 2, 1] 1 0 0, .vertex true [0, 0] 1 0 0]),
  (2, -1, [.vertex false [2, 1, 3, 1, 3, 2] 1 0 0, .vertex true [0, 0] 1 0 0]),
  (2, -1, [.vertex false [1, 2, 3, 3, 1, 2] 1 0 0, .vertex true [0, 0] 1 0 0]),
  (1, -1, [.vertex false [1, 2, 3, 3, 2, 1] 1 0 0, .vertex true [0, 0] 1 0 0]),
  (0, -1, [.vertex false [0, 1, 0, 2, 1, 2] 1 0 0, .vertex true [3, 3] 1 0 0]),
  (0, -1, [.vertex false [0, 1, 0, 2, 2, 1] 1 0 0, .vertex true [3, 3] 1 0 0]),
  (0, -1, [.vertex false [1, 0, 0, 2, 1, 2] 1 0 0, .vertex true [3, 3] 1 0 0]),
  (0, -1, [.vertex false [1, 0, 0, 2, 2, 1] 1 0 0, .vertex true [3, 3] 1 0 0]),
  (0, 1, [.vertex false [0, 0] 1 0 1, .vertex true [1, 1] 1 0 0, .mass [2, 3, 2, 3] 0]),
  (0, 1, [.vertex false [0, 0] 1 0 1, .vertex true [1, 1] 1 0 0, .mass [2, 3, 3, 2] 0]),
  (0, -1, [.vertex false [0, 0] 1 0 1, .vertex true [1, 1] 1 0 0, .mass [2, 2] 0, .mass [3, 3] 1]),
  (0, 1, [.vertex false [0, 1, 0, 1] 1 0 1, .vertex true [2, 2] 1 0 0, .mass [3, 3] 0]),
  (0, 1, [.vertex false [0, 1, 1, 0] 1 0 1, .vertex true [2, 2] 1 0 0, .mass [3, 3] 0]),
  (0, -1, [.vertex false [0, 0] 1 0 2, .vertex true [1, 1] 1 0 0, .mass [2, 2] 0, .mass [3, 3] 0]),
  (0, -1, [.vertex false [0, 1, 0, 1] 1 0 0, .vertex true [2, 3, 2, 3] 1 0 0])]

/-- A part of the terms. -/
def setTwoTerms₆ : List (Fin 17 × ReadingTerm) := [
  (0, -1, [.vertex false [0, 1, 1, 0] 1 0 0, .vertex true [2, 3, 2, 3] 1 0 0]),
  (0, 1, [.vertex false [0, 0] 1 0 1, .vertex true [1, 2, 1, 2] 1 0 0, .mass [3, 3] 0]),
  (0, -1, [.vertex false [0, 1, 0, 1] 1 0 0, .vertex true [2, 3, 3, 2] 1 0 0]),
  (0, -1, [.vertex false [0, 1, 1, 0] 1 0 0, .vertex true [2, 3, 3, 2] 1 0 0]),
  (0, 1, [.vertex false [0, 0] 1 0 1, .vertex true [1, 2, 2, 1] 1 0 0, .mass [3, 3] 0]),
  (0, 1, [.vertex false [0, 1, 0, 1] 1 0 0, .vertex true [2, 2] 1 0 1, .mass [3, 3] 0]),
  (0, 1, [.vertex false [0, 1, 1, 0] 1 0 0, .vertex true [2, 2] 1 0 1, .mass [3, 3] 0]),
  (0, -1, [.vertex false [0, 0] 1 0 1, .vertex true [1, 1] 1 0 1, .mass [2, 2] 0, .mass [3, 3] 0]),
  (1, -1, [.vertex false [0, 0] 1 0 0, .vertex true [1, 2, 3, 1, 2, 3] 1 0 0]),
  (2, -1, [.vertex false [0, 0] 1 0 0, .vertex true [1, 2, 3, 1, 3, 2] 1 0 0]),
  (2, -1, [.vertex false [0, 0] 1 0 0, .vertex true [2, 3, 1, 3, 2, 1] 1 0 0]),
  (2, -1, [.vertex false [0, 0] 1 0 0, .vertex true [2, 1, 3, 1, 3, 2] 1 0 0]),
  (2, -1, [.vertex false [0, 0] 1 0 0, .vertex true [1, 2, 3, 3, 1, 2] 1 0 0]),
  (1, -1, [.vertex false [0, 0] 1 0 0, .vertex true [1, 2, 3, 3, 2, 1] 1 0 0]),
  (0, -1, [.vertex false [0, 0] 1 0 0, .vertex true [1, 2, 1, 3, 2, 3] 1 0 0]),
  (0, -1, [.vertex false [0, 0] 1 0 0, .vertex true [1, 2, 1, 3, 3, 2] 1 0 0]),
  (0, -1, [.vertex false [0, 0] 1 0 0, .vertex true [2, 1, 1, 3, 2, 3] 1 0 0]),
  (0, -1, [.vertex false [0, 0] 1 0 0, .vertex true [2, 1, 1, 3, 3, 2] 1 0 0]),
  (0, 1, [.vertex false [0, 0] 1 0 0, .vertex true [1, 1] 1 0 1, .mass [2, 3, 2, 3] 0]),
  (0, 1, [.vertex false [0, 0] 1 0 0, .vertex true [1, 1] 1 0 1, .mass [2, 3, 3, 2] 0]),
  (0, -1, [.vertex false [0, 0] 1 0 0, .vertex true [1, 1] 1 0 1, .mass [2, 2] 0, .mass [3, 3] 1]),
  (0, 1, [.vertex false [0, 0] 1 0 0, .vertex true [1, 2, 1, 2] 1 0 1, .mass [3, 3] 0]),
  (0, 1, [.vertex false [0, 0] 1 0 0, .vertex true [1, 2, 2, 1] 1 0 1, .mass [3, 3] 0]),
  (0, -1, [.vertex false [0, 0] 1 0 0, .vertex true [1, 1] 1 0 2, .mass [2, 2] 0, .mass [3, 3] 0]),
  (0, -1, [.vertex true [0, 1, 0, 1] 2 0 1, .mass [2, 3, 2, 3] 0]),
  (0, -1, [.vertex true [0, 1, 0, 1] 2 0 1, .mass [2, 3, 3, 2] 0]),
  (0, 1, [.vertex true [0, 1, 0, 1] 2 0 1, .mass [2, 2] 0, .mass [3, 3] 1]),
  (0, -1, [.vertex true [0, 1, 1, 0] 2 0 1, .mass [2, 3, 2, 3] 0]),
  (0, -1, [.vertex true [0, 1, 1, 0] 2 0 1, .mass [2, 3, 3, 2] 0]),
  (0, 1, [.vertex true [0, 1, 1, 0] 2 0 1, .mass [2, 2] 0, .mass [3, 3] 1])]

/-- A part of the terms. -/
def setTwoTerms₇ : List (Fin 17 × ReadingTerm) := [
  (1, -1, [.vertex true [1, 2, 3, 1, 2, 3] 2 0 1, .mass [0, 0] 0]),
  (2, -1, [.vertex true [1, 2, 3, 1, 3, 2] 2 0 1, .mass [0, 0] 0]),
  (2, -1, [.vertex true [2, 3, 1, 3, 2, 1] 2 0 1, .mass [0, 0] 0]),
  (2, -1, [.vertex true [2, 1, 3, 1, 3, 2] 2 0 1, .mass [0, 0] 0]),
  (2, -1, [.vertex true [1, 2, 3, 3, 1, 2] 2 0 1, .mass [0, 0] 0]),
  (1, -1, [.vertex true [1, 2, 3, 3, 2, 1] 2 0 1, .mass [0, 0] 0]),
  (0, -1, [.vertex true [0, 1, 0, 2, 1, 2] 2 0 1, .mass [3, 3] 0]),
  (0, -1, [.vertex true [0, 1, 0, 2, 2, 1] 2 0 1, .mass [3, 3] 0]),
  (0, -1, [.vertex true [1, 0, 0, 2, 1, 2] 2 0 1, .mass [3, 3] 0]),
  (0, -1, [.vertex true [1, 0, 0, 2, 2, 1] 2 0 1, .mass [3, 3] 0]),
  (0, 1, [.vertex true [0, 1, 0, 1] 2 0 2, .mass [2, 2] 0, .mass [3, 3] 0]),
  (0, 1, [.vertex true [0, 1, 1, 0] 2 0 2, .mass [2, 2] 0, .mass [3, 3] 0])]

/-- **The terms of set 2.** -/
def setTwoTerms : List (Fin 17 × ReadingTerm) := setTwoTerms₁ ++ setTwoTerms₂ ++ setTwoTerms₃ ++
  setTwoTerms₄ ++ setTwoTerms₅ ++ setTwoTerms₆ ++ setTwoTerms₇

/-- A part of the moves. -/
def setTwoMoves₁ : List (ℕ × List Photon × List Bool) := [
  (133, [0, 1, 2, 3], [false, false]),
  (80, [0, 1, 2, 3], [false, false]),
  (134, [0, 1, 2, 3], [false, false]),
  (77, [0, 1, 2, 3], [false, false]),
  (135, [0, 2, 3, 1], [false, false]),
  (81, [0, 2, 3, 1], [false, false]),
  (136, [0, 2, 1, 3], [false, false]),
  (74, [0, 2, 1, 3], [false, false]),
  (137, [0, 1, 2, 3], [false, false]),
  (78, [0, 1, 2, 3], [false, false]),
  (138, [0, 1, 2, 3], [false, false]),
  (75, [0, 1, 2, 3], [false, false]),
  (139, [3, 0, 1, 2], [false, false]),
  (82, [3, 0, 1, 2], [false, false]),
  (140, [3, 0, 1, 2], [false, false]),
  (79, [3, 0, 1, 2], [false, false]),
  (141, [3, 1, 0, 2], [false, false]),
  (83, [3, 1, 0, 2], [false, false]),
  (142, [3, 1, 0, 2], [false, false]),
  (76, [3, 1, 0, 2], [false, false]),
  (143, [1, 0, 2, 3], [false, false, false]),
  (144, [1, 0, 2, 3], [false, false, false]),
  (145, [1, 0, 3, 2], [false, false, false, false]),
  (146, [2, 0, 1, 3], [false, false, false]),
  (147, [2, 0, 1, 3], [false, false, false]),
  (148, [1, 0, 2, 3], [false, false, false, false]),
  (84, [1, 0, 2, 3], [false, false, false]),
  (85, [1, 0, 2, 3], [false, false, false]),
  (86, [1, 0, 3, 2], [false, false, false, false]),
  (88, [2, 0, 1, 3], [false, false, false])]

/-- A part of the moves. -/
def setTwoMoves₂ : List (ℕ × List Photon × List Bool) := [
  (87, [2, 0, 1, 3], [false, false, false]),
  (89, [1, 0, 2, 3], [false, false, false, false]),
  (149, [2, 3, 0, 1], [false, false]),
  (150, [2, 3, 0, 1], [false, false]),
  (151, [1, 2, 0, 3], [false, false, false]),
  (94, [2, 3, 0, 1], [false, false]),
  (93, [2, 3, 0, 1], [false, false]),
  (95, [1, 2, 0, 3], [false, false, false]),
  (152, [2, 3, 0, 1], [false, false]),
  (153, [2, 3, 0, 1], [false, false]),
  (154, [1, 2, 0, 3], [false, false, false]),
  (91, [2, 3, 0, 1], [false, false]),
  (90, [2, 3, 0, 1], [false, false]),
  (92, [1, 2, 0, 3], [false, false, false]),
  (155, [2, 3, 0, 1], [false, false, false]),
  (156, [2, 3, 0, 1], [false, false, false]),
  (157, [1, 2, 0, 3], [false, false, false, false]),
  (97, [2, 3, 0, 1], [false, false, false]),
  (96, [2, 3, 0, 1], [false, false, false]),
  (98, [1, 2, 0, 3], [false, false, false, false]),
  (158, [1, 2, 3, 0], [false, false]),
  (105, [1, 2, 3, 0], [false, false]),
  (159, [1, 2, 3, 0], [false, false]),
  (102, [1, 2, 3, 0], [false, false]),
  (160, [2, 3, 1, 0], [false, false]),
  (106, [2, 3, 1, 0], [false, false]),
  (161, [2, 1, 3, 0], [false, false]),
  (99, [2, 1, 3, 0], [false, false]),
  (162, [1, 2, 3, 0], [false, false]),
  (103, [1, 2, 3, 0], [false, false])]

/-- A part of the moves. -/
def setTwoMoves₃ : List (ℕ × List Photon × List Bool) := [
  (163, [1, 2, 3, 0], [false, false]),
  (100, [1, 2, 3, 0], [false, false]),
  (164, [1, 2, 3, 0], [false, false]),
  (107, [1, 2, 3, 0], [false, false]),
  (165, [1, 2, 3, 0], [false, false]),
  (104, [1, 2, 3, 0], [false, false]),
  (166, [2, 1, 3, 0], [false, false]),
  (108, [2, 1, 3, 0], [false, false]),
  (167, [2, 1, 3, 0], [false, false]),
  (101, [2, 1, 3, 0], [false, false]),
  (168, [1, 2, 3, 0], [false, false, false]),
  (169, [1, 2, 3, 0], [false, false, false]),
  (170, [1, 3, 2, 0], [false, false, false, false]),
  (171, [1, 2, 3, 0], [false, false, false]),
  (172, [1, 2, 3, 0], [false, false, false]),
  (173, [1, 2, 3, 0], [false, false, false, false]),
  (109, [1, 2, 3, 0], [false, false, false]),
  (110, [1, 2, 3, 0], [false, false, false]),
  (111, [1, 3, 2, 0], [false, false, false, false]),
  (113, [1, 2, 3, 0], [false, false, false]),
  (112, [1, 2, 3, 0], [false, false, false]),
  (114, [1, 2, 3, 0], [false, false, false, false]),
  (50, [0, 1, 2, 3], [false]),
  (50, [3, 2, 1, 0], [true]),
  (51, [0, 1, 2, 3], [false]),
  (52, [0, 1, 2, 3], [false]),
  (53, [0, 1, 2, 3], [false]),
  (53, [3, 1, 2, 0], [true]),
  (54, [0, 1, 2, 3], [false]),
  (55, [0, 1, 2, 3], [false])]

/-- A part of the moves. -/
def setTwoMoves₄ : List (ℕ × List Photon × List Bool) := [
  (56, [0, 1, 2, 3], [false]),
  (57, [0, 1, 2, 3], [false]),
  (58, [0, 1, 2, 3], [false]),
  (59, [0, 1, 2, 3], [false]),
  (52, [2, 3, 1, 0], [true]),
  (51, [2, 3, 1, 0], [true]),
  (60, [0, 1, 2, 3], [false]),
  (60, [2, 3, 0, 1], [true]),
  (55, [1, 3, 2, 0], [true]),
  (54, [1, 3, 2, 0], [true]),
  (61, [1, 0, 2, 3], [false]),
  (61, [1, 3, 2, 0], [true]),
  (65, [1, 3, 0, 2], [true]),
  (64, [1, 3, 0, 2], [true]),
  (62, [1, 0, 2, 3], [false]),
  (63, [1, 0, 2, 3], [false]),
  (57, [2, 1, 3, 0], [true]),
  (56, [2, 1, 3, 0], [true]),
  (64, [0, 1, 2, 3], [false]),
  (65, [0, 1, 2, 3], [false]),
  (59, [1, 2, 3, 0], [true]),
  (58, [1, 2, 3, 0], [true]),
  (63, [1, 2, 3, 0], [true]),
  (62, [1, 2, 3, 0], [true]),
  (66, [0, 1, 2, 3], [false]),
  (66, [1, 0, 3, 2], [true]),
  (67, [2, 1, 0, 3], [false]),
  (67, [2, 1, 3, 0], [true]),
  (68, [0, 1, 2, 3], [false]),
  (68, [2, 1, 0, 3], [true])]

/-- A part of the moves. -/
def setTwoMoves₅ : List (ℕ × List Photon × List Bool) := [
  (69, [0, 1, 2, 3], [false]),
  (70, [0, 1, 2, 3], [false]),
  (70, [1, 2, 0, 3], [true]),
  (69, [1, 2, 0, 3], [true]),
  (71, [1, 0, 2, 3], [false]),
  (71, [1, 2, 0, 3], [true]),
  (72, [0, 1, 2, 3], [false]),
  (72, [1, 0, 2, 3], [true]),
  (73, [0, 1, 2, 3], [false]),
  (73, [0, 1, 2, 3], [true]),
  (28, [0, 1, 2, 3], [false]),
  (28, [3, 2, 1, 0], [true]),
  (29, [0, 1, 2, 3], [false]),
  (30, [0, 1, 2, 3], [false]),
  (31, [0, 1, 2, 3], [false]),
  (31, [3, 1, 2, 0], [true]),
  (32, [0, 1, 2, 3], [false]),
  (33, [0, 1, 2, 3], [false]),
  (34, [0, 1, 2, 3], [false]),
  (35, [0, 1, 2, 3], [false]),
  (36, [0, 1, 2, 3], [false]),
  (37, [0, 1, 2, 3], [false]),
  (7, [3, 2, 1, 0], [true]),
  (6, [3, 2, 1, 0], [true]),
  (24, [3, 2, 1, 0], [false]),
  (25, [3, 2, 1, 0], [false]),
  (11, [3, 1, 2, 0], [true]),
  (10, [3, 1, 2, 0], [true]),
  (26, [3, 1, 2, 0], [false]),
  (27, [3, 1, 2, 0], [false])]

/-- A part of the moves. -/
def setTwoMoves₆ : List (ℕ × List Photon × List Bool) := [
  (30, [2, 3, 1, 0], [true]),
  (29, [2, 3, 1, 0], [true]),
  (40, [0, 1, 2, 3], [false]),
  (40, [2, 3, 0, 1], [true]),
  (33, [1, 3, 2, 0], [true]),
  (32, [1, 3, 2, 0], [true]),
  (41, [1, 0, 2, 3], [false]),
  (41, [1, 3, 2, 0], [true]),
  (47, [2, 3, 0, 1], [true]),
  (46, [2, 3, 0, 1], [true]),
  (42, [2, 3, 1, 0], [false]),
  (43, [2, 3, 1, 0], [false]),
  (9, [2, 3, 1, 0], [true]),
  (8, [2, 3, 1, 0], [true]),
  (38, [2, 3, 1, 0], [false]),
  (39, [2, 3, 1, 0], [false]),
  (13, [1, 3, 2, 0], [true]),
  (12, [1, 3, 2, 0], [true]),
  (21, [1, 3, 2, 0], [true]),
  (20, [1, 3, 2, 0], [true]),
  (35, [2, 1, 3, 0], [true]),
  (34, [2, 1, 3, 0], [true]),
  (46, [0, 2, 1, 3], [false]),
  (47, [0, 2, 1, 3], [false]),
  (37, [1, 2, 3, 0], [true]),
  (36, [1, 2, 3, 0], [true]),
  (43, [2, 1, 0, 3], [true]),
  (42, [2, 1, 0, 3], [true]),
  (48, [0, 2, 1, 3], [false]),
  (48, [2, 0, 3, 1], [true])]

/-- A part of the moves. -/
def setTwoMoves₇ : List (ℕ × List Photon × List Bool) := [
  (49, [2, 1, 0, 3], [false]),
  (49, [2, 1, 3, 0], [true]),
  (15, [2, 1, 3, 0], [true]),
  (14, [2, 1, 3, 0], [true]),
  (44, [2, 1, 3, 0], [false]),
  (45, [2, 1, 3, 0], [false]),
  (17, [1, 2, 3, 0], [true]),
  (16, [1, 2, 3, 0], [true]),
  (23, [1, 2, 3, 0], [true]),
  (22, [1, 2, 3, 0], [true]),
  (6, [0, 1, 2, 3], [false]),
  (7, [0, 1, 2, 3], [false]),
  (8, [0, 1, 2, 3], [false]),
  (9, [0, 1, 2, 3], [false]),
  (10, [0, 1, 2, 3], [false]),
  (11, [0, 1, 2, 3], [false]),
  (12, [0, 1, 2, 3], [false]),
  (13, [0, 1, 2, 3], [false]),
  (14, [0, 1, 2, 3], [false]),
  (15, [0, 1, 2, 3], [false]),
  (16, [0, 1, 2, 3], [false]),
  (17, [0, 1, 2, 3], [false]),
  (0, [0, 1, 2, 3], [false]),
  (0, [3, 2, 1, 0], [true]),
  (1, [0, 1, 2, 3], [false]),
  (2, [0, 1, 2, 3], [false]),
  (3, [0, 1, 2, 3], [false]),
  (3, [3, 1, 2, 0], [true]),
  (4, [0, 1, 2, 3], [false]),
  (5, [0, 1, 2, 3], [false])]

/-- A part of the moves. -/
def setTwoMoves₈ : List (ℕ × List Photon × List Bool) := [
  (25, [1, 0, 2, 3], [true]),
  (24, [1, 0, 2, 3], [true]),
  (39, [1, 0, 2, 3], [true]),
  (38, [1, 0, 2, 3], [true]),
  (27, [1, 0, 2, 3], [true]),
  (26, [1, 0, 2, 3], [true]),
  (20, [1, 0, 2, 3], [false]),
  (21, [1, 0, 2, 3], [false]),
  (45, [1, 0, 2, 3], [true]),
  (44, [1, 0, 2, 3], [true]),
  (22, [1, 0, 2, 3], [false]),
  (23, [1, 0, 2, 3], [false]),
  (2, [2, 3, 1, 0], [true]),
  (1, [2, 3, 1, 0], [true]),
  (18, [1, 0, 2, 3], [false]),
  (18, [2, 3, 1, 0], [true]),
  (5, [1, 3, 2, 0], [true]),
  (4, [1, 3, 2, 0], [true]),
  (19, [1, 0, 2, 3], [false]),
  (19, [1, 3, 2, 0], [true]),
  (174, [0, 1, 2, 3], [false, false]),
  (175, [0, 1, 2, 3], [false, false]),
  (176, [0, 1, 3, 2], [false, false, false]),
  (177, [0, 1, 2, 3], [false, false]),
  (178, [0, 1, 2, 3], [false, false]),
  (179, [0, 1, 3, 2], [false, false, false]),
  (180, [1, 2, 3, 0], [false, false]),
  (181, [1, 2, 3, 0], [false, false]),
  (182, [2, 3, 1, 0], [false, false]),
  (183, [2, 1, 3, 0], [false, false])]

/-- A part of the moves. -/
def setTwoMoves₉ : List (ℕ × List Photon × List Bool) := [
  (184, [1, 2, 3, 0], [false, false]),
  (185, [1, 2, 3, 0], [false, false]),
  (186, [0, 1, 2, 3], [false, false]),
  (187, [0, 1, 2, 3], [false, false]),
  (188, [1, 0, 2, 3], [false, false]),
  (189, [1, 0, 2, 3], [false, false]),
  (190, [0, 1, 2, 3], [false, false, false]),
  (191, [0, 1, 2, 3], [false, false, false]),
  (115, [0, 1, 2, 3], [false, false]),
  (116, [0, 1, 2, 3], [false, false]),
  (117, [0, 1, 3, 2], [false, false, false]),
  (118, [0, 1, 2, 3], [false, false]),
  (119, [0, 1, 2, 3], [false, false]),
  (120, [0, 1, 3, 2], [false, false, false]),
  (127, [1, 2, 3, 0], [false, false]),
  (128, [1, 2, 3, 0], [false, false]),
  (123, [2, 3, 1, 0], [false, false]),
  (124, [2, 1, 3, 0], [false, false]),
  (121, [1, 2, 3, 0], [false, false]),
  (122, [1, 2, 3, 0], [false, false]),
  (129, [0, 1, 2, 3], [false, false]),
  (130, [0, 1, 2, 3], [false, false]),
  (125, [1, 0, 2, 3], [false, false]),
  (126, [1, 0, 2, 3], [false, false]),
  (131, [0, 1, 2, 3], [false, false, false]),
  (132, [0, 1, 2, 3], [false, false, false])]

/-- The moves of the terms of set 2: number of the target, names of the letters, mirror images of
the factors. -/
def setTwoMoves : List (ℕ × List Photon × List Bool) := setTwoMoves₁ ++ setTwoMoves₂ ++
  setTwoMoves₃ ++ setTwoMoves₄ ++ setTwoMoves₅ ++ setTwoMoves₆ ++ setTwoMoves₇ ++ setTwoMoves₈ ++
  setTwoMoves₉

/-- The moves pass their test. -/
theorem setTwoMoves_mergesB :
    mergesB (integerTerms 1) (setTwoTerms.map Prod.snd) setTwoMoves = true := by decide +kernel

/-- The terms fit their hosts. -/
theorem setTwoTerms_fitsHostB :
    (setTwoTerms.all fun κ => fitsHostB (hostPhotonBits κ.1) κ.2) = true := by decide +kernel

/-- **The 192 terms stand for set 2.** -/
theorem setTwoTerms_representSet : RepresentsSet 1 setTwoTerms :=
  RepresentsSet.of_tests setTwoMoves_mergesB setTwoTerms_fitsHostB

end

end QED.FourLoop.GroupV.Word
