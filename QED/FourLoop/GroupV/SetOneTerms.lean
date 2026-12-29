/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SetTerms

/-!
# The terms of set 1

One photon crosses the external vertex, and three photons lie on one side of it.

Set 1 is a sum of 150 terms: 74 words of its diagrams with their weights (a word and its mirror
image are counted together), and 76 words of the counterterm products. `setOneMoves` sends the
230 terms of `termsOfSet 0` to them.
-/

@[expose] public section

open QED QED.FourLoop QED.DimReg
open scoped Classical

namespace QED.FourLoop.GroupV.Word

noncomputable section

/-- A part of the terms. -/
def setOneTerms₁ : List (Fin 17 × ReadingTerm) := [
  (0, 2, [.vertex true [0, 1, 0, 2, 1, 3, 2, 3] 1 0 0]),
  (0, 2, [.vertex true [0, 1, 0, 2, 1, 3, 3, 2] 1 0 0]),
  (0, 2, [.vertex true [0, 1, 0, 2, 1, 3, 3, 2] 7 0 0]),
  (3, 2, [.vertex true [0, 1, 0, 2, 2, 3, 1, 3] 1 0 0]),
  (3, 2, [.vertex true [0, 1, 0, 2, 2, 3, 3, 1] 1 0 0]),
  (3, 2, [.vertex true [0, 1, 0, 2, 2, 3, 3, 1] 7 0 0]),
  (1, 2, [.vertex true [0, 1, 0, 2, 3, 1, 2, 3] 1 0 0]),
  (1, 2, [.vertex true [0, 1, 0, 2, 3, 1, 2, 3] 7 0 0]),
  (2, 2, [.vertex true [0, 1, 0, 2, 3, 1, 3, 2] 1 0 0]),
  (2, 2, [.vertex true [0, 1, 0, 2, 3, 1, 3, 2] 7 0 0]),
  (3, 2, [.vertex true [0, 1, 0, 2, 3, 2, 1, 3] 1 0 0]),
  (3, 2, [.vertex true [0, 1, 0, 2, 3, 2, 1, 3] 7 0 0]),
  (3, 2, [.vertex true [0, 1, 0, 2, 3, 2, 3, 1] 1 0 0]),
  (3, 2, [.vertex true [0, 1, 0, 2, 3, 2, 3, 1] 7 0 0]),
  (2, 2, [.vertex true [0, 1, 0, 2, 3, 3, 1, 2] 1 0 0]),
  (2, 2, [.vertex true [0, 1, 0, 2, 3, 3, 1, 2] 7 0 0]),
  (1, 2, [.vertex true [0, 1, 0, 2, 3, 3, 2, 1] 1 0 0]),
  (1, 2, [.vertex true [0, 1, 0, 2, 3, 3, 2, 1] 7 0 0]),
  (0, 2, [.vertex true [1, 0, 0, 2, 1, 3, 3, 2] 1 0 0]),
  (3, 2, [.vertex true [1, 0, 0, 2, 2, 3, 3, 1] 1 0 0]),
  (3, 2, [.vertex true [1, 0, 0, 2, 3, 2, 3, 1] 1 0 0]),
  (3, 2, [.vertex true [1, 0, 0, 2, 3, 2, 3, 1] 7 0 0]),
  (1, 2, [.vertex true [1, 0, 0, 2, 3, 3, 2, 1] 1 0 0]),
  (1, 2, [.vertex true [1, 0, 0, 2, 3, 3, 2, 1] 7 0 0]),
  (1, 2, [.vertex true [3, 2, 1, 3, 2, 0, 0, 1] 1 0 0]),
  (1, 2, [.vertex true [3, 2, 1, 3, 2, 0, 0, 1] 7 0 0]),
  (3, 2, [.vertex true [3, 1, 2, 3, 2, 0, 0, 1] 1 0 0]),
  (3, 2, [.vertex true [3, 1, 2, 3, 2, 0, 0, 1] 7 0 0]),
  (4, 2, [.vertex true [0, 1, 2, 0, 3, 1, 2, 3] 1 0 0]),
  (5, 2, [.vertex true [0, 1, 2, 0, 3, 1, 3, 2] 1 0 0])]

/-- A part of the terms. -/
def setOneTerms₂ : List (Fin 17 × ReadingTerm) := [
  (5, 2, [.vertex true [0, 1, 2, 0, 3, 1, 3, 2] 7 0 0]),
  (6, 2, [.vertex true [0, 1, 2, 0, 3, 2, 1, 3] 1 0 0]),
  (7, 2, [.vertex true [0, 1, 2, 0, 3, 2, 3, 1] 1 0 0]),
  (7, 2, [.vertex true [0, 1, 2, 0, 3, 2, 3, 1] 7 0 0]),
  (5, 2, [.vertex true [0, 1, 2, 0, 3, 3, 1, 2] 1 0 0]),
  (5, 2, [.vertex true [0, 1, 2, 0, 3, 3, 1, 2] 7 0 0]),
  (7, 2, [.vertex true [0, 1, 2, 0, 3, 3, 2, 1] 1 0 0]),
  (7, 2, [.vertex true [0, 1, 2, 0, 3, 3, 2, 1] 7 0 0]),
  (2, 2, [.vertex true [2, 3, 1, 3, 2, 0, 0, 1] 1 0 0]),
  (2, 2, [.vertex true [2, 3, 1, 3, 2, 0, 0, 1] 7 0 0]),
  (14, 2, [.vertex true [0, 1, 2, 1, 3, 0, 3, 2] 1 0 0]),
  (7, 2, [.vertex true [1, 0, 2, 0, 3, 2, 3, 1] 1 0 0]),
  (5, 2, [.vertex true [2, 3, 1, 3, 0, 0, 1, 2] 1 0 0]),
  (5, 2, [.vertex true [2, 3, 1, 3, 0, 0, 1, 2] 7 0 0]),
  (2, 2, [.vertex true [2, 1, 3, 3, 2, 0, 0, 1] 1 0 0]),
  (2, 2, [.vertex true [2, 1, 3, 3, 2, 0, 0, 1] 7 0 0]),
  (14, 2, [.vertex true [0, 2, 1, 1, 3, 0, 3, 2] 1 0 0]),
  (14, 2, [.vertex true [0, 2, 1, 1, 3, 0, 3, 2] 7 0 0]),
  (14, 2, [.vertex true [0, 2, 1, 1, 3, 3, 0, 2] 1 0 0]),
  (5, 2, [.vertex true [2, 1, 0, 0, 3, 3, 1, 2] 1 0 0]),
  (8, 2, [.vertex true [0, 1, 2, 3, 0, 1, 2, 3] 1 0 0]),
  (9, 2, [.vertex true [0, 1, 2, 3, 0, 1, 3, 2] 1 0 0]),
  (9, 2, [.vertex true [0, 1, 2, 3, 0, 1, 3, 2] 7 0 0]),
  (10, 2, [.vertex true [0, 1, 2, 3, 0, 2, 1, 3] 1 0 0]),
  (12, 2, [.vertex true [0, 1, 2, 3, 0, 2, 3, 1] 1 0 0]),
  (12, 2, [.vertex true [0, 1, 2, 3, 0, 2, 3, 1] 7 0 0]),
  (11, 2, [.vertex true [0, 1, 2, 3, 0, 3, 1, 2] 1 0 0]),
  (11, 2, [.vertex true [0, 1, 2, 3, 0, 3, 1, 2] 7 0 0]),
  (13, 2, [.vertex true [0, 1, 2, 3, 0, 3, 2, 1] 1 0 0]),
  (13, 2, [.vertex true [0, 1, 2, 3, 0, 3, 2, 1] 7 0 0])]

/-- A part of the terms. -/
def setOneTerms₃ : List (Fin 17 × ReadingTerm) := [
  (15, 2, [.vertex true [0, 1, 2, 3, 1, 0, 3, 2] 1 0 0]),
  (12, 2, [.vertex true [1, 0, 2, 3, 0, 2, 3, 1] 1 0 0]),
  (13, 2, [.vertex true [1, 0, 2, 3, 0, 3, 2, 1] 1 0 0]),
  (13, 2, [.vertex true [1, 0, 2, 3, 0, 3, 2, 1] 7 0 0]),
  (16, 2, [.vertex true [0, 1, 2, 3, 2, 0, 3, 1] 1 0 0]),
  (16, 2, [.vertex true [0, 1, 2, 3, 2, 0, 3, 1] 7 0 0]),
  (16, 2, [.vertex true [0, 1, 2, 3, 2, 3, 0, 1] 1 0 0]),
  (11, 2, [.vertex true [2, 1, 0, 3, 0, 3, 1, 2] 1 0 0]),
  (11, 2, [.vertex true [0, 1, 2, 3, 3, 0, 1, 2] 1 0 0]),
  (13, 2, [.vertex true [0, 1, 2, 3, 3, 0, 2, 1] 1 0 0]),
  (13, 2, [.vertex true [0, 1, 2, 3, 3, 0, 2, 1] 7 0 0]),
  (13, 2, [.vertex true [1, 0, 2, 3, 3, 0, 2, 1] 1 0 0]),
  (12, 2, [.vertex true [0, 1, 2, 3, 3, 2, 0, 1] 1 0 0]),
  (8, 2, [.vertex true [0, 1, 2, 3, 3, 2, 1, 0] 1 0 0]),
  (1, -1, [.vertex true [0, 0] 1 1 0, .mass [1, 2, 3, 1, 2, 3] 0]),
  (2, -1, [.vertex true [0, 0] 1 1 0, .mass [1, 2, 3, 1, 3, 2] 0]),
  (2, -1, [.vertex true [0, 0] 1 1 0, .mass [2, 3, 1, 3, 2, 1] 0]),
  (2, -1, [.vertex true [0, 0] 1 1 0, .mass [2, 1, 3, 1, 3, 2] 0]),
  (2, -1, [.vertex true [0, 0] 1 1 0, .mass [1, 2, 3, 3, 1, 2] 0]),
  (1, -1, [.vertex true [0, 0] 1 1 0, .mass [1, 2, 3, 3, 2, 1] 0]),
  (0, -1, [.vertex true [0, 0] 1 1 0, .mass [1, 2, 1, 3, 2, 3] 0]),
  (0, -1, [.vertex true [0, 0] 1 1 0, .mass [1, 2, 1, 3, 3, 2] 0]),
  (0, -1, [.vertex true [0, 0] 1 1 0, .mass [2, 1, 1, 3, 2, 3] 0]),
  (0, -1, [.vertex true [0, 0] 1 1 0, .mass [2, 1, 1, 3, 3, 2] 0]),
  (0, 1, [.vertex true [0, 0] 1 1 0, .mass [1, 1] 1, .mass [2, 3, 2, 3] 0]),
  (0, 1, [.vertex true [0, 0] 1 1 0, .mass [1, 1] 1, .mass [2, 3, 3, 2] 0]),
  (0, -1, [.vertex true [0, 0] 1 1 0, .mass [1, 1] 0, .mass [2, 2] 1, .mass [3, 3] 1]),
  (0, 1, [.vertex true [0, 0] 1 1 0, .mass [1, 1] 0, .mass [2, 3, 2, 3] 1]),
  (0, 1, [.vertex true [0, 0] 1 1 0, .mass [1, 1] 0, .mass [2, 3, 3, 2] 1]),
  (0, -1, [.vertex true [0, 0] 1 1 0, .mass [1, 1] 0, .mass [2, 2] 0, .mass [3, 3] 2])]

/-- A part of the terms. -/
def setOneTerms₄ : List (Fin 17 × ReadingTerm) := [
  (0, -1, [.vertex true [0, 1, 1, 0] 3 1 0, .mass [2, 3, 2, 3] 0]),
  (0, -1, [.vertex true [0, 1, 1, 0] 3 1 0, .mass [2, 3, 3, 2] 0]),
  (0, 1, [.vertex true [0, 1, 1, 0] 3 1 0, .mass [2, 2] 0, .mass [3, 3] 1]),
  (0, -1, [.vertex true [0, 1, 0, 1] 3 1 0, .mass [2, 3, 2, 3] 0]),
  (0, -1, [.vertex true [0, 1, 0, 1] 3 1 0, .mass [2, 3, 3, 2] 0]),
  (0, 1, [.vertex true [0, 1, 0, 1] 3 1 0, .mass [2, 2] 0, .mass [3, 3] 1]),
  (2, -1, [.vertex true [2, 1, 3, 1, 3, 2] 5 1 0, .mass [0, 0] 0]),
  (1, -1, [.vertex true [1, 2, 3, 3, 2, 1] 5 1 0, .mass [0, 0] 0]),
  (0, -1, [.vertex true [1, 0, 0, 2, 2, 1] 5 1 0, .mass [3, 3] 0]),
  (2, -1, [.vertex true [1, 2, 3, 1, 3, 2] 5 1 0, .mass [0, 0] 0]),
  (2, -1, [.vertex true [1, 2, 3, 3, 1, 2] 5 1 0, .mass [0, 0] 0]),
  (0, -1, [.vertex true [0, 1, 0, 2, 2, 1] 5 1 0, .mass [3, 3] 0]),
  (1, -1, [.vertex true [1, 2, 3, 1, 2, 3] 5 1 0, .mass [0, 0] 0]),
  (2, -1, [.vertex true [2, 3, 1, 3, 2, 1] 5 1 0, .mass [0, 0] 0]),
  (0, -1, [.vertex true [0, 1, 0, 2, 1, 2] 5 1 0, .mass [3, 3] 0]),
  (0, -1, [.vertex true [1, 0, 0, 2, 1, 2] 5 1 0, .mass [3, 3] 0]),
  (0, 2, [.vertex true [0, 0] 1 2 0, .mass [1, 1] 0, .mass [2, 3, 2, 3] 0]),
  (0, 2, [.vertex true [0, 0] 1 2 0, .mass [1, 1] 0, .mass [2, 3, 3, 2] 0]),
  (0, -2, [.vertex true [0, 0] 1 2 0, .mass [1, 1] 0, .mass [2, 2] 0, .mass [3, 3] 1]),
  (0, 1, [.vertex true [0, 1, 1, 0] 3 2 0, .mass [2, 2] 0, .mass [3, 3] 0]),
  (0, 1, [.vertex true [0, 1, 0, 1] 3 2 0, .mass [2, 2] 0, .mass [3, 3] 0]),
  (0, -1, [.vertex true [0, 0] 1 3 0, .mass [1, 1] 0, .mass [2, 2] 0, .mass [3, 3] 0]),
  (1, -1, [.vertex true [0, 0] 1 0 1, .mass [1, 2, 3, 1, 2, 3] 0]),
  (2, -1, [.vertex true [0, 0] 1 0 1, .mass [1, 2, 3, 1, 3, 2] 0]),
  (2, -1, [.vertex true [0, 0] 1 0 1, .mass [2, 3, 1, 3, 2, 1] 0]),
  (2, -1, [.vertex true [0, 0] 1 0 1, .mass [2, 1, 3, 1, 3, 2] 0]),
  (2, -1, [.vertex true [0, 0] 1 0 1, .mass [1, 2, 3, 3, 1, 2] 0]),
  (1, -1, [.vertex true [0, 0] 1 0 1, .mass [1, 2, 3, 3, 2, 1] 0]),
  (0, -1, [.vertex true [0, 0] 1 0 1, .mass [1, 2, 1, 3, 2, 3] 0]),
  (0, -1, [.vertex true [0, 0] 1 0 1, .mass [1, 2, 1, 3, 3, 2] 0])]

/-- A part of the terms. -/
def setOneTerms₅ : List (Fin 17 × ReadingTerm) := [
  (0, -1, [.vertex true [0, 0] 1 0 1, .mass [2, 1, 1, 3, 2, 3] 0]),
  (0, -1, [.vertex true [0, 0] 1 0 1, .mass [2, 1, 1, 3, 3, 2] 0]),
  (0, 1, [.vertex true [0, 0] 1 0 1, .mass [1, 1] 1, .mass [2, 3, 2, 3] 0]),
  (0, 1, [.vertex true [0, 0] 1 0 1, .mass [1, 1] 1, .mass [2, 3, 3, 2] 0]),
  (0, -1, [.vertex true [0, 0] 1 0 1, .mass [1, 1] 0, .mass [2, 2] 1, .mass [3, 3] 1]),
  (0, 1, [.vertex true [0, 0] 1 0 1, .mass [1, 1] 0, .mass [2, 3, 2, 3] 1]),
  (0, 1, [.vertex true [0, 0] 1 0 1, .mass [1, 1] 0, .mass [2, 3, 3, 2] 1]),
  (0, -1, [.vertex true [0, 0] 1 0 1, .mass [1, 1] 0, .mass [2, 2] 0, .mass [3, 3] 2]),
  (0, -1, [.vertex true [0, 1, 0, 1] 1 0 1, .mass [2, 3, 2, 3] 0]),
  (0, -1, [.vertex true [0, 1, 0, 1] 1 0 1, .mass [2, 3, 3, 2] 0]),
  (0, 1, [.vertex true [0, 1, 0, 1] 1 0 1, .mass [2, 2] 0, .mass [3, 3] 1]),
  (0, -1, [.vertex true [0, 1, 1, 0] 1 0 1, .mass [2, 3, 2, 3] 0]),
  (0, -1, [.vertex true [0, 1, 1, 0] 1 0 1, .mass [2, 3, 3, 2] 0]),
  (0, 1, [.vertex true [0, 1, 1, 0] 1 0 1, .mass [2, 2] 0, .mass [3, 3] 1]),
  (1, -1, [.vertex true [1, 2, 3, 1, 2, 3] 1 0 1, .mass [0, 0] 0]),
  (2, -1, [.vertex true [1, 2, 3, 1, 3, 2] 1 0 1, .mass [0, 0] 0]),
  (2, -1, [.vertex true [2, 3, 1, 3, 2, 1] 1 0 1, .mass [0, 0] 0]),
  (2, -1, [.vertex true [2, 1, 3, 1, 3, 2] 1 0 1, .mass [0, 0] 0]),
  (2, -1, [.vertex true [1, 2, 3, 3, 1, 2] 1 0 1, .mass [0, 0] 0]),
  (1, -1, [.vertex true [1, 2, 3, 3, 2, 1] 1 0 1, .mass [0, 0] 0]),
  (0, -1, [.vertex true [0, 1, 0, 2, 1, 2] 1 0 1, .mass [3, 3] 0]),
  (0, -1, [.vertex true [0, 1, 0, 2, 2, 1] 1 0 1, .mass [3, 3] 0]),
  (0, -1, [.vertex true [1, 0, 0, 2, 1, 2] 1 0 1, .mass [3, 3] 0]),
  (0, -1, [.vertex true [1, 0, 0, 2, 2, 1] 1 0 1, .mass [3, 3] 0]),
  (0, 2, [.vertex true [0, 0] 1 0 2, .mass [1, 1] 0, .mass [2, 3, 2, 3] 0]),
  (0, 2, [.vertex true [0, 0] 1 0 2, .mass [1, 1] 0, .mass [2, 3, 3, 2] 0]),
  (0, -2, [.vertex true [0, 0] 1 0 2, .mass [1, 1] 0, .mass [2, 2] 0, .mass [3, 3] 1]),
  (0, 1, [.vertex true [0, 1, 0, 1] 1 0 2, .mass [2, 2] 0, .mass [3, 3] 0]),
  (0, 1, [.vertex true [0, 1, 1, 0] 1 0 2, .mass [2, 2] 0, .mass [3, 3] 0]),
  (0, -1, [.vertex true [0, 0] 1 0 3, .mass [1, 1] 0, .mass [2, 2] 0, .mass [3, 3] 0])]

/-- **The terms of set 1.** -/
def setOneTerms : List (Fin 17 × ReadingTerm) := setOneTerms₁ ++ setOneTerms₂ ++ setOneTerms₃ ++
  setOneTerms₄ ++ setOneTerms₅

/-- A part of the moves. -/
def setOneMoves₁ : List (ℕ × List Photon × List Bool) := [
  (50, [0, 1, 2, 3], [false]),
  (50, [3, 2, 1, 0], [true]),
  (51, [0, 1, 2, 3], [false]),
  (52, [0, 1, 2, 3], [false]),
  (53, [0, 1, 2, 3], [false]),
  (53, [3, 1, 2, 0], [true]),
  (54, [0, 1, 2, 3], [false]),
  (55, [0, 1, 2, 3], [false]),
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
  (58, [1, 2, 3, 0], [true])]

/-- A part of the moves. -/
def setOneMoves₂ : List (ℕ × List Photon × List Bool) := [
  (63, [1, 2, 3, 0], [true]),
  (62, [1, 2, 3, 0], [true]),
  (66, [0, 1, 2, 3], [false]),
  (66, [1, 0, 3, 2], [true]),
  (67, [2, 1, 0, 3], [false]),
  (67, [2, 1, 3, 0], [true]),
  (68, [0, 1, 2, 3], [false]),
  (68, [2, 1, 0, 3], [true]),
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
  (37, [0, 1, 2, 3], [false])]

/-- A part of the moves. -/
def setOneMoves₃ : List (ℕ × List Photon × List Bool) := [
  (7, [3, 2, 1, 0], [true]),
  (6, [3, 2, 1, 0], [true]),
  (24, [3, 2, 1, 0], [false]),
  (25, [3, 2, 1, 0], [false]),
  (11, [3, 1, 2, 0], [true]),
  (10, [3, 1, 2, 0], [true]),
  (26, [3, 1, 2, 0], [false]),
  (27, [3, 1, 2, 0], [false]),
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
  (34, [2, 1, 3, 0], [true])]

/-- A part of the moves. -/
def setOneMoves₄ : List (ℕ × List Photon × List Bool) := [
  (46, [0, 2, 1, 3], [false]),
  (47, [0, 2, 1, 3], [false]),
  (37, [1, 2, 3, 0], [true]),
  (36, [1, 2, 3, 0], [true]),
  (43, [2, 1, 0, 3], [true]),
  (42, [2, 1, 0, 3], [true]),
  (48, [0, 2, 1, 3], [false]),
  (48, [2, 0, 3, 1], [true]),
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
  (17, [0, 1, 2, 3], [false])]

/-- A part of the moves. -/
def setOneMoves₅ : List (ℕ × List Photon × List Bool) := [
  (0, [0, 1, 2, 3], [false]),
  (0, [3, 2, 1, 0], [true]),
  (1, [0, 1, 2, 3], [false]),
  (2, [0, 1, 2, 3], [false]),
  (3, [0, 1, 2, 3], [false]),
  (3, [3, 1, 2, 0], [true]),
  (4, [0, 1, 2, 3], [false]),
  (5, [0, 1, 2, 3], [false]),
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
  (112, [0, 1, 2, 3], [false, false]),
  (113, [0, 1, 2, 3], [false, false])]

/-- A part of the moves. -/
def setOneMoves₆ : List (ℕ × List Photon × List Bool) := [
  (114, [0, 2, 3, 1], [false, false]),
  (115, [0, 2, 1, 3], [false, false]),
  (116, [0, 1, 2, 3], [false, false]),
  (117, [0, 1, 2, 3], [false, false]),
  (118, [0, 1, 2, 3], [false, false]),
  (119, [0, 1, 2, 3], [false, false]),
  (120, [0, 2, 1, 3], [false, false]),
  (121, [0, 2, 1, 3], [false, false]),
  (122, [0, 1, 2, 3], [false, false, false]),
  (123, [0, 1, 2, 3], [false, false, false]),
  (124, [0, 2, 3, 1], [false, false, false, false]),
  (125, [0, 2, 3, 1], [false, false, false]),
  (126, [0, 2, 3, 1], [false, false, false]),
  (127, [0, 3, 1, 2], [false, false, false, false]),
  (128, [0, 1, 2, 3], [false, false]),
  (129, [0, 1, 2, 3], [false, false]),
  (130, [0, 1, 3, 2], [false, false, false]),
  (131, [0, 1, 2, 3], [false, false]),
  (132, [0, 1, 2, 3], [false, false]),
  (133, [0, 1, 3, 2], [false, false, false]),
  (134, [1, 2, 3, 0], [false, false]),
  (135, [1, 2, 3, 0], [false, false]),
  (136, [2, 3, 1, 0], [false, false]),
  (137, [2, 1, 3, 0], [false, false]),
  (138, [1, 2, 3, 0], [false, false]),
  (139, [1, 2, 3, 0], [false, false]),
  (140, [0, 1, 2, 3], [false, false]),
  (141, [0, 1, 2, 3], [false, false]),
  (142, [1, 0, 2, 3], [false, false]),
  (143, [1, 0, 2, 3], [false, false])]

/-- A part of the moves. -/
def setOneMoves₇ : List (ℕ × List Photon × List Bool) := [
  (144, [0, 1, 2, 3], [false, false, false]),
  (145, [0, 1, 2, 3], [false, false, false]),
  (146, [0, 1, 3, 2], [false, false, false, false]),
  (144, [0, 2, 3, 1], [false, false, false]),
  (145, [0, 2, 3, 1], [false, false, false]),
  (146, [0, 3, 1, 2], [false, false, false, false]),
  (147, [0, 1, 2, 3], [false, false, false]),
  (148, [0, 1, 2, 3], [false, false, false]),
  (149, [0, 1, 2, 3], [false, false, false, false]),
  (74, [0, 1, 2, 3], [false, false]),
  (75, [0, 1, 2, 3], [false, false]),
  (76, [0, 2, 3, 1], [false, false]),
  (77, [0, 2, 1, 3], [false, false]),
  (78, [0, 1, 2, 3], [false, false]),
  (79, [0, 1, 2, 3], [false, false]),
  (80, [0, 1, 2, 3], [false, false]),
  (81, [0, 1, 2, 3], [false, false]),
  (82, [0, 2, 1, 3], [false, false]),
  (83, [0, 2, 1, 3], [false, false]),
  (84, [0, 1, 2, 3], [false, false, false]),
  (85, [0, 1, 2, 3], [false, false, false]),
  (86, [0, 2, 3, 1], [false, false, false, false]),
  (87, [0, 2, 3, 1], [false, false, false]),
  (88, [0, 2, 3, 1], [false, false, false]),
  (89, [0, 3, 1, 2], [false, false, false, false]),
  (93, [0, 1, 2, 3], [false, false]),
  (94, [0, 1, 2, 3], [false, false]),
  (95, [0, 1, 3, 2], [false, false, false]),
  (90, [0, 1, 2, 3], [false, false]),
  (91, [0, 1, 2, 3], [false, false])]

/-- A part of the moves. -/
def setOneMoves₈ : List (ℕ × List Photon × List Bool) := [
  (92, [0, 1, 3, 2], [false, false, false]),
  (102, [1, 2, 3, 0], [false, false]),
  (99, [1, 2, 3, 0], [false, false]),
  (103, [2, 3, 1, 0], [false, false]),
  (96, [2, 1, 3, 0], [false, false]),
  (100, [1, 2, 3, 0], [false, false]),
  (97, [1, 2, 3, 0], [false, false]),
  (104, [0, 1, 2, 3], [false, false]),
  (101, [0, 1, 2, 3], [false, false]),
  (105, [1, 0, 2, 3], [false, false]),
  (98, [1, 0, 2, 3], [false, false]),
  (106, [0, 1, 2, 3], [false, false, false]),
  (107, [0, 1, 2, 3], [false, false, false]),
  (108, [0, 1, 3, 2], [false, false, false, false]),
  (106, [0, 2, 3, 1], [false, false, false]),
  (107, [0, 2, 3, 1], [false, false, false]),
  (108, [0, 3, 1, 2], [false, false, false, false]),
  (110, [0, 1, 2, 3], [false, false, false]),
  (109, [0, 1, 2, 3], [false, false, false]),
  (111, [0, 1, 2, 3], [false, false, false, false])]

/-- The moves of the terms of set 1: number of the target, names of the letters, mirror images of
the factors. -/
def setOneMoves : List (ℕ × List Photon × List Bool) := setOneMoves₁ ++ setOneMoves₂ ++
  setOneMoves₃ ++ setOneMoves₄ ++ setOneMoves₅ ++ setOneMoves₆ ++ setOneMoves₇ ++ setOneMoves₈

/-- The moves pass their test. -/
theorem setOneMoves_mergesB :
    mergesB (integerTerms 0) (setOneTerms.map Prod.snd) setOneMoves = true := by decide +kernel

/-- The terms fit their hosts. -/
theorem setOneTerms_fitsHostB :
    (setOneTerms.all fun κ => fitsHostB (hostPhotonBits κ.1) κ.2) = true := by decide +kernel

/-- **The 150 terms stand for set 1.** -/
theorem setOneTerms_representSet : RepresentsSet 0 setOneTerms :=
  RepresentsSet.of_tests setOneMoves_mergesB setOneTerms_fitsHostB

end

end QED.FourLoop.GroupV.Word
