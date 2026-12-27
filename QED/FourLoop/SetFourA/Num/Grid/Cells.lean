/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.Grid.Rules1
public import QED.FourLoop.SetFourA.Num.Grid.Rules2
public import QED.FourLoop.SetFourA.Num.Grid.Rules3
public import QED.FourLoop.SetFourA.Num.Grid.Rules4
public import QED.Quadrature.ResidualCheck

/-!
# Group IV(a), the sum over the grid: the grid and its pieces

The numbers are written by a script. The kernel tests all of them.
-/

@[expose] public section

set_option Elab.async false

open QED.FourLoop.SetFourA.Num.Eval QED.FourLoop.SetFourA.Num.NodeRule
open QED.FourLoop.SetFourA.Num.NodeRow QED.FourLoop.SetFourA.Num.NodeGrid
open QED.FourLoop.SetFourA.Num.NodePiece QED.FourLoop.SetFourA.Num.NodeChunk

namespace QED.FourLoop.SetFourA.Num.GridData

/-- The Gauss rules of the grid. -/
def gridRules : ℕ → Rule :=
  lookupRule [(3, gaussRule3), (6, gaussRule6), (8, gaussRule8), (11, gaussRule11), (14,
      gaussRule14), (15, gaussRule15), (18, gaussRule18), (19, gaussRule19), (22, gaussRule22), (24,
      gaussRule24), (25, gaussRule25), (26, gaussRule26), (27, gaussRule27), (29, gaussRule29), (30,
      gaussRule30), (32, gaussRule32), (33, gaussRule33), (35, gaussRule35), (36, gaussRule36), (37,
      gaussRule37), (38, gaussRule38), (40, gaussRule40), (42, gaussRule42), (43, gaussRule43), (44,
      gaussRule44), (45, gaussRule45), (46, gaussRule46), (47, gaussRule47), (48, gaussRule48), (49,
      gaussRule49), (50, gaussRule50), (51, gaussRule51), (52, gaussRule52), (53, gaussRule53), (54,
      gaussRule54), (55, gaussRule55), (57, gaussRule57), (59, gaussRule59), (61, gaussRule61), (62,
      gaussRule62), (64, gaussRule64), (66, gaussRule66), (67, gaussRule67), (68, gaussRule68), (69,
      gaussRule69), (70, gaussRule70), (71, gaussRule71), (72, gaussRule72), (76, gaussRule76), (78,
      gaussRule78), (80, gaussRule80), (82, gaussRule82), (84, gaussRule84), (86, gaussRule86),
      (100, gaussRule100), (143, gaussRule143), (185, gaussRule185), (225, gaussRule225), (262,
      gaussRule262), (296, gaussRule296), (328, gaussRule328), (358, gaussRule358), (384,
      gaussRule384), (407, gaussRule407), (428, gaussRule428), (446, gaussRule446)]

/-- The grid. -/
def grid : Grid :=
  gridOf (28507 / 250000) 111 342 [(1, ⟨0, 57, 0, [(.step 0, 36), (.step 1, 32), (.step 2, 29),
      (.step 3, 25), (.step 4, 22), (.step 5, 18), (.step 6, 15), (.step 7, 11), (.step 8, 6),
      (.last 9, 3)]⟩), (5, ⟨0, 57, 0, [(.step 0, 36), (.step 1, 32), (.step 2, 29), (.step 3, 25),
      (.step 4, 22), (.step 5, 18), (.step 6, 15), (.step 7, 11), (.last 8, 8)]⟩), (9, ⟨0, 57, 0,
      [(.step 0, 44), (.step 1, 40), (.step 2, 37), (.step 3, 33), (.step 4, 30), (.step 5, 26),
      (.step 6, 22), (.step 7, 14), (.last 8, 11)]⟩), (14, ⟨0, 57, 0, [(.step 0, 44), (.step 1, 40),
      (.step 2, 37), (.step 3, 33), (.step 4, 30), (.step 5, 26), (.step 6, 22), (.last 7, 19)]⟩),
      (4, ⟨0, 57, 0, [(.step 0, 44), (.step 1, 40), (.step 2, 37), (.step 3, 33), (.step 4, 30),
      (.step 5, 26), (.last 6, 24)]⟩), (10, ⟨0, 57, 0, [(.step 0, 52), (.step 1, 49), (.step 2, 45),
      (.step 3, 42), (.step 4, 38), (.step 5, 30), (.last 6, 27)]⟩), (14, ⟨0, 57, 0, [(.step 0, 52),
      (.step 1, 49), (.step 2, 45), (.step 3, 42), (.step 4, 38), (.last 5, 35)]⟩), (2, ⟨0, 57, 0,
      [(.step 0, 52), (.step 1, 49), (.step 2, 45), (.step 3, 42), (.last 4, 40)]⟩), (12, ⟨0, 57, 0,
      [(.step 0, 61), (.step 1, 57), (.step 2, 54), (.step 3, 46), (.last 4, 43)]⟩), (14, ⟨0, 57, 0,
      [(.step 0, 61), (.step 1, 57), (.step 2, 54), (.last 3, 51)]⟩), (14, ⟨0, 57, 0, [(.step 0,
      69), (.step 1, 62), (.last 2, 59)]⟩), (12, ⟨0, 57, 0, [(.step 0, 69), (.last 1, 67)]⟩), (2,
      ⟨6, 55, 100, [(.step 0, 71), (.last 1, 68)]⟩), (11, ⟨6, 55, 100, [(.last 0, 72)]⟩), (40, ⟨6,
      55, 100, [(.full, 43)]⟩), (26, ⟨9, 55, 143, [(.full, 42)]⟩), (27, ⟨12, 53, 185, [(.full,
      41)]⟩), (26, ⟨15, 52, 225, [(.full, 40)]⟩), (26, ⟨18, 50, 262, [(.full, 39)]⟩), (27, ⟨21, 48,
      296, [(.full, 38)]⟩), (26, ⟨24, 47, 328, [(.full, 36)]⟩), (26, ⟨27, 45, 358, [(.full, 35)]⟩),
      (27, ⟨30, 43, 384, [(.full, 34)]⟩), (26, ⟨33, 42, 407, [(.full, 33)]⟩), (26, ⟨36, 40, 428,
      [(.full, 32)]⟩), (27, ⟨39, 38, 446, [(.full, 31)]⟩)]

/-- The formats of the rows. -/
def rowFormat (D B W T : ℕ) : Format := ⟨D, B, W, 28, 24, 8, T, 100, 2 ^ 108, 120⟩

/-- The shapes number 0 of the grid and their scales. -/
def cellPiece0 : Piece Cell := ⟨⟨false, 0, 57, .step 0, 69⟩, -26, 26⟩

/-- The shapes number 1 of the grid and their scales. -/
def cellPiece1 : Piece Cell := ⟨⟨false, 0, 57, .step 0, 61⟩, -52, 26⟩

/-- The shapes number 2 of the grid and their scales. -/
def cellPiece2 : Piece Cell := ⟨⟨false, 0, 57, .step 0, 52⟩, -78, 26⟩

/-- The shapes number 3 of the grid and their scales. -/
def cellPiece3 : Piece Cell := ⟨⟨false, 0, 57, .step 0, 44⟩, -105, 27⟩

/-- The shapes number 4 of the grid and their scales. -/
def cellPiece4 : Piece Cell := ⟨⟨false, 0, 57, .step 0, 36⟩, -111, 6⟩

/-- The shapes number 5 of the grid and their scales. -/
def cellPiece5 : Piece Cell := ⟨⟨false, 0, 57, .step 1, 62⟩, -26, 14⟩

/-- The shapes number 6 of the grid and their scales. -/
def cellPiece6 : Piece Cell := ⟨⟨false, 0, 57, .step 1, 57⟩, -52, 26⟩

/-- The shapes number 7 of the grid and their scales. -/
def cellPiece7 : Piece Cell := ⟨⟨false, 0, 57, .step 1, 49⟩, -78, 26⟩

/-- The shapes number 8 of the grid and their scales. -/
def cellPiece8 : Piece Cell := ⟨⟨false, 0, 57, .step 1, 40⟩, -105, 27⟩

/-- The shapes number 9 of the grid and their scales. -/
def cellPiece9 : Piece Cell := ⟨⟨false, 0, 57, .step 1, 32⟩, -111, 6⟩

/-- The shapes number 10 of the grid and their scales. -/
def cellPiece10 : Piece Cell := ⟨⟨false, 0, 57, .step 2, 54⟩, -52, 26⟩

/-- The shapes number 11 of the grid and their scales. -/
def cellPiece11 : Piece Cell := ⟨⟨false, 0, 57, .step 2, 45⟩, -78, 26⟩

/-- The shapes number 12 of the grid and their scales. -/
def cellPiece12 : Piece Cell := ⟨⟨false, 0, 57, .step 2, 37⟩, -105, 27⟩

/-- The shapes number 13 of the grid and their scales. -/
def cellPiece13 : Piece Cell := ⟨⟨false, 0, 57, .step 2, 29⟩, -111, 6⟩

/-- The shapes number 14 of the grid and their scales. -/
def cellPiece14 : Piece Cell := ⟨⟨false, 0, 57, .step 3, 46⟩, -52, 12⟩

/-- The shapes number 15 of the grid and their scales. -/
def cellPiece15 : Piece Cell := ⟨⟨false, 0, 57, .step 3, 42⟩, -78, 26⟩

/-- The shapes number 16 of the grid and their scales. -/
def cellPiece16 : Piece Cell := ⟨⟨false, 0, 57, .step 3, 33⟩, -105, 27⟩

/-- The shapes number 17 of the grid and their scales. -/
def cellPiece17 : Piece Cell := ⟨⟨false, 0, 57, .step 3, 25⟩, -111, 6⟩

/-- The shapes number 18 of the grid and their scales. -/
def cellPiece18 : Piece Cell := ⟨⟨false, 0, 57, .step 4, 38⟩, -78, 24⟩

/-- The shapes number 19 of the grid and their scales. -/
def cellPiece19 : Piece Cell := ⟨⟨false, 0, 57, .step 4, 30⟩, -105, 27⟩

/-- The shapes number 20 of the grid and their scales. -/
def cellPiece20 : Piece Cell := ⟨⟨false, 0, 57, .step 4, 22⟩, -111, 6⟩

/-- The shapes number 21 of the grid and their scales. -/
def cellPiece21 : Piece Cell := ⟨⟨false, 0, 57, .step 5, 30⟩, -78, 10⟩

/-- The shapes number 22 of the grid and their scales. -/
def cellPiece22 : Piece Cell := ⟨⟨false, 0, 57, .step 5, 26⟩, -105, 27⟩

/-- The shapes number 23 of the grid and their scales. -/
def cellPiece23 : Piece Cell := ⟨⟨false, 0, 57, .step 5, 18⟩, -111, 6⟩

/-- The shapes number 24 of the grid and their scales. -/
def cellPiece24 : Piece Cell := ⟨⟨false, 0, 57, .step 6, 22⟩, -105, 23⟩

/-- The shapes number 25 of the grid and their scales. -/
def cellPiece25 : Piece Cell := ⟨⟨false, 0, 57, .step 6, 15⟩, -111, 6⟩

/-- The shapes number 26 of the grid and their scales. -/
def cellPiece26 : Piece Cell := ⟨⟨false, 0, 57, .step 7, 14⟩, -105, 9⟩

/-- The shapes number 27 of the grid and their scales. -/
def cellPiece27 : Piece Cell := ⟨⟨false, 0, 57, .step 7, 11⟩, -111, 6⟩

/-- The shapes number 28 of the grid and their scales. -/
def cellPiece28 : Piece Cell := ⟨⟨false, 0, 57, .step 8, 6⟩, -111, 1⟩

/-- The shapes number 29 of the grid and their scales. -/
def cellPiece29 : Piece Cell := ⟨⟨false, 0, 57, .last 1, 67⟩, -12, 12⟩

/-- The shapes number 30 of the grid and their scales. -/
def cellPiece30 : Piece Cell := ⟨⟨false, 0, 57, .last 2, 59⟩, -26, 14⟩

/-- The shapes number 31 of the grid and their scales. -/
def cellPiece31 : Piece Cell := ⟨⟨false, 0, 57, .last 3, 51⟩, -40, 14⟩

/-- The shapes number 32 of the grid and their scales. -/
def cellPiece32 : Piece Cell := ⟨⟨false, 0, 57, .last 4, 43⟩, -52, 12⟩

/-- The shapes number 33 of the grid and their scales. -/
def cellPiece33 : Piece Cell := ⟨⟨false, 0, 57, .last 4, 40⟩, -54, 2⟩

/-- The shapes number 34 of the grid and their scales. -/
def cellPiece34 : Piece Cell := ⟨⟨false, 0, 57, .last 5, 35⟩, -68, 14⟩

/-- The shapes number 35 of the grid and their scales. -/
def cellPiece35 : Piece Cell := ⟨⟨false, 0, 57, .last 6, 27⟩, -78, 10⟩

/-- The shapes number 36 of the grid and their scales. -/
def cellPiece36 : Piece Cell := ⟨⟨false, 0, 57, .last 6, 24⟩, -82, 4⟩

/-- The shapes number 37 of the grid and their scales. -/
def cellPiece37 : Piece Cell := ⟨⟨false, 0, 57, .last 7, 19⟩, -96, 14⟩

/-- The shapes number 38 of the grid and their scales. -/
def cellPiece38 : Piece Cell := ⟨⟨false, 0, 57, .last 8, 11⟩, -105, 9⟩

/-- The shapes number 39 of the grid and their scales. -/
def cellPiece39 : Piece Cell := ⟨⟨false, 0, 57, .last 8, 8⟩, -110, 5⟩

/-- The shapes number 40 of the grid and their scales. -/
def cellPiece40 : Piece Cell := ⟨⟨false, 0, 57, .last 9, 3⟩, -111, 1⟩

/-- The shapes number 41 of the grid and their scales. -/
def cellPiece41 : Piece Cell := ⟨⟨false, 6, 55, .full, 43⟩, 13, 40⟩

/-- The shapes number 42 of the grid and their scales. -/
def cellPiece42 : Piece Cell := ⟨⟨true, 6, 100, .full, 43⟩, 13, 40⟩

/-- The shapes number 43 of the grid and their scales. -/
def cellPiece43 : Piece Cell := ⟨⟨false, 6, 55, .step 0, 71⟩, 0, 2⟩

/-- The shapes number 44 of the grid and their scales. -/
def cellPiece44 : Piece Cell := ⟨⟨true, 6, 100, .step 0, 71⟩, 0, 2⟩

/-- The shapes number 45 of the grid and their scales. -/
def cellPiece45 : Piece Cell := ⟨⟨false, 6, 55, .last 0, 72⟩, 2, 11⟩

/-- The shapes number 46 of the grid and their scales. -/
def cellPiece46 : Piece Cell := ⟨⟨true, 6, 100, .last 0, 72⟩, 2, 11⟩

/-- The shapes number 47 of the grid and their scales. -/
def cellPiece47 : Piece Cell := ⟨⟨false, 6, 55, .last 1, 68⟩, 0, 2⟩

/-- The shapes number 48 of the grid and their scales. -/
def cellPiece48 : Piece Cell := ⟨⟨true, 6, 100, .last 1, 68⟩, 0, 2⟩

/-- The shapes number 49 of the grid and their scales. -/
def cellPiece49 : Piece Cell := ⟨⟨false, 9, 55, .full, 42⟩, 53, 26⟩

/-- The shapes number 50 of the grid and their scales. -/
def cellPiece50 : Piece Cell := ⟨⟨true, 9, 143, .full, 42⟩, 53, 26⟩

/-- The shapes number 51 of the grid and their scales. -/
def cellPiece51 : Piece Cell := ⟨⟨false, 12, 53, .full, 41⟩, 79, 27⟩

/-- The shapes number 52 of the grid and their scales. -/
def cellPiece52 : Piece Cell := ⟨⟨true, 12, 185, .full, 41⟩, 79, 27⟩

/-- The shapes number 53 of the grid and their scales. -/
def cellPiece53 : Piece Cell := ⟨⟨false, 15, 52, .full, 40⟩, 106, 26⟩

/-- The shapes number 54 of the grid and their scales. -/
def cellPiece54 : Piece Cell := ⟨⟨true, 15, 225, .full, 40⟩, 106, 26⟩

/-- The shapes number 55 of the grid and their scales. -/
def cellPiece55 : Piece Cell := ⟨⟨false, 18, 50, .full, 39⟩, 132, 26⟩

/-- The shapes number 56 of the grid and their scales. -/
def cellPiece56 : Piece Cell := ⟨⟨true, 18, 262, .full, 39⟩, 132, 26⟩

/-- The shapes number 57 of the grid and their scales. -/
def cellPiece57 : Piece Cell := ⟨⟨false, 21, 48, .full, 38⟩, 158, 27⟩

/-- The shapes number 58 of the grid and their scales. -/
def cellPiece58 : Piece Cell := ⟨⟨true, 21, 296, .full, 38⟩, 158, 27⟩

/-- The shapes number 59 of the grid and their scales. -/
def cellPiece59 : Piece Cell := ⟨⟨false, 24, 47, .full, 36⟩, 185, 26⟩

/-- The shapes number 60 of the grid and their scales. -/
def cellPiece60 : Piece Cell := ⟨⟨true, 24, 328, .full, 36⟩, 185, 26⟩

/-- The shapes number 61 of the grid and their scales. -/
def cellPiece61 : Piece Cell := ⟨⟨false, 27, 45, .full, 35⟩, 211, 26⟩

/-- The shapes number 62 of the grid and their scales. -/
def cellPiece62 : Piece Cell := ⟨⟨true, 27, 358, .full, 35⟩, 211, 26⟩

/-- The shapes number 63 of the grid and their scales. -/
def cellPiece63 : Piece Cell := ⟨⟨false, 30, 43, .full, 34⟩, 237, 27⟩

/-- The shapes number 64 of the grid and their scales. -/
def cellPiece64 : Piece Cell := ⟨⟨true, 30, 384, .full, 34⟩, 237, 27⟩

/-- The shapes number 65 of the grid and their scales. -/
def cellPiece65 : Piece Cell := ⟨⟨false, 33, 42, .full, 33⟩, 264, 26⟩

/-- The shapes number 66 of the grid and their scales. -/
def cellPiece66 : Piece Cell := ⟨⟨true, 33, 407, .full, 33⟩, 264, 26⟩

/-- The shapes number 67 of the grid and their scales. -/
def cellPiece67 : Piece Cell := ⟨⟨false, 36, 40, .full, 32⟩, 290, 26⟩

/-- The shapes number 68 of the grid and their scales. -/
def cellPiece68 : Piece Cell := ⟨⟨true, 36, 428, .full, 32⟩, 290, 26⟩

/-- The shapes number 69 of the grid and their scales. -/
def cellPiece69 : Piece Cell := ⟨⟨false, 39, 38, .full, 31⟩, 316, 27⟩

/-- The shapes number 70 of the grid and their scales. -/
def cellPiece70 : Piece Cell := ⟨⟨true, 39, 446, .full, 31⟩, 316, 27⟩

/-- Bounds for the sum over neighbouring shapes of a piece. -/
abbrev RowSum (p : Piece Cell) (s u lo hi : ℕ) : Prop :=
  Between 100 (2 ^ 108) (shapeTerm gridRules ((28507 : ℕ) / (250000 : ℕ)) p) s u lo hi

/-- The pieces of the grid. -/
def gridPieces : List (Piece Cell) :=
  [cellPiece0, cellPiece1, cellPiece2, cellPiece3, cellPiece4, cellPiece5, cellPiece6, cellPiece7,
      cellPiece8, cellPiece9, cellPiece10, cellPiece11, cellPiece12, cellPiece13, cellPiece14,
      cellPiece15, cellPiece16, cellPiece17, cellPiece18, cellPiece19, cellPiece20, cellPiece21,
      cellPiece22, cellPiece23, cellPiece24, cellPiece25, cellPiece26, cellPiece27, cellPiece28,
      cellPiece29, cellPiece30, cellPiece31, cellPiece32, cellPiece33, cellPiece34, cellPiece35,
      cellPiece36, cellPiece37, cellPiece38, cellPiece39, cellPiece40, cellPiece41, cellPiece42,
      cellPiece43, cellPiece44, cellPiece45, cellPiece46, cellPiece47, cellPiece48, cellPiece49,
      cellPiece50, cellPiece51, cellPiece52, cellPiece53, cellPiece54, cellPiece55, cellPiece56,
      cellPiece57, cellPiece58, cellPiece59, cellPiece60, cellPiece61, cellPiece62, cellPiece63,
      cellPiece64, cellPiece65, cellPiece66, cellPiece67, cellPiece68, cellPiece69, cellPiece70]

theorem gridPieces_ok : piecesOk grid.left grid.right (fun k => cells (grid.shape k)) gridPieces =
    true := by
  decide +kernel

theorem gridRule3_fits : IsRule 3 (gridRules 3).node (gridRules 3).weight (1 / 10 ^ 43) :=
  gaussRule3_fits

theorem gridRule6_fits : IsRule 6 (gridRules 6).node (gridRules 6).weight (1 / 10 ^ 43) :=
  gaussRule6_fits

theorem gridRule8_fits : IsRule 8 (gridRules 8).node (gridRules 8).weight (1 / 10 ^ 43) :=
  gaussRule8_fits

theorem gridRule11_fits : IsRule 11 (gridRules 11).node (gridRules 11).weight (1 / 10 ^ 43) :=
  gaussRule11_fits

theorem gridRule14_fits : IsRule 14 (gridRules 14).node (gridRules 14).weight (1 / 10 ^ 43) :=
  gaussRule14_fits

theorem gridRule15_fits : IsRule 15 (gridRules 15).node (gridRules 15).weight (1 / 10 ^ 43) :=
  gaussRule15_fits

theorem gridRule18_fits : IsRule 18 (gridRules 18).node (gridRules 18).weight (1 / 10 ^ 43) :=
  gaussRule18_fits

theorem gridRule19_fits : IsRule 19 (gridRules 19).node (gridRules 19).weight (1 / 10 ^ 43) :=
  gaussRule19_fits

theorem gridRule22_fits : IsRule 22 (gridRules 22).node (gridRules 22).weight (1 / 10 ^ 43) :=
  gaussRule22_fits

theorem gridRule24_fits : IsRule 24 (gridRules 24).node (gridRules 24).weight (1 / 10 ^ 43) :=
  gaussRule24_fits

theorem gridRule25_fits : IsRule 25 (gridRules 25).node (gridRules 25).weight (1 / 10 ^ 43) :=
  gaussRule25_fits

theorem gridRule26_fits : IsRule 26 (gridRules 26).node (gridRules 26).weight (1 / 10 ^ 43) :=
  gaussRule26_fits

theorem gridRule27_fits : IsRule 27 (gridRules 27).node (gridRules 27).weight (1 / 10 ^ 43) :=
  gaussRule27_fits

theorem gridRule29_fits : IsRule 29 (gridRules 29).node (gridRules 29).weight (1 / 10 ^ 43) :=
  gaussRule29_fits

theorem gridRule30_fits : IsRule 30 (gridRules 30).node (gridRules 30).weight (1 / 10 ^ 43) :=
  gaussRule30_fits

theorem gridRule32_fits : IsRule 32 (gridRules 32).node (gridRules 32).weight (1 / 10 ^ 43) :=
  gaussRule32_fits

theorem gridRule33_fits : IsRule 33 (gridRules 33).node (gridRules 33).weight (1 / 10 ^ 43) :=
  gaussRule33_fits

theorem gridRule35_fits : IsRule 35 (gridRules 35).node (gridRules 35).weight (1 / 10 ^ 43) :=
  gaussRule35_fits

theorem gridRule36_fits : IsRule 36 (gridRules 36).node (gridRules 36).weight (1 / 10 ^ 43) :=
  gaussRule36_fits

theorem gridRule37_fits : IsRule 37 (gridRules 37).node (gridRules 37).weight (1 / 10 ^ 43) :=
  gaussRule37_fits

theorem gridRule38_fits : IsRule 38 (gridRules 38).node (gridRules 38).weight (1 / 10 ^ 43) :=
  gaussRule38_fits

theorem gridRule40_fits : IsRule 40 (gridRules 40).node (gridRules 40).weight (1 / 10 ^ 43) :=
  gaussRule40_fits

theorem gridRule42_fits : IsRule 42 (gridRules 42).node (gridRules 42).weight (1 / 10 ^ 43) :=
  gaussRule42_fits

theorem gridRule43_fits : IsRule 43 (gridRules 43).node (gridRules 43).weight (1 / 10 ^ 43) :=
  gaussRule43_fits

theorem gridRule44_fits : IsRule 44 (gridRules 44).node (gridRules 44).weight (1 / 10 ^ 43) :=
  gaussRule44_fits

theorem gridRule45_fits : IsRule 45 (gridRules 45).node (gridRules 45).weight (1 / 10 ^ 43) :=
  gaussRule45_fits

theorem gridRule46_fits : IsRule 46 (gridRules 46).node (gridRules 46).weight (1 / 10 ^ 43) :=
  gaussRule46_fits

theorem gridRule47_fits : IsRule 47 (gridRules 47).node (gridRules 47).weight (1 / 10 ^ 43) :=
  gaussRule47_fits

theorem gridRule48_fits : IsRule 48 (gridRules 48).node (gridRules 48).weight (1 / 10 ^ 43) :=
  gaussRule48_fits

theorem gridRule49_fits : IsRule 49 (gridRules 49).node (gridRules 49).weight (1 / 10 ^ 43) :=
  gaussRule49_fits

theorem gridRule50_fits : IsRule 50 (gridRules 50).node (gridRules 50).weight (1 / 10 ^ 43) :=
  gaussRule50_fits

theorem gridRule51_fits : IsRule 51 (gridRules 51).node (gridRules 51).weight (1 / 10 ^ 43) :=
  gaussRule51_fits

theorem gridRule52_fits : IsRule 52 (gridRules 52).node (gridRules 52).weight (1 / 10 ^ 43) :=
  gaussRule52_fits

theorem gridRule53_fits : IsRule 53 (gridRules 53).node (gridRules 53).weight (1 / 10 ^ 43) :=
  gaussRule53_fits

theorem gridRule54_fits : IsRule 54 (gridRules 54).node (gridRules 54).weight (1 / 10 ^ 43) :=
  gaussRule54_fits

theorem gridRule55_fits : IsRule 55 (gridRules 55).node (gridRules 55).weight (1 / 10 ^ 43) :=
  gaussRule55_fits

theorem gridRule57_fits : IsRule 57 (gridRules 57).node (gridRules 57).weight (1 / 10 ^ 43) :=
  gaussRule57_fits

theorem gridRule59_fits : IsRule 59 (gridRules 59).node (gridRules 59).weight (1 / 10 ^ 43) :=
  gaussRule59_fits

theorem gridRule61_fits : IsRule 61 (gridRules 61).node (gridRules 61).weight (1 / 10 ^ 43) :=
  gaussRule61_fits

theorem gridRule62_fits : IsRule 62 (gridRules 62).node (gridRules 62).weight (1 / 10 ^ 43) :=
  gaussRule62_fits

theorem gridRule64_fits : IsRule 64 (gridRules 64).node (gridRules 64).weight (1 / 10 ^ 43) :=
  gaussRule64_fits

theorem gridRule66_fits : IsRule 66 (gridRules 66).node (gridRules 66).weight (1 / 10 ^ 43) :=
  gaussRule66_fits

theorem gridRule67_fits : IsRule 67 (gridRules 67).node (gridRules 67).weight (1 / 10 ^ 43) :=
  gaussRule67_fits

theorem gridRule68_fits : IsRule 68 (gridRules 68).node (gridRules 68).weight (1 / 10 ^ 43) :=
  gaussRule68_fits

theorem gridRule69_fits : IsRule 69 (gridRules 69).node (gridRules 69).weight (1 / 10 ^ 43) :=
  gaussRule69_fits

theorem gridRule70_fits : IsRule 70 (gridRules 70).node (gridRules 70).weight (1 / 10 ^ 43) :=
  gaussRule70_fits

theorem gridRule71_fits : IsRule 71 (gridRules 71).node (gridRules 71).weight (1 / 10 ^ 43) :=
  gaussRule71_fits

theorem gridRule72_fits : IsRule 72 (gridRules 72).node (gridRules 72).weight (1 / 10 ^ 43) :=
  gaussRule72_fits

theorem gridRule76_fits : IsRule 76 (gridRules 76).node (gridRules 76).weight (1 / 10 ^ 43) :=
  gaussRule76_fits

theorem gridRule78_fits : IsRule 78 (gridRules 78).node (gridRules 78).weight (1 / 10 ^ 43) :=
  gaussRule78_fits

theorem gridRule80_fits : IsRule 80 (gridRules 80).node (gridRules 80).weight (1 / 10 ^ 43) :=
  gaussRule80_fits

theorem gridRule82_fits : IsRule 82 (gridRules 82).node (gridRules 82).weight (1 / 10 ^ 43) :=
  gaussRule82_fits

theorem gridRule84_fits : IsRule 84 (gridRules 84).node (gridRules 84).weight (1 / 10 ^ 43) :=
  gaussRule84_fits

theorem gridRule86_fits : IsRule 86 (gridRules 86).node (gridRules 86).weight (1 / 10 ^ 43) :=
  gaussRule86_fits

theorem gridRule100_fits : IsRule 100 (gridRules 100).node (gridRules 100).weight (1 / 10 ^ 43) :=
  gaussRule100_fits

theorem gridRule143_fits : IsRule 143 (gridRules 143).node (gridRules 143).weight (1 / 10 ^ 43) :=
  gaussRule143_fits

theorem gridRule185_fits : IsRule 185 (gridRules 185).node (gridRules 185).weight (1 / 10 ^ 43) :=
  gaussRule185_fits

theorem gridRule225_fits : IsRule 225 (gridRules 225).node (gridRules 225).weight (1 / 10 ^ 43) :=
  gaussRule225_fits

theorem gridRule262_fits : IsRule 262 (gridRules 262).node (gridRules 262).weight (1 / 10 ^ 43) :=
  gaussRule262_fits

theorem gridRule296_fits : IsRule 296 (gridRules 296).node (gridRules 296).weight (1 / 10 ^ 43) :=
  gaussRule296_fits

theorem gridRule328_fits : IsRule 328 (gridRules 328).node (gridRules 328).weight (1 / 10 ^ 43) :=
  gaussRule328_fits

theorem gridRule358_fits : IsRule 358 (gridRules 358).node (gridRules 358).weight (1 / 10 ^ 43) :=
  gaussRule358_fits

theorem gridRule384_fits : IsRule 384 (gridRules 384).node (gridRules 384).weight (1 / 10 ^ 43) :=
  gaussRule384_fits

theorem gridRule407_fits : IsRule 407 (gridRules 407).node (gridRules 407).weight (1 / 10 ^ 43) :=
  gaussRule407_fits

theorem gridRule428_fits : IsRule 428 (gridRules 428).node (gridRules 428).weight (1 / 10 ^ 43) :=
  gaussRule428_fits

theorem gridRule446_fits : IsRule 446 (gridRules 446).node (gridRules 446).weight (1 / 10 ^ 43) :=
  gaussRule446_fits

theorem gridRules_fit : (family gridRules).Fits grid ((1 / 10 ^ 43 : ℚ) : ℝ) := by
  have h := family_fits (F := gridRules) (g := grid) (δ := 1 / 10 ^ 43)
    (O := [3, 6, 8, 11, 14, 15, 18, 19, 22, 24, 25, 26, 27, 29, 30, 32, 33, 35, 36, 37, 38, 40, 42,
        43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 57, 59, 61, 62, 64, 66, 67, 68, 69, 70,
        71, 72, 76, 78, 80, 82, 84, 86, 100, 143, 185, 225, 262, 296, 328, 358, 384, 407, 428, 446])
        rfl (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨gridRule3_fits, gridRule6_fits, gridRule8_fits, gridRule11_fits, gridRule14_fits,
        gridRule15_fits, gridRule18_fits, gridRule19_fits, gridRule22_fits, gridRule24_fits,
        gridRule25_fits, gridRule26_fits, gridRule27_fits, gridRule29_fits, gridRule30_fits,
        gridRule32_fits, gridRule33_fits, gridRule35_fits, gridRule36_fits, gridRule37_fits,
        gridRule38_fits, gridRule40_fits, gridRule42_fits, gridRule43_fits, gridRule44_fits,
        gridRule45_fits, gridRule46_fits, gridRule47_fits, gridRule48_fits, gridRule49_fits,
        gridRule50_fits, gridRule51_fits, gridRule52_fits, gridRule53_fits, gridRule54_fits,
        gridRule55_fits, gridRule57_fits, gridRule59_fits, gridRule61_fits, gridRule62_fits,
        gridRule64_fits, gridRule66_fits, gridRule67_fits, gridRule68_fits, gridRule69_fits,
        gridRule70_fits, gridRule71_fits, gridRule72_fits, gridRule76_fits, gridRule78_fits,
        gridRule80_fits, gridRule82_fits, gridRule84_fits, gridRule86_fits, gridRule100_fits,
        gridRule143_fits, gridRule185_fits, gridRule225_fits, gridRule262_fits, gridRule296_fits,
        gridRule328_fits, gridRule358_fits, gridRule384_fits, gridRule407_fits, gridRule428_fits,
        gridRule446_fits⟩) (by decide +kernel)
  push_cast
  exact h

end QED.FourLoop.SetFourA.Num.GridData
