/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.RedSlopeA
public import QED.FourLoop.SetOneD.Num.RedSlopeB
public import QED.FourLoop.SetOneD.Num.RedSlopeC
public import QED.FourLoop.SetOneD.Num.RedSlopeD
public import QED.FourLoop.SetOneD.Num.RedSumsA
public import QED.FourLoop.SetOneD.Num.RedSumsB
public import QED.FourLoop.SetOneD.Num.RedSystem

/-!
# The reduction: the data together

The matrices of the reduction, put together from the lists of the data files.
-/

@[expose] public section

namespace QED.FourLoop.QuenchedLoop.Num.Red

/-- The derivatives of the masters. -/
def slopes : List (List Ent) := [slope0, slope1, slope2,
  slope3, slope4, slope5, slope6, slope7, slope8, slope9, slope10, slope11, slope12, slope13,
  slope14, slope15, slope16, slope17, slope18, slope19, slope20, slope21, slope22, slope23,
  slope24, slope25, slope26, slope27, slope28, slope29, slope30, slope31, slope32, slope33,
  slope34, slope35, slope36, slope37]

/-- The four sums of `bareLoop` in terms of the masters. -/
def sums : List (List Ent) := [sums0,
  sums1, sums2, sums3]

/-- The factors of the four sums without the last limit, times `32 t ^ 2 (t + 1) ^ 2`. -/
def chi
  : List (List (List ℤ)) := [[[], [], [32], [64], [32]], [[], [48], [64], [16]], [[72], [48],
  [8]], [[36], [27], [-54], [-45]]]

/-- A row of the matrix with the term proportional to `t` in the column 2. -/
def withT (l : List ℤ) : List (List ℤ) → List (List (List ℤ))
  | a :: b :: c :: r => [a] :: [b] :: [c, l] :: r.map fun x => [x]
  | _ => []

/-- The data of the closed system for the kernel. -/
def system : Sys where
  F := fac
  dk := 192
  de := [0, 3, 1, 1, 3, 1, 2, 1, 1, 1, 0, 0, 0, 0, 0, 1]
  dm := slopes
  qk := 442368
  qe := [0, 4, 3, 2, 4]
  q := qOut
  U := combNum
  bk := aCon
  be := aExp.map (0 :: ·)
  bm := List.zipWith withT aLam aNum

end QED.FourLoop.QuenchedLoop.Num.Red
