/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.FinalA
public import QED.FourLoop.SetThree.Num.System.Key
public import QED.FourLoop.SetThree.Num.System.DataC0
public import QED.FourLoop.SetThree.Num.System.DataC1
public import QED.FourLoop.SetThree.Num.System.DataC2
public import QED.FourLoop.SetThree.Num.System.DataC3
public import QED.FourLoop.SetThree.Num.System.DataC4
public import QED.FourLoop.SetThree.Num.System.DataC5
public import QED.FourLoop.SetThree.Num.System.DataC6
public import QED.FourLoop.SetThree.Num.System.DataC7
public import QED.FourLoop.SetThree.Num.System.DataC8
public import QED.FourLoop.SetThree.Num.System.DataC9
public import QED.FourLoop.SetThree.Num.System.DataC10
public import QED.FourLoop.SetThree.Num.System.DataD0
public import QED.FourLoop.SetThree.Num.System.DataD1
public import QED.FourLoop.SetThree.Num.System.DataD2
public import QED.FourLoop.SetThree.Num.System.DataB0
public import QED.FourLoop.SetThree.Num.System.DataB1
public import QED.FourLoop.SetThree.Num.System.DataV

/-!
# The closed system of group III: the data

The masters are listed in `keyList`. All masters are finite at `d = 4`.
-/

@[expose] public section


namespace QED.FourLoop.SetThree.Num.System

/-- The orders of the poles of the coefficients. -/
def depths : List ℕ := [0, 2, 2, 2, 2, 1, 1, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
  2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 1, 1, 2, 1, 1, 0, 1, 1, 1, 2, 2, 1,
  1, 2, 2, 2, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 1, 1, 1, 0, 1, 0, 1,
  1, 1, 1, 1, 1]

/-- **The closed system.** There are 50 functions of 91 masters. The function `0` is the vertex.
Three start rows are the functions `1`, `3` and `6`: each of them is a rational multiple of one
master without a massive photon. The row at infinity says that `F₇ + 54 F₄ - 48 F₅` tends to zero.
    -/
noncomputable def data : SysData where
  m := 91
  n := 50
  J := 3
  key := key
  order _ := 0
  depth a := depths.getD a 0
  i₀ := 0
  bad := {1, 2, 4, 6, 16}
  sing := {1, 4, 16}
  F := Final.fac
  dk := 192
  κ := 0
  de := [4, 1, 3, 5, 1]
  dm := [dRow0, dRow1, dRow2, dRow3, dRow4, dRow5, dRow6, dRow7, dRow8, dRow9, dRow10, dRow11,
    dRow12, dRow13, dRow14, dRow15, dRow16, dRow17, dRow18, dRow19, dRow20, dRow21, dRow22,
    dRow23, dRow24, dRow25, dRow26, dRow27, dRow28, dRow29, dRow30, dRow31, dRow32, dRow33,
    dRow34, dRow35, dRow36, dRow37, dRow38, dRow39, dRow40, dRow41, dRow42, dRow43, dRow44,
    dRow45, dRow46, dRow47, dRow48, dRow49, dRow50, dRow51, dRow52, dRow53, dRow54, dRow55,
    dRow56, dRow57, dRow58, dRow59, dRow60, dRow61, dRow62, dRow63, dRow64, dRow65, dRow66,
    dRow67, dRow68, dRow69, dRow70, dRow71, dRow72, dRow73, dRow74, dRow75, dRow76, dRow77,
    dRow78, dRow79, dRow80, dRow81, dRow82, dRow83, dRow84, dRow85, dRow86, dRow87, dRow88,
    dRow89, dRow90]
  τ := 2
  qk := 555489469309249736110080
  qe := [3, 2, 3, 4, 0]
  q := [[0, 0, 0, -1137642433145343459553443840, 5119390949154045567990497280,
    -9812165985878587338648453120, 10523192506594427000869355520, -6972503818769702687653724160,
    2966313766111393590827827200, -812125604130123114192936960, 138316877858003184291409920,
    -13331747263421993666641920, 555489469309249736110080]]
  U := [cRow0, cRow1, cRow2, cRow3, cRow4, cRow5, cRow6, cRow7, cRow8, cRow9, cRow10, cRow11,
    cRow12, cRow13, cRow14, cRow15, cRow16, cRow17, cRow18, cRow19, cRow20, cRow21, cRow22,
    cRow23, cRow24, cRow25, cRow26, cRow27, cRow28, cRow29, cRow30, cRow31, cRow32, cRow33,
    cRow34, cRow35, cRow36, cRow37, cRow38, cRow39, cRow40, cRow41, cRow42, cRow43, cRow44,
    cRow45, cRow46, cRow47, cRow48, cRow49]
  bk := [29450146682880, 1, 1, 1, 1, 1, 1, 704, 14784, 14784, 2, 145711104, 692110653301760,
    14180270720, 2, 8, 1, 12, 24, 1, 77, 4, 1232, 12, 322278880, 1289115520, 9856, 4928,
    14180270720, 4928, 4, 375934648320, 23313776640, 1, 8, 1, 8, 1110179840, 314735984640,
    1503738593280, 105595931431624428748800, 34970664960, 27067294679040, 1125041262428160,
    9022431559680, 27067294679040, 13533647339520, 39058145280, 39706675832183253864284160,
    794133516643665077285683200]
  be := [[3, 5, 3, 6, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0,
    0, 0, 0, 0], [0, 0, 0, 0, 0], [2, 0, 0, 0, 0], [2, 0, 0, 0, 0], [0, 0, 0, 0, 0], [1, 0, 0, 1,
    0], [3, 0, 2, 2, 0], [1, 0, 2, 1, 0], [1, 0, 0, 1, 0], [1, 0, 0, 1, 0], [1, 0, 0, 0, 0], [1,
    0, 0, 1, 0], [1, 0, 0, 0, 0], [1, 0, 0, 0, 0], [1, 0, 0, 1, 0], [1, 0, 0, 2, 0], [1, 0, 0, 0,
    0], [1, 0, 0, 1, 0], [1, 0, 0, 0, 0], [1, 0, 0, 2, 0], [1, 0, 2, 1, 0], [2, 0, 0, 1, 0], [2,
    0, 0, 1, 0], [1, 0, 2, 1, 0], [2, 0, 0, 1, 0], [2, 0, 0, 1, 0], [3, 0, 2, 2, 0], [2, 1, 1, 1,
    0], [1, 0, 0, 1, 1], [1, 0, 0, 0, 1], [1, 0, 0, 1, 1], [1, 0, 0, 0, 1], [2, 0, 1, 1, 0], [2,
    0, 1, 2, 0], [2, 0, 2, 2, 0], [3, 1, 4, 3, 0], [2, 0, 3, 3, 1], [3, 0, 3, 5, 1], [2, 0, 3, 3,
    1], [3, 0, 3, 5, 1], [3, 0, 3, 5, 1], [3, 0, 3, 5, 1], [2, 0, 3, 4, 0], [4, 1, 4, 5, 1], [4,
    1, 4, 5, 1]]
  bm := [bRow0, bRow1, bRow2, bRow3, bRow4, bRow5, bRow6, bRow7, bRow8, bRow9, bRow10, bRow11,
    bRow12, bRow13, bRow14, bRow15, bRow16, bRow17, bRow18, bRow19, bRow20, bRow21, bRow22,
    bRow23, bRow24, bRow25, bRow26, bRow27, bRow28, bRow29, bRow30, bRow31, bRow32, bRow33,
    bRow34, bRow35, bRow36, bRow37, bRow38, bRow39, bRow40, bRow41, bRow42, bRow43, bRow44,
    bRow45, bRow46, bRow47, bRow48, bRow49]
  ak := Final.ak
  ae := Final.ae
  am := Final.am
  rk := 9
  re := [3, 2, 3, 4, 0]
  rm := vertexRow0
  lk := [1, 1, 1]
  le := [[], [], []]
  lm := [[[], [[1]]], [[], [], [], [[1]]], [[], [], [], [], [], [], [[1]]]]
  qm := [cRow1, cRow3, cRow6]
  fm := [0, 0, 0, 0, 54, -48, 0, 1]

end QED.FourLoop.SetThree.Num.System

end
