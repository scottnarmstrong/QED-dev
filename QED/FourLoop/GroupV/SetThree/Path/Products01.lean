/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SetThree.Path.Columns
public import QED.FourLoop.GroupV.SetThree.Path.ProductRows
public import QED.FourLoop.GroupV.SetThree.Path.RowFactors
public import QED.FourLoop.GroupV.SetThree.Path.Limits01

/-!
# Products of the rows of the path of set 3 with the change of columns: the rows 0 to 57

The kernel checks for each row that its products with the 438 new columns have the limits of the
table `Limits`, by the test of `RowProducts`. The numbers in a theorem are the bits of a digit, the
number of powers of `z` for which there is room, and the largest power of `d - 4` in the
denominators of the columns.
-/

-- one theorem after the other: together they would need more than 14 GB
set_option Elab.async false

@[expose] public section

namespace QED.FourLoop.GroupV.SetThree.Path.Products

open QED.Algebra.RatCert.Replay RowFactors Columns

theorem products0 :
    checkProducts factors groups 432 165 4 ProductRows.row0 Limits.row0 = true := by
  decide +kernel

theorem products1 :
    checkProducts factors groups 432 82 4 ProductRows.row1 Limits.row1 = true := by
  decide +kernel

theorem products2 :
    checkProducts factors groups 432 131 4 ProductRows.row2 Limits.row2 = true := by
  decide +kernel

theorem products3 :
    checkProducts factors groups 432 131 4 ProductRows.row3 Limits.row3 = true := by
  decide +kernel

theorem products4 :
    checkProducts factors groups 432 82 4 ProductRows.row4 Limits.row4 = true := by
  decide +kernel

theorem products5 :
    checkProducts factors groups 432 82 4 ProductRows.row5 Limits.row5 = true := by
  decide +kernel

theorem products6 :
    checkProducts factors groups 432 95 4 ProductRows.row6 Limits.row6 = true := by
  decide +kernel

theorem products7 :
    checkProducts factors groups 432 118 4 ProductRows.row7 Limits.row7 = true := by
  decide +kernel

theorem products8 :
    checkProducts factors groups 432 92 4 ProductRows.row8 Limits.row8 = true := by
  decide +kernel

theorem products9 :
    checkProducts factors groups 432 95 4 ProductRows.row9 Limits.row9 = true := by
  decide +kernel

theorem products10 :
    checkProducts factors groups 432 96 4 ProductRows.row10 Limits.row10 = true := by
  decide +kernel

theorem products11 :
    checkProducts factors groups 432 93 4 ProductRows.row11 Limits.row11 = true := by
  decide +kernel

theorem products12 :
    checkProducts factors groups 432 89 4 ProductRows.row12 Limits.row12 = true := by
  decide +kernel

theorem products13 :
    checkProducts factors groups 432 82 4 ProductRows.row13 Limits.row13 = true := by
  decide +kernel

theorem products14 :
    checkProducts factors groups 432 100 4 ProductRows.row14 Limits.row14 = true := by
  decide +kernel

theorem products15 :
    checkProducts factors groups 432 82 4 ProductRows.row15 Limits.row15 = true := by
  decide +kernel

theorem products16 :
    checkProducts factors groups 432 82 4 ProductRows.row16 Limits.row16 = true := by
  decide +kernel

theorem products17 :
    checkProducts factors groups 432 82 4 ProductRows.row17 Limits.row17 = true := by
  decide +kernel

theorem products18 :
    checkProducts factors groups 432 95 4 ProductRows.row18 Limits.row18 = true := by
  decide +kernel

theorem products19 :
    checkProducts factors groups 432 107 4 ProductRows.row19 Limits.row19 = true := by
  decide +kernel

theorem products20 :
    checkProducts factors groups 432 82 4 ProductRows.row20 Limits.row20 = true := by
  decide +kernel

theorem products21 :
    checkProducts factors groups 432 97 4 ProductRows.row21 Limits.row21 = true := by
  decide +kernel

theorem products22 :
    checkProducts factors groups 432 82 4 ProductRows.row22 Limits.row22 = true := by
  decide +kernel

theorem products23 :
    checkProducts factors groups 432 82 4 ProductRows.row23 Limits.row23 = true := by
  decide +kernel

theorem products24 :
    checkProducts factors groups 432 82 4 ProductRows.row24 Limits.row24 = true := by
  decide +kernel

theorem products25 :
    checkProducts factors groups 432 108 4 ProductRows.row25 Limits.row25 = true := by
  decide +kernel

theorem products26 :
    checkProducts factors groups 432 101 4 ProductRows.row26 Limits.row26 = true := by
  decide +kernel

theorem products27 :
    checkProducts factors groups 432 100 4 ProductRows.row27 Limits.row27 = true := by
  decide +kernel

theorem products28 :
    checkProducts factors groups 432 98 4 ProductRows.row28 Limits.row28 = true := by
  decide +kernel

theorem products29 :
    checkProducts factors groups 432 82 4 ProductRows.row29 Limits.row29 = true := by
  decide +kernel

theorem products30 :
    checkProducts factors groups 432 86 4 ProductRows.row30 Limits.row30 = true := by
  decide +kernel

theorem products31 :
    checkProducts factors groups 432 94 4 ProductRows.row31 Limits.row31 = true := by
  decide +kernel

theorem products32 :
    checkProducts factors groups 432 82 4 ProductRows.row32 Limits.row32 = true := by
  decide +kernel

theorem products33 :
    checkProducts factors groups 432 82 4 ProductRows.row33 Limits.row33 = true := by
  decide +kernel

theorem products34 :
    checkProducts factors groups 432 90 4 ProductRows.row34 Limits.row34 = true := by
  decide +kernel

theorem products35 :
    checkProducts factors groups 432 82 4 ProductRows.row35 Limits.row35 = true := by
  decide +kernel

theorem products36 :
    checkProducts factors groups 432 82 4 ProductRows.row36 Limits.row36 = true := by
  decide +kernel

theorem products37 :
    checkProducts factors groups 432 82 4 ProductRows.row37 Limits.row37 = true := by
  decide +kernel

theorem products38 :
    checkProducts factors groups 432 82 4 ProductRows.row38 Limits.row38 = true := by
  decide +kernel

theorem products39 :
    checkProducts factors groups 432 97 4 ProductRows.row39 Limits.row39 = true := by
  decide +kernel

theorem products40 :
    checkProducts factors groups 432 98 4 ProductRows.row40 Limits.row40 = true := by
  decide +kernel

theorem products41 :
    checkProducts factors groups 432 82 4 ProductRows.row41 Limits.row41 = true := by
  decide +kernel

theorem products42 :
    checkProducts factors groups 432 91 4 ProductRows.row42 Limits.row42 = true := by
  decide +kernel

theorem products43 :
    checkProducts factors groups 432 113 4 ProductRows.row43 Limits.row43 = true := by
  decide +kernel

theorem products44 :
    checkProducts factors groups 432 103 4 ProductRows.row44 Limits.row44 = true := by
  decide +kernel

theorem products45 :
    checkProducts factors groups 432 101 4 ProductRows.row45 Limits.row45 = true := by
  decide +kernel

theorem products46 :
    checkProducts factors groups 432 93 4 ProductRows.row46 Limits.row46 = true := by
  decide +kernel

theorem products47 :
    checkProducts factors groups 432 82 4 ProductRows.row47 Limits.row47 = true := by
  decide +kernel

theorem products48 :
    checkProducts factors groups 432 108 4 ProductRows.row48 Limits.row48 = true := by
  decide +kernel

theorem products49 :
    checkProducts factors groups 432 82 4 ProductRows.row49 Limits.row49 = true := by
  decide +kernel

theorem products50 :
    checkProducts factors groups 432 82 4 ProductRows.row50 Limits.row50 = true := by
  decide +kernel

theorem products51 :
    checkProducts factors groups 432 82 4 ProductRows.row51 Limits.row51 = true := by
  decide +kernel

theorem products52 :
    checkProducts factors groups 432 82 4 ProductRows.row52 Limits.row52 = true := by
  decide +kernel

theorem products53 :
    checkProducts factors groups 432 97 4 ProductRows.row53 Limits.row53 = true := by
  decide +kernel

theorem products54 :
    checkProducts factors groups 432 98 4 ProductRows.row54 Limits.row54 = true := by
  decide +kernel

theorem products55 :
    checkProducts factors groups 432 121 4 ProductRows.row55 Limits.row55 = true := by
  decide +kernel

theorem products56 :
    checkProducts factors groups 432 120 4 ProductRows.row56 Limits.row56 = true := by
  decide +kernel

theorem products57 :
    checkProducts factors groups 432 122 4 ProductRows.row57 Limits.row57 = true := by
  decide +kernel

end QED.FourLoop.GroupV.SetThree.Path.Products

end
