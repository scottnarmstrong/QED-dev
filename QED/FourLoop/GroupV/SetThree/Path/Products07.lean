/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SetThree.Path.Columns
public import QED.FourLoop.GroupV.SetThree.Path.ProductRows
public import QED.FourLoop.GroupV.SetThree.Path.RowFactors
public import QED.FourLoop.GroupV.SetThree.Path.Limits05

/-!
# Products of the rows of the path of set 3 with the change of columns: the rows 465 to 499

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

theorem products465 :
    checkProducts factors groups 432 103 4 ProductRows.row465 Limits.row465 = true := by
  decide +kernel

theorem products466 :
    checkProducts factors groups 432 103 4 ProductRows.row466 Limits.row466 = true := by
  decide +kernel

theorem products467 :
    checkProducts factors groups 432 87 4 ProductRows.row467 Limits.row467 = true := by
  decide +kernel

theorem products468 :
    checkProducts factors groups 432 88 4 ProductRows.row468 Limits.row468 = true := by
  decide +kernel

theorem products469 :
    checkProducts factors groups 432 95 4 ProductRows.row469 Limits.row469 = true := by
  decide +kernel

theorem products470 :
    checkProducts factors groups 432 99 4 ProductRows.row470 Limits.row470 = true := by
  decide +kernel

theorem products471 :
    checkProducts factors groups 432 100 4 ProductRows.row471 Limits.row471 = true := by
  decide +kernel

theorem products472 :
    checkProducts factors groups 432 101 4 ProductRows.row472 Limits.row472 = true := by
  decide +kernel

theorem products473 :
    checkProducts factors groups 432 104 4 ProductRows.row473 Limits.row473 = true := by
  decide +kernel

theorem products474 :
    checkProducts factors groups 432 97 4 ProductRows.row474 Limits.row474 = true := by
  decide +kernel

theorem products475 :
    checkProducts factors groups 432 116 4 ProductRows.row475 Limits.row475 = true := by
  decide +kernel

theorem products476 :
    checkProducts factors groups 432 116 4 ProductRows.row476 Limits.row476 = true := by
  decide +kernel

theorem products477 :
    checkProducts factors groups 432 118 4 ProductRows.row477 Limits.row477 = true := by
  decide +kernel

theorem products478 :
    checkProducts factors groups 432 99 4 ProductRows.row478 Limits.row478 = true := by
  decide +kernel

theorem products479 :
    checkProducts factors groups 432 94 4 ProductRows.row479 Limits.row479 = true := by
  decide +kernel

theorem products480 :
    checkProducts factors groups 432 112 4 ProductRows.row480 Limits.row480 = true := by
  decide +kernel

theorem products481 :
    checkProducts factors groups 432 114 4 ProductRows.row481 Limits.row481 = true := by
  decide +kernel

theorem products482 :
    checkProducts factors groups 432 115 4 ProductRows.row482 Limits.row482 = true := by
  decide +kernel

theorem products483 :
    checkProducts factors groups 432 114 4 ProductRows.row483 Limits.row483 = true := by
  decide +kernel

theorem products484 :
    checkProducts factors groups 432 103 4 ProductRows.row484 Limits.row484 = true := by
  decide +kernel

theorem products485 :
    checkProducts factors groups 432 105 4 ProductRows.row485 Limits.row485 = true := by
  decide +kernel

theorem products486 :
    checkProducts factors groups 432 111 4 ProductRows.row486 Limits.row486 = true := by
  decide +kernel

theorem products487 :
    checkProducts factors groups 432 111 4 ProductRows.row487 Limits.row487 = true := by
  decide +kernel

theorem products488 :
    checkProducts factors groups 432 112 4 ProductRows.row488 Limits.row488 = true := by
  decide +kernel

theorem products489 :
    checkProducts factors groups 432 112 4 ProductRows.row489 Limits.row489 = true := by
  decide +kernel

theorem products490 :
    checkProducts factors groups 432 109 4 ProductRows.row490 Limits.row490 = true := by
  decide +kernel

theorem products491 :
    checkProducts factors groups 432 120 4 ProductRows.row491 Limits.row491 = true := by
  decide +kernel

theorem products492 :
    checkProducts factors groups 432 121 4 ProductRows.row492 Limits.row492 = true := by
  decide +kernel

theorem products493 :
    checkProducts factors groups 432 122 4 ProductRows.row493 Limits.row493 = true := by
  decide +kernel

theorem products494 :
    checkProducts factors groups 432 131 4 ProductRows.row494 Limits.row494 = true := by
  decide +kernel

theorem products495 :
    checkProducts factors groups 432 125 4 ProductRows.row495 Limits.row495 = true := by
  decide +kernel

theorem products496 :
    checkProducts factors groups 432 128 4 ProductRows.row496 Limits.row496 = true := by
  decide +kernel

theorem products497 :
    checkProducts factors groups 432 99 4 ProductRows.row497 Limits.row497 = true := by
  decide +kernel

theorem products498 :
    checkProducts factors groups 432 108 4 ProductRows.row498 Limits.row498 = true := by
  decide +kernel

theorem products499 :
    checkProducts factors groups 432 103 4 ProductRows.row499 Limits.row499 = true := by
  decide +kernel

end QED.FourLoop.GroupV.SetThree.Path.Products

end
