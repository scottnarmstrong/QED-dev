/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SetThree.Path.Columns
public import QED.FourLoop.GroupV.SetThree.Path.ProductRows
public import QED.FourLoop.GroupV.SetThree.Path.RowFactors
public import QED.FourLoop.GroupV.SetThree.Path.Limits06

/-!
# Products of the rows of the path of set 3 with the change of columns: the rows 500 to 536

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

theorem products500 :
    checkProducts factors groups 432 95 4 ProductRows.row500 Limits.row500 = true := by
  decide +kernel

theorem products501 :
    checkProducts factors groups 432 131 4 ProductRows.row501 Limits.row501 = true := by
  decide +kernel

theorem products502 :
    checkProducts factors groups 432 134 4 ProductRows.row502 Limits.row502 = true := by
  decide +kernel

theorem products503 :
    checkProducts factors groups 432 135 4 ProductRows.row503 Limits.row503 = true := by
  decide +kernel

theorem products504 :
    checkProducts factors groups 432 134 4 ProductRows.row504 Limits.row504 = true := by
  decide +kernel

theorem products505 :
    checkProducts factors groups 432 132 4 ProductRows.row505 Limits.row505 = true := by
  decide +kernel

theorem products506 :
    checkProducts factors groups 432 86 4 ProductRows.row506 Limits.row506 = true := by
  decide +kernel

theorem products507 :
    checkProducts factors groups 432 91 4 ProductRows.row507 Limits.row507 = true := by
  decide +kernel

theorem products508 :
    checkProducts factors groups 432 94 4 ProductRows.row508 Limits.row508 = true := by
  decide +kernel

theorem products509 :
    checkProducts factors groups 432 96 4 ProductRows.row509 Limits.row509 = true := by
  decide +kernel

theorem products510 :
    checkProducts factors groups 432 99 4 ProductRows.row510 Limits.row510 = true := by
  decide +kernel

theorem products511 :
    checkProducts factors groups 432 99 4 ProductRows.row511 Limits.row511 = true := by
  decide +kernel

theorem products512 :
    checkProducts factors groups 432 97 4 ProductRows.row512 Limits.row512 = true := by
  decide +kernel

theorem products513 :
    checkProducts factors groups 432 98 4 ProductRows.row513 Limits.row513 = true := by
  decide +kernel

theorem products514 :
    checkProducts factors groups 432 102 4 ProductRows.row514 Limits.row514 = true := by
  decide +kernel

theorem products515 :
    checkProducts factors groups 432 103 4 ProductRows.row515 Limits.row515 = true := by
  decide +kernel

theorem products516 :
    checkProducts factors groups 432 103 4 ProductRows.row516 Limits.row516 = true := by
  decide +kernel

theorem products517 :
    checkProducts factors groups 432 112 4 ProductRows.row517 Limits.row517 = true := by
  decide +kernel

theorem products518 :
    checkProducts factors groups 432 101 4 ProductRows.row518 Limits.row518 = true := by
  decide +kernel

theorem products519 :
    checkProducts factors groups 432 109 4 ProductRows.row519 Limits.row519 = true := by
  decide +kernel

theorem products520 :
    checkProducts factors groups 432 110 4 ProductRows.row520 Limits.row520 = true := by
  decide +kernel

theorem products521 :
    checkProducts factors groups 432 96 4 ProductRows.row521 Limits.row521 = true := by
  decide +kernel

theorem products522 :
    checkProducts factors groups 432 98 4 ProductRows.row522 Limits.row522 = true := by
  decide +kernel

theorem products523 :
    checkProducts factors groups 432 86 4 ProductRows.row523 Limits.row523 = true := by
  decide +kernel

theorem products524 :
    checkProducts factors groups 432 95 4 ProductRows.row524 Limits.row524 = true := by
  decide +kernel

theorem products525 :
    checkProducts factors groups 432 105 4 ProductRows.row525 Limits.row525 = true := by
  decide +kernel

theorem products526 :
    checkProducts factors groups 432 119 4 ProductRows.row526 Limits.row526 = true := by
  decide +kernel

theorem products527 :
    checkProducts factors groups 432 109 4 ProductRows.row527 Limits.row527 = true := by
  decide +kernel

theorem products528 :
    checkProducts factors groups 432 112 4 ProductRows.row528 Limits.row528 = true := by
  decide +kernel

theorem products529 :
    checkProducts factors groups 432 112 4 ProductRows.row529 Limits.row529 = true := by
  decide +kernel

theorem products530 :
    checkProducts factors groups 432 113 4 ProductRows.row530 Limits.row530 = true := by
  decide +kernel

theorem products531 :
    checkProducts factors groups 432 88 4 ProductRows.row531 Limits.row531 = true := by
  decide +kernel

theorem products532 :
    checkProducts factors groups 432 89 4 ProductRows.row532 Limits.row532 = true := by
  decide +kernel

theorem products533 :
    checkProducts factors groups 432 103 4 ProductRows.row533 Limits.row533 = true := by
  decide +kernel

theorem products534 :
    checkProducts factors groups 432 100 4 ProductRows.row534 Limits.row534 = true := by
  decide +kernel

theorem products535 :
    checkProducts factors groups 432 101 4 ProductRows.row535 Limits.row535 = true := by
  decide +kernel

theorem products536 :
    checkProducts factors groups 432 100 4 ProductRows.row536 Limits.row536 = true := by
  decide +kernel

end QED.FourLoop.GroupV.SetThree.Path.Products

end
