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
# Products of the rows of the path of set 3 with the change of columns: the rows 424 to 464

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

theorem products424 :
    checkProducts factors groups 432 84 4 ProductRows.row424 Limits.row424 = true := by
  decide +kernel

theorem products425 :
    checkProducts factors groups 432 82 4 ProductRows.row425 Limits.row425 = true := by
  decide +kernel

theorem products426 :
    checkProducts factors groups 432 83 4 ProductRows.row426 Limits.row426 = true := by
  decide +kernel

theorem products427 :
    checkProducts factors groups 432 85 4 ProductRows.row427 Limits.row427 = true := by
  decide +kernel

theorem products428 :
    checkProducts factors groups 432 88 4 ProductRows.row428 Limits.row428 = true := by
  decide +kernel

theorem products429 :
    checkProducts factors groups 432 82 4 ProductRows.row429 Limits.row429 = true := by
  decide +kernel

theorem products430 :
    checkProducts factors groups 432 86 4 ProductRows.row430 Limits.row430 = true := by
  decide +kernel

theorem products431 :
    checkProducts factors groups 432 82 4 ProductRows.row431 Limits.row431 = true := by
  decide +kernel

theorem products432 :
    checkProducts factors groups 432 89 4 ProductRows.row432 Limits.row432 = true := by
  decide +kernel

theorem products433 :
    checkProducts factors groups 432 89 4 ProductRows.row433 Limits.row433 = true := by
  decide +kernel

theorem products434 :
    checkProducts factors groups 432 83 4 ProductRows.row434 Limits.row434 = true := by
  decide +kernel

theorem products435 :
    checkProducts factors groups 432 84 4 ProductRows.row435 Limits.row435 = true := by
  decide +kernel

theorem products436 :
    checkProducts factors groups 432 83 4 ProductRows.row436 Limits.row436 = true := by
  decide +kernel

theorem products437 :
    checkProducts factors groups 432 83 4 ProductRows.row437 Limits.row437 = true := by
  decide +kernel

theorem products438 :
    checkProducts factors groups 432 166 4 ProductRows.row438 Limits.row438 = true := by
  decide +kernel

theorem products439 :
    checkProducts factors groups 432 138 4 ProductRows.row439 Limits.row439 = true := by
  decide +kernel

theorem products440 :
    checkProducts factors groups 432 136 4 ProductRows.row440 Limits.row440 = true := by
  decide +kernel

theorem products441 :
    checkProducts factors groups 432 133 4 ProductRows.row441 Limits.row441 = true := by
  decide +kernel

theorem products442 :
    checkProducts factors groups 432 147 4 ProductRows.row442 Limits.row442 = true := by
  decide +kernel

theorem products443 :
    checkProducts factors groups 432 113 4 ProductRows.row443 Limits.row443 = true := by
  decide +kernel

theorem products444 :
    checkProducts factors groups 432 112 4 ProductRows.row444 Limits.row444 = true := by
  decide +kernel

theorem products445 :
    checkProducts factors groups 432 118 4 ProductRows.row445 Limits.row445 = true := by
  decide +kernel

theorem products446 :
    checkProducts factors groups 432 96 4 ProductRows.row446 Limits.row446 = true := by
  decide +kernel

theorem products447 :
    checkProducts factors groups 432 100 4 ProductRows.row447 Limits.row447 = true := by
  decide +kernel

theorem products448 :
    checkProducts factors groups 432 99 4 ProductRows.row448 Limits.row448 = true := by
  decide +kernel

theorem products449 :
    checkProducts factors groups 432 93 4 ProductRows.row449 Limits.row449 = true := by
  decide +kernel

theorem products450 :
    checkProducts factors groups 432 95 4 ProductRows.row450 Limits.row450 = true := by
  decide +kernel

theorem products451 :
    checkProducts factors groups 432 82 4 ProductRows.row451 Limits.row451 = true := by
  decide +kernel

theorem products452 :
    checkProducts factors groups 432 113 4 ProductRows.row452 Limits.row452 = true := by
  decide +kernel

theorem products453 :
    checkProducts factors groups 432 108 4 ProductRows.row453 Limits.row453 = true := by
  decide +kernel

theorem products454 :
    checkProducts factors groups 432 112 4 ProductRows.row454 Limits.row454 = true := by
  decide +kernel

theorem products455 :
    checkProducts factors groups 432 112 4 ProductRows.row455 Limits.row455 = true := by
  decide +kernel

theorem products456 :
    checkProducts factors groups 432 107 4 ProductRows.row456 Limits.row456 = true := by
  decide +kernel

theorem products457 :
    checkProducts factors groups 432 110 4 ProductRows.row457 Limits.row457 = true := by
  decide +kernel

theorem products458 :
    checkProducts factors groups 432 84 4 ProductRows.row458 Limits.row458 = true := by
  decide +kernel

theorem products459 :
    checkProducts factors groups 432 100 4 ProductRows.row459 Limits.row459 = true := by
  decide +kernel

theorem products460 :
    checkProducts factors groups 432 98 4 ProductRows.row460 Limits.row460 = true := by
  decide +kernel

theorem products461 :
    checkProducts factors groups 432 99 4 ProductRows.row461 Limits.row461 = true := by
  decide +kernel

theorem products462 :
    checkProducts factors groups 432 99 4 ProductRows.row462 Limits.row462 = true := by
  decide +kernel

theorem products463 :
    checkProducts factors groups 432 105 4 ProductRows.row463 Limits.row463 = true := by
  decide +kernel

theorem products464 :
    checkProducts factors groups 432 104 4 ProductRows.row464 Limits.row464 = true := by
  decide +kernel

end QED.FourLoop.GroupV.SetThree.Path.Products

end
