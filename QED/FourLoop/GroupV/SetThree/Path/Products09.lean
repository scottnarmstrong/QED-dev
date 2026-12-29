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
public import QED.FourLoop.GroupV.SetThree.Path.Limits07

/-!
# Products of the rows of the path of set 3 with the change of columns: the rows 537 to 618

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

theorem products537 :
    checkProducts factors groups 432 87 4 ProductRows.row537 Limits.row537 = true := by
  decide +kernel

theorem products538 :
    checkProducts factors groups 432 91 4 ProductRows.row538 Limits.row538 = true := by
  decide +kernel

theorem products539 :
    checkProducts factors groups 432 97 4 ProductRows.row539 Limits.row539 = true := by
  decide +kernel

theorem products540 :
    checkProducts factors groups 432 109 4 ProductRows.row540 Limits.row540 = true := by
  decide +kernel

theorem products541 :
    checkProducts factors groups 432 90 4 ProductRows.row541 Limits.row541 = true := by
  decide +kernel

theorem products542 :
    checkProducts factors groups 432 94 4 ProductRows.row542 Limits.row542 = true := by
  decide +kernel

theorem products543 :
    checkProducts factors groups 432 96 4 ProductRows.row543 Limits.row543 = true := by
  decide +kernel

theorem products544 :
    checkProducts factors groups 432 87 4 ProductRows.row544 Limits.row544 = true := by
  decide +kernel

theorem products545 :
    checkProducts factors groups 432 95 4 ProductRows.row545 Limits.row545 = true := by
  decide +kernel

theorem products546 :
    checkProducts factors groups 432 91 4 ProductRows.row546 Limits.row546 = true := by
  decide +kernel

theorem products547 :
    checkProducts factors groups 432 91 4 ProductRows.row547 Limits.row547 = true := by
  decide +kernel

theorem products548 :
    checkProducts factors groups 432 86 4 ProductRows.row548 Limits.row548 = true := by
  decide +kernel

theorem products549 :
    checkProducts factors groups 432 87 4 ProductRows.row549 Limits.row549 = true := by
  decide +kernel

theorem products550 :
    checkProducts factors groups 432 92 4 ProductRows.row550 Limits.row550 = true := by
  decide +kernel

theorem products551 :
    checkProducts factors groups 432 92 4 ProductRows.row551 Limits.row551 = true := by
  decide +kernel

theorem products552 :
    checkProducts factors groups 432 86 4 ProductRows.row552 Limits.row552 = true := by
  decide +kernel

theorem products553 :
    checkProducts factors groups 432 90 4 ProductRows.row553 Limits.row553 = true := by
  decide +kernel

theorem products554 :
    checkProducts factors groups 432 86 4 ProductRows.row554 Limits.row554 = true := by
  decide +kernel

theorem products555 :
    checkProducts factors groups 432 97 4 ProductRows.row555 Limits.row555 = true := by
  decide +kernel

theorem products556 :
    checkProducts factors groups 432 95 4 ProductRows.row556 Limits.row556 = true := by
  decide +kernel

theorem products557 :
    checkProducts factors groups 432 103 4 ProductRows.row557 Limits.row557 = true := by
  decide +kernel

theorem products558 :
    checkProducts factors groups 432 103 4 ProductRows.row558 Limits.row558 = true := by
  decide +kernel

theorem products559 :
    checkProducts factors groups 432 97 4 ProductRows.row559 Limits.row559 = true := by
  decide +kernel

theorem products560 :
    checkProducts factors groups 432 104 4 ProductRows.row560 Limits.row560 = true := by
  decide +kernel

theorem products561 :
    checkProducts factors groups 432 103 4 ProductRows.row561 Limits.row561 = true := by
  decide +kernel

theorem products562 :
    checkProducts factors groups 432 102 4 ProductRows.row562 Limits.row562 = true := by
  decide +kernel

theorem products563 :
    checkProducts factors groups 432 103 4 ProductRows.row563 Limits.row563 = true := by
  decide +kernel

theorem products564 :
    checkProducts factors groups 432 89 4 ProductRows.row564 Limits.row564 = true := by
  decide +kernel

theorem products565 :
    checkProducts factors groups 432 92 4 ProductRows.row565 Limits.row565 = true := by
  decide +kernel

theorem products566 :
    checkProducts factors groups 432 95 4 ProductRows.row566 Limits.row566 = true := by
  decide +kernel

theorem products567 :
    checkProducts factors groups 432 94 4 ProductRows.row567 Limits.row567 = true := by
  decide +kernel

theorem products568 :
    checkProducts factors groups 432 94 4 ProductRows.row568 Limits.row568 = true := by
  decide +kernel

theorem products569 :
    checkProducts factors groups 432 94 4 ProductRows.row569 Limits.row569 = true := by
  decide +kernel

theorem products570 :
    checkProducts factors groups 432 88 4 ProductRows.row570 Limits.row570 = true := by
  decide +kernel

theorem products571 :
    checkProducts factors groups 432 90 4 ProductRows.row571 Limits.row571 = true := by
  decide +kernel

theorem products572 :
    checkProducts factors groups 432 92 4 ProductRows.row572 Limits.row572 = true := by
  decide +kernel

theorem products573 :
    checkProducts factors groups 432 93 4 ProductRows.row573 Limits.row573 = true := by
  decide +kernel

theorem products574 :
    checkProducts factors groups 432 93 4 ProductRows.row574 Limits.row574 = true := by
  decide +kernel

theorem products575 :
    checkProducts factors groups 432 95 4 ProductRows.row575 Limits.row575 = true := by
  decide +kernel

theorem products576 :
    checkProducts factors groups 432 94 4 ProductRows.row576 Limits.row576 = true := by
  decide +kernel

theorem products577 :
    checkProducts factors groups 432 95 4 ProductRows.row577 Limits.row577 = true := by
  decide +kernel

theorem products578 :
    checkProducts factors groups 432 104 4 ProductRows.row578 Limits.row578 = true := by
  decide +kernel

theorem products579 :
    checkProducts factors groups 432 103 4 ProductRows.row579 Limits.row579 = true := by
  decide +kernel

theorem products580 :
    checkProducts factors groups 432 89 4 ProductRows.row580 Limits.row580 = true := by
  decide +kernel

theorem products581 :
    checkProducts factors groups 432 89 4 ProductRows.row581 Limits.row581 = true := by
  decide +kernel

theorem products582 :
    checkProducts factors groups 432 87 4 ProductRows.row582 Limits.row582 = true := by
  decide +kernel

theorem products583 :
    checkProducts factors groups 432 87 4 ProductRows.row583 Limits.row583 = true := by
  decide +kernel

theorem products584 :
    checkProducts factors groups 432 91 4 ProductRows.row584 Limits.row584 = true := by
  decide +kernel

theorem products585 :
    checkProducts factors groups 432 90 4 ProductRows.row585 Limits.row585 = true := by
  decide +kernel

theorem products586 :
    checkProducts factors groups 432 92 4 ProductRows.row586 Limits.row586 = true := by
  decide +kernel

theorem products587 :
    checkProducts factors groups 432 92 4 ProductRows.row587 Limits.row587 = true := by
  decide +kernel

theorem products588 :
    checkProducts factors groups 432 92 4 ProductRows.row588 Limits.row588 = true := by
  decide +kernel

theorem products589 :
    checkProducts factors groups 432 94 4 ProductRows.row589 Limits.row589 = true := by
  decide +kernel

theorem products590 :
    checkProducts factors groups 432 92 4 ProductRows.row590 Limits.row590 = true := by
  decide +kernel

theorem products591 :
    checkProducts factors groups 432 92 4 ProductRows.row591 Limits.row591 = true := by
  decide +kernel

theorem products592 :
    checkProducts factors groups 432 104 4 ProductRows.row592 Limits.row592 = true := by
  decide +kernel

theorem products593 :
    checkProducts factors groups 432 95 4 ProductRows.row593 Limits.row593 = true := by
  decide +kernel

theorem products594 :
    checkProducts factors groups 432 97 4 ProductRows.row594 Limits.row594 = true := by
  decide +kernel

theorem products595 :
    checkProducts factors groups 432 94 4 ProductRows.row595 Limits.row595 = true := by
  decide +kernel

theorem products596 :
    checkProducts factors groups 432 97 4 ProductRows.row596 Limits.row596 = true := by
  decide +kernel

theorem products597 :
    checkProducts factors groups 432 91 4 ProductRows.row597 Limits.row597 = true := by
  decide +kernel

theorem products598 :
    checkProducts factors groups 432 96 4 ProductRows.row598 Limits.row598 = true := by
  decide +kernel

theorem products599 :
    checkProducts factors groups 432 95 4 ProductRows.row599 Limits.row599 = true := by
  decide +kernel

theorem products600 :
    checkProducts factors groups 432 97 4 ProductRows.row600 Limits.row600 = true := by
  decide +kernel

theorem products601 :
    checkProducts factors groups 432 99 4 ProductRows.row601 Limits.row601 = true := by
  decide +kernel

theorem products602 :
    checkProducts factors groups 432 100 4 ProductRows.row602 Limits.row602 = true := by
  decide +kernel

theorem products603 :
    checkProducts factors groups 432 87 4 ProductRows.row603 Limits.row603 = true := by
  decide +kernel

theorem products604 :
    checkProducts factors groups 432 92 4 ProductRows.row604 Limits.row604 = true := by
  decide +kernel

theorem products605 :
    checkProducts factors groups 432 93 4 ProductRows.row605 Limits.row605 = true := by
  decide +kernel

theorem products606 :
    checkProducts factors groups 432 100 4 ProductRows.row606 Limits.row606 = true := by
  decide +kernel

theorem products607 :
    checkProducts factors groups 432 103 4 ProductRows.row607 Limits.row607 = true := by
  decide +kernel

theorem products608 :
    checkProducts factors groups 432 107 4 ProductRows.row608 Limits.row608 = true := by
  decide +kernel

theorem products609 :
    checkProducts factors groups 432 103 4 ProductRows.row609 Limits.row609 = true := by
  decide +kernel

theorem products610 :
    checkProducts factors groups 432 92 4 ProductRows.row610 Limits.row610 = true := by
  decide +kernel

theorem products611 :
    checkProducts factors groups 432 92 4 ProductRows.row611 Limits.row611 = true := by
  decide +kernel

theorem products612 :
    checkProducts factors groups 432 95 4 ProductRows.row612 Limits.row612 = true := by
  decide +kernel

theorem products613 :
    checkProducts factors groups 432 90 4 ProductRows.row613 Limits.row613 = true := by
  decide +kernel

theorem products614 :
    checkProducts factors groups 432 94 4 ProductRows.row614 Limits.row614 = true := by
  decide +kernel

theorem products615 :
    checkProducts factors groups 432 94 4 ProductRows.row615 Limits.row615 = true := by
  decide +kernel

theorem products616 :
    checkProducts factors groups 432 94 4 ProductRows.row616 Limits.row616 = true := by
  decide +kernel

theorem products617 :
    checkProducts factors groups 432 93 4 ProductRows.row617 Limits.row617 = true := by
  decide +kernel

theorem products618 :
    checkProducts factors groups 432 92 4 ProductRows.row618 Limits.row618 = true := by
  decide +kernel

end QED.FourLoop.GroupV.SetThree.Path.Products

end
