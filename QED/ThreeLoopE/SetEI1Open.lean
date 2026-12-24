/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1H7
public import QED.ThreeLoopE.SetEI1H8Inst
public import QED.ThreeLoopE.SetEI1IdAsm
public import QED.ThreeLoopE.SetEI1Pieces
import QED.ThreeLoopE.SetEI1H9

/-!
# The first set (e) master from its open statements

`I1Open` collects the statements about side B that are not proved yet, for the fixed tables
`i1TabWB1`, `i1TabWB2`, `i1BTabWB3gt`, `i1BTabWB3lt`. `i1PInt_zero_of_open` is **conditional** on
them. The pieces `I1H1` to `I1H6` and `I1H9` to `I1H11` are put in, and the 29
values of the terms of `I1H7`.
-/

public section

open QED.Polylog

namespace QED.ThreeLoopE

/-- The open statements about side B of the first set (e) master. -/
structure I1Open : Prop where
  /-- The `t` step: the value of each of the 29 terms is the sum of its rows in the common table. -/
  h7_bridges : I1IdBridges i1BValT6
  /-- The `t` step: the sum of all rows is the table `WB1` in the chart `gt`. -/
  h7_gtSum : I1IdGtSum
  /-- The `t` step: the sum of all rows is the table `WB1` in the chart `lt`. -/
  h7_ltSum : I1IdLtSum
  /-- The `u` step: the second integral of the table in the chart `gt`. -/
  h8_secondGt : H8.SecondGt
  /-- The `u` step: the second integral of the table in the chart `lt`. -/
  h8_secondLt : H8.SecondLt
  /-- The `u` step: the value in the chart `gt`. -/
  h8_valueGt : H8.ValueGt
  /-- The `u` step: the value in the chart `lt`. -/
  h8_valueLt : H8.ValueLt

/-- **The first set (e) master, conditionally on the open statements about side B.** -/
theorem i1PInt_zero_of_open (h : I1Open) : i1PInt 0 = setELaurentI1 0 :=
  i1PInt_zero_of_open_pieces (i1H7_of_table (i1H7Table_of_rows h.h7_bridges h.h7_gtSum h.h7_ltSum))
    (i1H8_of h.h8_secondGt h.h8_secondLt h.h8_valueGt h.h8_valueLt)
    i1H9

end QED.ThreeLoopE
