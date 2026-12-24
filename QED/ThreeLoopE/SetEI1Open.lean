/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1H8Join
public import QED.ThreeLoopE.SetEI1Pieces
import QED.ThreeLoopE.SetEI1H7
import QED.ThreeLoopE.SetEI1IdAsm
import QED.ThreeLoopE.SetEI1IdGtSum
import QED.ThreeLoopE.SetEI1IdJoin
import QED.ThreeLoopE.SetEI1IdLtSum

/-!
# The first set (e) master from its open statements

`I1Open` collects the statements about side B that are not proved yet, for the fixed tables
`i1TabWB1`, `i1TabWB2`, `i1BTabWB3gt`, `i1BTabWB3lt`. `i1PInt_zero_of_open` is **conditional** on
them. All pieces but `I1H8` are put in; of `I1H8` the two links are open.
-/

public section

open QED.Polylog

namespace QED.ThreeLoopE

/-- **The piece `I1H7`**: the `t` step of side B gives the table `WB1`. -/
theorem i1H7 : I1H7 i1TabWB1 :=
  i1H7_of_table (i1H7Table_of_rows i1IdBridges_all i1IdGtSum i1IdLtSum)

/-- The open statements about side B of the first set (e) master. -/
structure I1Open : Prop where
  /-- The `u` step: the link of the units with the values of the words in the chart `gt`. -/
  h8_linkGt : H8.LinkGt i1BUSgt.letL
  /-- The `u` step: the link of the units with the values of the words in the chart `lt`. -/
  h8_linkLt : H8.LinkLt i1BUSlt.letL

/-- **The first set (e) master, conditionally on the open statements about side B.** -/
theorem i1PInt_zero_of_open (h : I1Open) : i1PInt 0 = setELaurentI1 0 :=
  i1PInt_zero_of_open_pieces i1H7 (i1H8_join h.h8_linkGt h.h8_linkLt)

end QED.ThreeLoopE
