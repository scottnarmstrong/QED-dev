/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1Pieces
public import QED.ThreeLoopE.SetEI1TabWB1
import QED.ThreeLoopE.SetEI1H7
import QED.ThreeLoopE.SetEI1H8Join
import QED.ThreeLoopE.SetEI1IdAsm
import QED.ThreeLoopE.SetEI1IdGtSum
import QED.ThreeLoopE.SetEI1IdJoin
import QED.ThreeLoopE.SetEI1IdLtSum

/-!
# The first set (e) master

* `i1H7`: the `t` step of side B, from the values of the 29 terms, their rows in the common table
  (`i1IdBridges_all`) and the sums of the rows in the two charts (`i1IdGtSum`, `i1IdLtSum`).
* `i1PInt_zero`: the value of the master at `0`, from the pieces `I1H1` to `I1H11`. All of them are
  proved.
-/

public section

namespace QED.ThreeLoopE

/-- **The piece `I1H7`**: the `t` step of side B gives the table `WB1`. -/
theorem i1H7 : I1H7 i1TabWB1 :=
  i1H7_of_table (i1H7Table_of_rows i1IdBridges_all i1IdGtSum i1IdLtSum)

/-- **The first set (e) master.** -/
theorem i1PInt_zero : i1PInt 0 = setELaurentI1 0 :=
  i1PInt_zero_of_open_pieces i1H7 i1H8

end QED.ThreeLoopE
