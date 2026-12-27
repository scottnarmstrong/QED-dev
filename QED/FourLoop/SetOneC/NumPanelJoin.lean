/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneC.NumPanel1
public import QED.FourLoop.SetOneC.NumPanel2
public import QED.FourLoop.SetOneC.NumPanel3
public import QED.FourLoop.SetOneC.NumPanel4
public import QED.FourLoop.SetOneC.NumPanel5

/-!
# Group I(c), decimals: the tests at the common end points of the regular panels

The jump of the approximate solution and the ratio of the weights, in units of `2 ^ (-240)`. The
numbers are written by a script.
-/

@[expose] public section

open QED.Quadrature.Residual

namespace QED.FourLoop.DressedLoop.Num.PanelJoin

theorem join_test1 : joinAll 245 245 1 1464 1000 Panel1.sol Panel2.sol
    Panel1.wt Panel2.wt = true := by decide +kernel

theorem join_test2 : joinAll 245 245 1 1386 1000 Panel2.sol Panel3.sol
    Panel2.wt Panel3.wt = true := by decide +kernel

theorem join_test3 : joinAll 245 245 1 1229 1000 Panel3.sol Panel4.sol
    Panel3.wt Panel4.wt = true := by decide +kernel

theorem join_test4 : joinAll 245 245 1 1389 1000 Panel4.sol Panel5.sol
    Panel4.wt Panel5.wt = true := by decide +kernel

end QED.FourLoop.DressedLoop.Num.PanelJoin

end
