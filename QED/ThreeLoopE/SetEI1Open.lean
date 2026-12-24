/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1H10
public import QED.ThreeLoopE.SetEI1H7
public import QED.ThreeLoopE.SetEI1H8Inst
public import QED.ThreeLoopE.SetEI1Pieces
import QED.ThreeLoopE.SetEI1BLimHGt
import QED.ThreeLoopE.SetEI1BLimPhiGtVal
import QED.ThreeLoopE.SetEI1H9

/-!
# The first set (e) master from its open statements

`I1Open` collects the statements about side B that are not proved yet, for the fixed tables
`i1TabWB1`, `i1TabWB2`, `i1BTabWB3gt`, `i1BTabWB3lt`. `i1PInt_zero_of_open` is **conditional** on
them. The pieces `I1H1` to `I1H6`, `I1H9`, `I1H11` and, up to two corner limits, `I1H10` are put in.
Of the 29 terms of `I1H7` one is open.
-/

public section

open QED.Polylog

namespace QED.ThreeLoopE

/-- The open statements about side B of the first set (e) master. -/
structure I1Open : Prop where
  /-- The `t` step: the value of the last term, `T(12,13;6)`, and the identity of the sum of the 29
  values with the table. -/
  h7 : ∃ d6, I1H7Term (fun y => -i1BTD 12 13 6 y) d6 ∧ I1H7Table (i1BVal29 d6)
  /-- The `u` step: the second integral of the table in the chart `gt`. -/
  h8_secondGt : H8.SecondGt
  /-- The `u` step: the second integral of the table in the chart `lt`. -/
  h8_secondLt : H8.SecondLt
  /-- The `u` step: the value in the chart `gt`. -/
  h8_valueGt : H8.ValueGt
  /-- The `u` step: the value in the chart `lt`. -/
  h8_valueLt : H8.ValueLt
  /-- The change of the cut on `p < q`: the corner at the origin. -/
  h10_ltLimH : I1BLtLimH
  /-- The change of the cut on `p < q`: the corner at infinity. -/
  h10_ltLimPhi : I1BLtLimPhi

/-- **The first set (e) master, conditionally on the open statements about side B.** -/
theorem i1PInt_zero_of_open (h : I1Open) : i1PInt 0 = setELaurentI1 0 :=
  i1PInt_zero_of_open_pieces (h.h7.elim fun _ h7 => i1H7_of_open h7.1 h7.2)
    (i1H8_of h.h8_secondGt h.h8_secondLt h.h8_valueGt h.h8_valueLt)
    i1H9 (i1H10_of_corners i1BGt_limH i1BGt_limPhi h.h10_ltLimH h.h10_ltLimPhi)

end QED.ThreeLoopE
