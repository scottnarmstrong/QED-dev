/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1Final
public import QED.ThreeLoopE.SetEI1PieceA
public import QED.ThreeLoopE.SetEI1TabCorr
public import QED.ThreeLoopE.SetEI1TabWB2
public import QED.ThreeLoopE.SetEI1H11
import QED.ThreeLoopE.SetEI1ChartFubini
import QED.ThreeLoopE.SetEI1H10
import QED.ThreeLoopE.SetEI1H2
import QED.ThreeLoopE.SetEI1H6
import QED.ThreeLoopE.SetEI1H9
import QED.ThreeLoopE.SetEI1OuterSplit

/-!
# The first set (e) master from its last two pieces

`i1PInt_zero_of_open_pieces` is `i1PInt_zero_of_hyps` with the pieces `I1H1` to `I1H6` and `I1H9` to
`I1H11` put in. The two other pieces, `I1H7` and `I1H8`, are hypotheses here; the table `WB2` of
side B is `i1TabWB2`. They are proved in `i1H7` (`SetEI1Open.lean`) and `i1H8`
(`SetEI1H8Join.lean`), and `i1PInt_zero` (`SetEI1Open.lean`) has no hypotheses.
-/

public section

namespace QED.ThreeLoopE

/-- **The first set (e) master, conditionally on the pieces `I1H7` and `I1H8`.** They are proved in
`i1H7` and `i1H8`; see `i1PInt_zero`. -/
theorem i1PInt_zero_of_open_pieces {WB1 : ℝ → ℝ → ℝ → ℝ}
    (h7 : I1H7 WB1) (h8 : I1H8 WB1 i1TabWB2) :
    i1PInt 0 = setELaurentI1 0 :=
  i1PInt_zero_of_hyps i1H1 (i1H2_of_i1H1 i1H1) i1H3 i1H4 i1AH5 i1H6 h7 h8 i1H9 i1H10 i1H11

end QED.ThreeLoopE
