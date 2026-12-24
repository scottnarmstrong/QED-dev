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
import QED.ThreeLoopE.SetEI1ChartFubini
import QED.ThreeLoopE.SetEI1H2
import QED.ThreeLoopE.SetEI1H6
import QED.ThreeLoopE.SetEI1OuterSplit

/-!
# What is left of the first set (e) master

`i1PInt_zero_of_open_pieces` is `i1PInt_zero_of_hyps` with every proved piece put in. Its
hypotheses are the pieces that are still open. Proved so far: `I1H1` to `I1H6`. The tables
of side B fixed so far are put in: `WB2` is `i1TabWB2` and `corr` is `i1TabCorr`. That they are the
tables of `I1H8` and `I1H10` is not proved yet.
-/

public section

namespace QED.ThreeLoopE

/-- **The first set (e) master, conditionally on the pieces still open**: `I1H7`
to `I1H11`. -/
theorem i1PInt_zero_of_open_pieces {WB1 : ℝ → ℝ → ℝ → ℝ}
    {WB3gt WB3lt : ℝ → ℝ} {bGt bLt : ℝ}
    (h7 : I1H7 WB1) (h8 : I1H8 WB1 i1TabWB2) (h9 : I1H9 i1TabWB2 WB3gt WB3lt)
    (h10 : I1H10 i1TabWB2 i1TabCorr) (h11 : I1H11 WB3gt WB3lt bGt bLt i1TabCorr) :
    i1PInt 0 = setELaurentI1 0 :=
  i1PInt_zero_of_hyps i1H1 (i1H2_of_i1H1 i1H1) i1H3 i1H4 i1AH5 i1H6 h7 h8 h9 h10 h11

end QED.ThreeLoopE
