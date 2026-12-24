/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1Final
public import QED.ThreeLoopE.SetEI1TabCorr
public import QED.ThreeLoopE.SetEI1TabWB2
import QED.ThreeLoopE.SetEI1ChartFubini
import QED.ThreeLoopE.SetEI1H2
import QED.ThreeLoopE.SetEI1OuterSplit

/-!
# What is left of the first set (e) master

`i1PInt_zero_of_open_pieces` is `i1PInt_zero_of_hyps` with every proved piece put in. Its
hypotheses are the pieces that are still open. Proved so far: `I1H1`, `I1H2`, `I1H3`. The tables
fixed so far are put in: `WB2` is `i1TabWB2` and `corr` is `i1TabCorr`. Nothing is proved yet about
them.
-/

public section

namespace QED.ThreeLoopE

/-- **The first set (e) master, conditionally on the pieces still open**: `I1H4`
to `I1H11`. -/
theorem i1PInt_zero_of_open_pieces {WA2 : ℝ → ℝ → ℝ} {WA3 : ℝ → ℝ}
    {WB1 : ℝ → ℝ → ℝ → ℝ}
    {WB3gt WB3lt : ℝ → ℝ} {bGt bLt : ℝ}
    (h4 : I1H4 WA2) (h5 : I1H5 WA2 WA3) (h6 : I1H6)
    (h7 : I1H7 WB1) (h8 : I1H8 WB1 i1TabWB2) (h9 : I1H9 i1TabWB2 WB3gt WB3lt)
    (h10 : I1H10 i1TabWB2 i1TabCorr) (h11 : I1H11 WB3gt WB3lt bGt bLt i1TabCorr) :
    i1PInt 0 = setELaurentI1 0 :=
  i1PInt_zero_of_hyps i1H1 (i1H2_of_i1H1 i1H1) i1H3 h4 h5 h6 h7 h8 h9 h10 h11

end QED.ThreeLoopE
