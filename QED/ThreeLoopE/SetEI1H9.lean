/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1Final
public import QED.ThreeLoopE.SetEI1TabWB2
public import QED.ThreeLoopE.SetEI1TabWB3
import QED.ThreeLoopE.SetEI1BGtFP
import QED.ThreeLoopE.SetEI1BGtSum1
import QED.ThreeLoopE.SetEI1BGtSum2
import QED.ThreeLoopE.SetEI1BGtSum3
import QED.ThreeLoopE.SetEI1BLt

/-!
# H9: the finite part over `s` on side B

For `g > 0` the density of side B with the table `WB2` has, in both charts, the finite part over
`s` given by the table `WB3` (`i1B_gt`, `i1B_lt`). This is `I1H9`.
-/

@[expose] public section

open QED.Polylog

namespace QED.ThreeLoopE

open H9Gt in
/-- **The finite part over `s` in the chart `gt`.** -/
theorem i1B_gt {g : ℝ} (hg : 0 < g) :
    HasFP (fun s => i1fKGt i1TabWB2 s g) (i1BTabWB3gt g) :=
  i1B_gt_of_rows hg (i1BGt_sum1 hg) (i1BGt_sum2 hg) (i1BGt_sum3 hg)

theorem i1H9_gt : ∀ᵐ g ∂dlogMeasure, HasFP (fun s => i1fKGt i1TabWB2 s g) (i1BTabWB3gt g) :=
  ae_dlog_pos.mono fun _ hg => i1B_gt hg

/-- **H9** for the tables `WB2` and `WB3`. -/
theorem i1H9 : I1H9 i1TabWB2 i1BTabWB3gt i1BTabWB3lt :=
  ⟨i1H9_gt, ae_dlog_pos.mono fun _ hg => i1B_lt hg⟩

end QED.ThreeLoopE

end
