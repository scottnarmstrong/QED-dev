/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.FinStep.Cert

/-!
# Reductions of masters from the certificates of the sector `6`, group 2

Generated file. For a master, or the derivative of a master, that is a multiple of a label with a
certificate, the kernel checks that the certificate and the reductions `lev` of its masters give the
combination `red` or `slope` of the integrals `cols`.
-/

@[expose] public section

namespace QED.FourLoop.SetThree.Num.FinStep

theorem certRed55 : certOk lev 105 20 9 128 [3, 0, 0, 0, 2] RowsC0.G2.L110111020.box
    RowsC0.G2.L110111020.q 1 (-1 * powSign [1, 1, 0, 1, 1, 1, 0, 2, 0]) 6
    RowsC0.G2.L110111020.masters 2 red55 = true := by
  decide +kernel

/-- The reduction of the master 55, `-1` times the label `[1, 1, 0, 1, 1, 1, 0, 2, 0]` of the
sector `6`. -/
theorem redHolds_55 (hL : LevHolds) : RedHolds 55 :=
  redHolds_of (b := 55) (c := -1) rfl (by norm_num) (by decide +kernel)
    (bigO_label (w := 2) certRed55 RowsC0.G2.L110111020.row
      (by simp [badSet, Finset.insert_subset_iff]) (by norm_num) hL
      RowsC0.G2.L110111020.q_low RowsC0.G2.L110111020.q_ne)

theorem certSlope55 : certOk lev 109 24 9 128 [3, 1, 0, 0, 3] RowsC0.G2.L210111020.box
    RowsC0.G2.L210111020.q 1 (1 * powSign [2, 1, 0, 1, 1, 1, 0, 2, 0]) 6
    RowsC0.G2.L210111020.masters 2 slope55 = true := by
  decide +kernel

/-- The reduction of the derivative of the master 55, `1` times the label `[2, 1, 0, 1, 1, 1, 0,
2, 0]` of the sector `6`. -/
theorem slopeHolds_55 (hL : LevHolds) : SlopeHolds 55 :=
  slopeHolds_of (a := 55) (c := 1) (e := 1) rfl (by decide +kernel) (by norm_num)
    (by decide +kernel)
    (bigO_label (w := 2) certSlope55 RowsC0.G2.L210111020.row
      (by simp [badSet, Finset.insert_subset_iff]) (by norm_num) hL
      RowsC0.G2.L210111020.q_low RowsC0.G2.L210111020.q_ne)

end QED.FourLoop.SetThree.Num.FinStep

end
