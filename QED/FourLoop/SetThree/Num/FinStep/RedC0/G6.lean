/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.FinStep.Cert

/-!
# Reductions of masters from the certificates of the sector `6`, group 6

Generated file. For a master, or the derivative of a master, that is a multiple of a label with a
certificate, the kernel checks that the certificate and the reductions `lev` of its masters give the
combination `red` or `slope` of the integrals `cols`.
-/

@[expose] public section

namespace QED.FourLoop.SetThree.Num.FinStep

theorem certRed52 : certOk lev 110 30 12 384 [4, 1, 0, 0, 2] RowsC0.G6.L110011120.box
    RowsC0.G6.L110011120.q 2 (-1 * powSign [1, 1, 0, 0, 1, 1, 1, 2, 0]) 6
    RowsC0.G6.L110011120.masters 3 red52 = true := by
  decide +kernel

/-- The reduction of the master 52, `-1` times the label `[1, 1, 0, 0, 1, 1, 1, 2, 0]` of the
sector `6`. -/
theorem redHolds_52 (hL : LevHolds) : RedHolds 52 :=
  redHolds_of (b := 52) (c := -1) rfl (by norm_num) (by decide +kernel)
    (bigO_label (w := 3) certRed52 RowsC0.G6.L110011120.row
      (by simp [badSet, Finset.insert_subset_iff]) (by norm_num) hL
      RowsC0.G6.L110011120.q_low RowsC0.G6.L110011120.q_ne)

theorem certRed53 : certOk lev 110 30 12 384 [4, 1, 0, 0, 2] RowsC0.G6.L110011210.box
    RowsC0.G6.L110011210.q 2 (-1 * powSign [1, 1, 0, 0, 1, 1, 2, 1, 0]) 6
    RowsC0.G6.L110011210.masters 3 red53 = true := by
  decide +kernel

/-- The reduction of the master 53, `-1` times the label `[1, 1, 0, 0, 1, 1, 2, 1, 0]` of the
sector `6`. -/
theorem redHolds_53 (hL : LevHolds) : RedHolds 53 :=
  redHolds_of (b := 53) (c := -1) rfl (by norm_num) (by decide +kernel)
    (bigO_label (w := 3) certRed53 RowsC0.G6.L110011210.row
      (by simp [badSet, Finset.insert_subset_iff]) (by norm_num) hL
      RowsC0.G6.L110011210.q_low RowsC0.G6.L110011210.q_ne)

theorem certSlope52 : certOk lev 114 35 12 384 [4, 2, 0, 0, 3] RowsC0.G6.L210011120.box
    RowsC0.G6.L210011120.q 2 (1 * powSign [2, 1, 0, 0, 1, 1, 1, 2, 0]) 6
    RowsC0.G6.L210011120.masters 3 slope52 = true := by
  decide +kernel

/-- The reduction of the derivative of the master 52, `1` times the label `[2, 1, 0, 0, 1, 1, 1,
2, 0]` of the sector `6`. -/
theorem slopeHolds_52 (hL : LevHolds) : SlopeHolds 52 :=
  slopeHolds_of (a := 52) (c := 1) (e := 1) rfl (by decide +kernel) (by norm_num)
    (by decide +kernel)
    (bigO_label (w := 3) certSlope52 RowsC0.G6.L210011120.row
      (by simp [badSet, Finset.insert_subset_iff]) (by norm_num) hL
      RowsC0.G6.L210011120.q_low RowsC0.G6.L210011120.q_ne)

theorem certSlope53 : certOk lev 114 35 12 384 [4, 2, 0, 0, 3] RowsC0.G6.L210011210.box
    RowsC0.G6.L210011210.q 2 (1 * powSign [2, 1, 0, 0, 1, 1, 2, 1, 0]) 6
    RowsC0.G6.L210011210.masters 3 slope53 = true := by
  decide +kernel

/-- The reduction of the derivative of the master 53, `1` times the label `[2, 1, 0, 0, 1, 1, 2,
1, 0]` of the sector `6`. -/
theorem slopeHolds_53 (hL : LevHolds) : SlopeHolds 53 :=
  slopeHolds_of (a := 53) (c := 1) (e := 1) rfl (by decide +kernel) (by norm_num)
    (by decide +kernel)
    (bigO_label (w := 3) certSlope53 RowsC0.G6.L210011210.row
      (by simp [badSet, Finset.insert_subset_iff]) (by norm_num) hL
      RowsC0.G6.L210011210.q_low RowsC0.G6.L210011210.q_ne)

theorem certSlope54 : certOk lev 113 32 9 384 [3, 1, 0, 0, 3] RowsC0.G6.L210021110.box
    RowsC0.G6.L210021110.q 1 (1 * powSign [2, 1, 0, 0, 2, 1, 1, 1, 0]) 6
    RowsC0.G6.L210021110.masters 2 slope54 = true := by
  decide +kernel

/-- The reduction of the derivative of the master 54, `1` times the label `[2, 1, 0, 0, 2, 1, 1,
1, 0]` of the sector `6`. -/
theorem slopeHolds_54 (hL : LevHolds) : SlopeHolds 54 :=
  slopeHolds_of (a := 54) (c := 1) (e := 1) rfl (by decide +kernel) (by norm_num)
    (by decide +kernel)
    (bigO_label (w := 2) certSlope54 RowsC0.G6.L210021110.row
      (by simp [badSet, Finset.insert_subset_iff]) (by norm_num) hL
      RowsC0.G6.L210021110.q_low RowsC0.G6.L210021110.q_ne)

end QED.FourLoop.SetThree.Num.FinStep

end
