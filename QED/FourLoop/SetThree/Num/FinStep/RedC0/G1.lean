/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.FinStep.Cert

/-!
# Reductions of masters from the certificates of the sector `6`, group 1

Generated file. For a master, or the derivative of a master, that is a multiple of a label with a
certificate, the kernel checks that the certificate and the reductions `lev` of its masters give the
combination `red` or `slope` of the integrals `cols`.
-/

@[expose] public section

namespace QED.FourLoop.SetThree.Num.FinStep

theorem certRed24 : certOk lev 97 13 9 128 [3, 0, 0, 0, 1] RowsC0.G1.L210011020.box
    RowsC0.G1.L210011020.q 0 (-1 * powSign [2, 1, 0, 0, 1, 1, 0, 2, 0]) 6
    RowsC0.G1.L210011020.masters 3 red24 = true := by
  decide +kernel

/-- The reduction of the master 24, `-1` times the label `[2, 1, 0, 0, 1, 1, 0, 2, 0]` of the
sector `6`. -/
theorem redHolds_24 (hL : LevHolds) : RedHolds 24 :=
  redHolds_of (b := 24) (c := -1) rfl (by norm_num) (by decide +kernel)
    (bigO_label (w := 3) certRed24 RowsC0.G1.L210011020.row
      (by simp [badSet]) (by norm_num) hL
      RowsC0.G1.L210011020.q_low RowsC0.G1.L210011020.q_ne)

theorem certRed31 : certOk lev 104 20 11 256 [4, 1, 0, 0, 2] RowsC0.G1.L210011030.box
    RowsC0.G1.L210011030.q 1 (1 * powSign [2, 1, 0, 0, 1, 1, 0, 3, 0]) 6
    RowsC0.G1.L210011030.masters 3 red31 = true := by
  decide +kernel

/-- The reduction of the master 31, `1` times the label `[2, 1, 0, 0, 1, 1, 0, 3, 0]` of the
sector `6`. -/
theorem redHolds_31 (hL : LevHolds) : RedHolds 31 :=
  redHolds_of (b := 31) (c := 1) rfl (by norm_num) (by decide +kernel)
    (bigO_label (w := 3) certRed31 RowsC0.G1.L210011030.row
      (by simp [badSet]) (by norm_num) hL
      RowsC0.G1.L210011030.q_low RowsC0.G1.L210011030.q_ne)

theorem certSlope24 : certOk lev 102 18 9 128 [3, 1, 0, 0, 2] RowsC0.G1.L310011020.box
    RowsC0.G1.L310011020.q 0 (2 * powSign [3, 1, 0, 0, 1, 1, 0, 2, 0]) 6
    RowsC0.G1.L310011020.masters 3 slope24 = true := by
  decide +kernel

/-- The reduction of the derivative of the master 24, `2` times the label `[3, 1, 0, 0, 1, 1, 0,
2, 0]` of the sector `6`. -/
theorem slopeHolds_24 (hL : LevHolds) : SlopeHolds 24 :=
  slopeHolds_of (a := 24) (c := 2) (e := 2) rfl (by decide +kernel) (by norm_num)
    (by decide +kernel)
    (bigO_label (w := 3) certSlope24 RowsC0.G1.L310011020.row
      (by simp [badSet]) (by norm_num) hL
      RowsC0.G1.L310011020.q_low RowsC0.G1.L310011020.q_ne)

theorem certSlope31 : certOk lev 109 24 9 256 [3, 2, 0, 0, 3] RowsC0.G1.L310011030.box
    RowsC0.G1.L310011030.q 0 (-2 * powSign [3, 1, 0, 0, 1, 1, 0, 3, 0]) 6
    RowsC0.G1.L310011030.masters 3 slope31 = true := by
  decide +kernel

/-- The reduction of the derivative of the master 31, `-2` times the label `[3, 1, 0, 0, 1, 1, 0,
3, 0]` of the sector `6`. -/
theorem slopeHolds_31 (hL : LevHolds) : SlopeHolds 31 :=
  slopeHolds_of (a := 31) (c := -2) (e := 2) rfl (by decide +kernel) (by norm_num)
    (by decide +kernel)
    (bigO_label (w := 3) certSlope31 RowsC0.G1.L310011030.row
      (by simp [badSet]) (by norm_num) hL
      RowsC0.G1.L310011030.q_low RowsC0.G1.L310011030.q_ne)

end QED.FourLoop.SetThree.Num.FinStep

end
