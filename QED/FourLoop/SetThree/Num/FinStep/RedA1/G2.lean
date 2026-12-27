/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.FinStep.Cert

/-!
# Reductions of masters from the certificates of the sector `1`, group 2

Generated file. For a master, or the derivative of a master, that is a multiple of a label with a
certificate, the kernel checks that the certificate and the reductions `lev` of its masters give the
combination `red` or `slope` of the integrals `cols`.
-/

@[expose] public section

namespace QED.FourLoop.SetThree.Num.FinStep

theorem certRed13 : certOk lev 92 13 9 128 [3] RowsA1.G2.L001220200.box RowsA1.G2.L001220200.q 0
    (-1 * powSign [0, 0, 1, 2, 2, 0, 2, 0, 0]) 1 RowsA1.G2.L001220200.masters 3 red13 = true := by
  decide +kernel

/-- The reduction of the master 13, `-1` times the label `[0, 0, 1, 2, 2, 0, 2, 0, 0]` of the
sector `1`. -/
theorem redHolds_13 (hL : LevHolds) : RedHolds 13 :=
  redHolds_of (b := 13) (c := -1) rfl (by norm_num) (by decide +kernel)
    (bigO_label (w := 3) certRed13 RowsA1.G2.L001220200.row
      (Finset.empty_subset _) (by norm_num) hL
      RowsA1.G2.L001220200.q_low RowsA1.G2.L001220200.q_ne)

theorem certRed19 : certOk lev 95 16 9 128 [3, 0, 0, 0, 1] RowsA1.G2.L011120200.box
    RowsA1.G2.L011120200.q 0 (-1 * powSign [0, 1, 1, 1, 2, 0, 2, 0, 0]) 1
    RowsA1.G2.L011120200.masters 3 red19 = true := by
  decide +kernel

/-- The reduction of the master 19, `-1` times the label `[0, 1, 1, 1, 2, 0, 2, 0, 0]` of the
sector `1`. -/
theorem redHolds_19 (hL : LevHolds) : RedHolds 19 :=
  redHolds_of (b := 19) (c := -1) rfl (by norm_num) (by decide +kernel)
    (bigO_label (w := 3) certRed19 RowsA1.G2.L011120200.row
      (by simp [badSet]) (by norm_num) hL
      RowsA1.G2.L011120200.q_low RowsA1.G2.L011120200.q_ne)

theorem certRed26 : certOk lev 104 25 9 128 [3, 1, 0, 0, 3] RowsA1.G2.L011120300.box
    RowsA1.G2.L011120300.q 0 (1 * powSign [0, 1, 1, 1, 2, 0, 3, 0, 0]) 1
    RowsA1.G2.L011120300.masters 3 red26 = true := by
  decide +kernel

/-- The reduction of the master 26, `1` times the label `[0, 1, 1, 1, 2, 0, 3, 0, 0]` of the
sector `1`. -/
theorem redHolds_26 (hL : LevHolds) : RedHolds 26 :=
  redHolds_of (b := 26) (c := 1) rfl (by norm_num) (by decide +kernel)
    (bigO_label (w := 3) certRed26 RowsA1.G2.L011120300.row
      (by simp [badSet]) (by norm_num) hL
      RowsA1.G2.L011120300.q_low RowsA1.G2.L011120300.q_ne)

theorem certRed37 : certOk lev 116 31 9 128 [3, 0, 0, 0, 2, 0, 0, 5] RowsA1.G2.L111110200.box
    RowsA1.G2.L111110200.q 1 (-1 * powSign [1, 1, 1, 1, 1, 0, 2, 0, 0]) 1
    RowsA1.G2.L111110200.masters 2 red37 = true := by
  decide +kernel

/-- The reduction of the master 37, `-1` times the label `[1, 1, 1, 1, 1, 0, 2, 0, 0]` of the
sector `1`. -/
theorem redHolds_37 (hL : LevHolds) : RedHolds 37 :=
  redHolds_of (b := 37) (c := -1) rfl (by norm_num) (by decide +kernel)
    (bigO_label (w := 2) certRed37 RowsA1.G2.L111110200.row
      (by simp [badSet, Finset.insert_subset_iff]) (by norm_num) hL
      RowsA1.G2.L111110200.q_low RowsA1.G2.L111110200.q_ne)

theorem certSlope19 : certOk lev 104 25 9 128 [3, 1, 0, 0, 3] RowsA1.G2.L021120200.box
    RowsA1.G2.L021120200.q 0 (1 * powSign [0, 2, 1, 1, 2, 0, 2, 0, 0]) 1
    RowsA1.G2.L021120200.masters 3 slope19 = true := by
  decide +kernel

/-- The reduction of the derivative of the master 19, `1` times the label `[0, 2, 1, 1, 2, 0, 2,
0, 0]` of the sector `1`. -/
theorem slopeHolds_19 (hL : LevHolds) : SlopeHolds 19 :=
  slopeHolds_of (a := 19) (c := 1) (e := 1) rfl (by decide +kernel) (by norm_num)
    (by decide +kernel)
    (bigO_label (w := 3) certSlope19 RowsA1.G2.L021120200.row
      (by simp [badSet]) (by norm_num) hL
      RowsA1.G2.L021120200.q_low RowsA1.G2.L021120200.q_ne)

theorem certSlope26 : certOk lev 110 31 9 128 [3, 2, 0, 0, 4] RowsA1.G2.L021120300.box
    RowsA1.G2.L021120300.q 0 (-1 * powSign [0, 2, 1, 1, 2, 0, 3, 0, 0]) 1
    RowsA1.G2.L021120300.masters 3 slope26 = true := by
  decide +kernel

/-- The reduction of the derivative of the master 26, `-1` times the label `[0, 2, 1, 1, 2, 0, 3,
0, 0]` of the sector `1`. -/
theorem slopeHolds_26 (hL : LevHolds) : SlopeHolds 26 :=
  slopeHolds_of (a := 26) (c := -1) (e := 1) rfl (by decide +kernel) (by norm_num)
    (by decide +kernel)
    (bigO_label (w := 3) certSlope26 RowsA1.G2.L021120300.row
      (by simp [badSet]) (by norm_num) hL
      RowsA1.G2.L021120300.q_low RowsA1.G2.L021120300.q_ne)

theorem certSlope37 : certOk lev 121 37 9 128 [3, 1, 0, 0, 3, 0, 0, 5] RowsA1.G2.L121110200.box
    RowsA1.G2.L121110200.q 1 (1 * powSign [1, 2, 1, 1, 1, 0, 2, 0, 0]) 1
    RowsA1.G2.L121110200.masters 2 slope37 = true := by
  decide +kernel

/-- The reduction of the derivative of the master 37, `1` times the label `[1, 2, 1, 1, 1, 0, 2,
0, 0]` of the sector `1`. -/
theorem slopeHolds_37 (hL : LevHolds) : SlopeHolds 37 :=
  slopeHolds_of (a := 37) (c := 1) (e := 1) rfl (by decide +kernel) (by norm_num)
    (by decide +kernel)
    (bigO_label (w := 2) certSlope37 RowsA1.G2.L121110200.row
      (by simp [badSet, Finset.insert_subset_iff]) (by norm_num) hL
      RowsA1.G2.L121110200.q_low RowsA1.G2.L121110200.q_ne)

end QED.FourLoop.SetThree.Num.FinStep

end
