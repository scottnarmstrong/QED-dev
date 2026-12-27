/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.FinStep.Cert

/-!
# Reductions of masters from the certificates of the sector `1`, group 1

Generated file. For a master, or the derivative of a master, that is a multiple of a label with a
certificate, the kernel checks that the certificate and the reductions `lev` of its masters give the
combination `red` or `slope` of the integrals `cols`.
-/

@[expose] public section

namespace QED.FourLoop.SetThree.Num.FinStep

theorem certRed22 : certOk lev 112 22 10 128 [3, 0, 0, 0, 0, 0, 0, 6] RowsA1.G1.L111020200.box
    RowsA1.G1.L111020200.q 1 (-1 * powSign [1, 1, 1, 0, 2, 0, 2, 0, 0]) 1
    RowsA1.G1.L111020200.masters 3 red22 = true := by
  decide +kernel

/-- The reduction of the master 22, `-1` times the label `[1, 1, 1, 0, 2, 0, 2, 0, 0]` of the
sector `1`. -/
theorem redHolds_22 (hL : LevHolds) : RedHolds 22 :=
  redHolds_of (b := 22) (c := -1) rfl (by norm_num) (by decide +kernel)
    (bigO_label (w := 3) certRed22 RowsA1.G1.L111020200.row
      (by simp [badSet, Finset.insert_subset_iff]) (by norm_num) hL
      RowsA1.G1.L111020200.q_low RowsA1.G1.L111020200.q_ne)

theorem certRed28 : certOk lev 117 28 10 128 [3, 1, 0, 0, 1, 0, 0, 6] RowsA1.G1.L111020300.box
    RowsA1.G1.L111020300.q 1 (1 * powSign [1, 1, 1, 0, 2, 0, 3, 0, 0]) 1
    RowsA1.G1.L111020300.masters 3 red28 = true := by
  decide +kernel

/-- The reduction of the master 28, `1` times the label `[1, 1, 1, 0, 2, 0, 3, 0, 0]` of the
sector `1`. -/
theorem redHolds_28 (hL : LevHolds) : RedHolds 28 :=
  redHolds_of (b := 28) (c := 1) rfl (by norm_num) (by decide +kernel)
    (bigO_label (w := 3) certRed28 RowsA1.G1.L111020300.row
      (by simp [badSet, Finset.insert_subset_iff]) (by norm_num) hL
      RowsA1.G1.L111020300.q_low RowsA1.G1.L111020300.q_ne)

theorem certRed30 : certOk lev 117 28 10 128 [3, 1, 0, 0, 1, 0, 0, 6] RowsA1.G1.L121020200.box
    RowsA1.G1.L121020200.q 1 (1 * powSign [1, 2, 1, 0, 2, 0, 2, 0, 0]) 1
    RowsA1.G1.L121020200.masters 3 red30 = true := by
  decide +kernel

/-- The reduction of the master 30, `1` times the label `[1, 2, 1, 0, 2, 0, 2, 0, 0]` of the
sector `1`. -/
theorem redHolds_30 (hL : LevHolds) : RedHolds 30 :=
  redHolds_of (b := 30) (c := 1) rfl (by norm_num) (by decide +kernel)
    (bigO_label (w := 3) certRed30 RowsA1.G1.L121020200.row
      (by simp [badSet, Finset.insert_subset_iff]) (by norm_num) hL
      RowsA1.G1.L121020200.q_low RowsA1.G1.L121020200.q_ne)

theorem certSlope22 : certOk lev 117 28 10 128 [3, 1, 0, 0, 1, 0, 0, 6] RowsA1.G1.L121020200.box
    RowsA1.G1.L121020200.q 1 (1 * powSign [1, 2, 1, 0, 2, 0, 2, 0, 0]) 1
    RowsA1.G1.L121020200.masters 3 slope22 = true := by
  decide +kernel

/-- The reduction of the derivative of the master 22, `1` times the label `[1, 2, 1, 0, 2, 0, 2,
0, 0]` of the sector `1`. -/
theorem slopeHolds_22 (hL : LevHolds) : SlopeHolds 22 :=
  slopeHolds_of (a := 22) (c := 1) (e := 1) rfl (by decide +kernel) (by norm_num)
    (by decide +kernel)
    (bigO_label (w := 3) certSlope22 RowsA1.G1.L121020200.row
      (by simp [badSet, Finset.insert_subset_iff]) (by norm_num) hL
      RowsA1.G1.L121020200.q_low RowsA1.G1.L121020200.q_ne)

theorem certSlope28 : certOk lev 123 34 10 128 [3, 2, 0, 0, 2, 0, 0, 6] RowsA1.G1.L121020300.box
    RowsA1.G1.L121020300.q 1 (-1 * powSign [1, 2, 1, 0, 2, 0, 3, 0, 0]) 1
    RowsA1.G1.L121020300.masters 3 slope28 = true := by
  decide +kernel

/-- The reduction of the derivative of the master 28, `-1` times the label `[1, 2, 1, 0, 2, 0, 3,
0, 0]` of the sector `1`. -/
theorem slopeHolds_28 (hL : LevHolds) : SlopeHolds 28 :=
  slopeHolds_of (a := 28) (c := -1) (e := 1) rfl (by decide +kernel) (by norm_num)
    (by decide +kernel)
    (bigO_label (w := 3) certSlope28 RowsA1.G1.L121020300.row
      (by simp [badSet, Finset.insert_subset_iff]) (by norm_num) hL
      RowsA1.G1.L121020300.q_low RowsA1.G1.L121020300.q_ne)

theorem certSlope30 : certOk lev 126 37 10 128 [3, 2, 1, 0, 2, 0, 0, 6] RowsA1.G1.L131020200.box
    RowsA1.G1.L131020200.q 1 (-2 * powSign [1, 3, 1, 0, 2, 0, 2, 0, 0]) 1
    RowsA1.G1.L131020200.masters 3 slope30 = true := by
  decide +kernel

/-- The reduction of the derivative of the master 30, `-2` times the label `[1, 3, 1, 0, 2, 0, 2,
0, 0]` of the sector `1`. -/
theorem slopeHolds_30 (hL : LevHolds) : SlopeHolds 30 :=
  slopeHolds_of (a := 30) (c := -2) (e := 2) rfl (by decide +kernel) (by norm_num)
    (by decide +kernel)
    (bigO_label (w := 3) certSlope30 RowsA1.G1.L131020200.row
      (by simp [badSet, Finset.insert_subset_iff]) (by norm_num) hL
      RowsA1.G1.L131020200.q_low RowsA1.G1.L131020200.q_ne)

end QED.FourLoop.SetThree.Num.FinStep

end
