/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.FinStep.Cert

/-!
# Reductions of masters from the certificates of the sector `0`, group 2

Generated file. For a master, or the derivative of a master, that is a multiple of a label with a
certificate, the kernel checks that the certificate and the reductions `lev` of its masters give the
combination `red` or `slope` of the integrals `cols`.
-/

@[expose] public section

namespace QED.FourLoop.SetThree.Num.FinStep

theorem certRed23 : certOk lev 117 28 10 128 [3, 0, 0, 0, 1, 0, 0, 6] RowsA0.G2.L111020200.box
    RowsA0.G2.L111020200.q 1 (-1 * powSign [1, 1, 1, 0, 2, 0, 2, 0, 0]) 0
    RowsA0.G2.L111020200.masters 3 red23 = true := by
  decide +kernel

/-- The reduction of the master 23, `-1` times the label `[1, 1, 1, 0, 2, 0, 2, 0, 0]` of the
sector `0`. -/
theorem redHolds_23 (hL : LevHolds) : RedHolds 23 :=
  redHolds_of (b := 23) (c := -1) rfl (by norm_num) (by decide +kernel)
    (bigO_label (w := 3) certRed23 RowsA0.G2.L111020200.row
      (by simp [badSet, Finset.insert_subset_iff]) (by norm_num) hL
      RowsA0.G2.L111020200.q_low RowsA0.G2.L111020200.q_ne)

theorem certRed25 : certOk lev 116 29 10 128 [3, 1, 0, 0, 1, 0, 0, 5] RowsA0.G2.L211010200.box
    RowsA0.G2.L211010200.q 1 (-1 * powSign [2, 1, 1, 0, 1, 0, 2, 0, 0]) 0
    RowsA0.G2.L211010200.masters 3 red25 = true := by
  decide +kernel

/-- The reduction of the master 25, `-1` times the label `[2, 1, 1, 0, 1, 0, 2, 0, 0]` of the
sector `0`. -/
theorem redHolds_25 (hL : LevHolds) : RedHolds 25 :=
  redHolds_of (b := 25) (c := -1) rfl (by norm_num) (by decide +kernel)
    (bigO_label (w := 3) certRed25 RowsA0.G2.L211010200.row
      (by simp [badSet, Finset.insert_subset_iff]) (by norm_num) hL
      RowsA0.G2.L211010200.q_low RowsA0.G2.L211010200.q_ne)

theorem certRed29 : certOk lev 125 37 10 128 [3, 1, 1, 0, 2, 0, 0, 6] RowsA0.G2.L111030200.box
    RowsA0.G2.L111030200.q 1 (1 * powSign [1, 1, 1, 0, 3, 0, 2, 0, 0]) 0
    RowsA0.G2.L111030200.masters 3 red29 = true := by
  decide +kernel

/-- The reduction of the master 29, `1` times the label `[1, 1, 1, 0, 3, 0, 2, 0, 0]` of the
sector `0`. -/
theorem redHolds_29 (hL : LevHolds) : RedHolds 29 :=
  redHolds_of (b := 29) (c := 1) rfl (by norm_num) (by decide +kernel)
    (bigO_label (w := 3) certRed29 RowsA0.G2.L111030200.row
      (by simp [badSet, Finset.insert_subset_iff]) (by norm_num) hL
      RowsA0.G2.L111030200.q_low RowsA0.G2.L111030200.q_ne)

theorem certSlope23 : certOk lev 124 36 10 128 [3, 1, 1, 0, 2, 0, 0, 6] RowsA0.G2.L211020200.box
    RowsA0.G2.L211020200.q 1 (1 * powSign [2, 1, 1, 0, 2, 0, 2, 0, 0]) 0
    RowsA0.G2.L211020200.masters 3 slope23 = true := by
  decide +kernel

/-- The reduction of the derivative of the master 23, `1` times the label `[2, 1, 1, 0, 2, 0, 2,
0, 0]` of the sector `0`. -/
theorem slopeHolds_23 (hL : LevHolds) : SlopeHolds 23 :=
  slopeHolds_of (a := 23) (c := 1) (e := 1) rfl (by decide +kernel) (by norm_num)
    (by decide +kernel)
    (bigO_label (w := 3) certSlope23 RowsA0.G2.L211020200.row
      (by simp [badSet, Finset.insert_subset_iff]) (by norm_num) hL
      RowsA0.G2.L211020200.q_low RowsA0.G2.L211020200.q_ne)

theorem certSlope25 : certOk lev 127 39 10 128 [3, 2, 1, 0, 2, 0, 0, 6] RowsA0.G2.L311010200.box
    RowsA0.G2.L311010200.q 1 (2 * powSign [3, 1, 1, 0, 1, 0, 2, 0, 0]) 0
    RowsA0.G2.L311010200.masters 3 slope25 = true := by
  decide +kernel

/-- The reduction of the derivative of the master 25, `2` times the label `[3, 1, 1, 0, 1, 0, 2,
0, 0]` of the sector `0`. -/
theorem slopeHolds_25 (hL : LevHolds) : SlopeHolds 25 :=
  slopeHolds_of (a := 25) (c := 2) (e := 2) rfl (by decide +kernel) (by norm_num)
    (by decide +kernel)
    (bigO_label (w := 3) certSlope25 RowsA0.G2.L311010200.row
      (by simp [badSet, Finset.insert_subset_iff]) (by norm_num) hL
      RowsA0.G2.L311010200.q_low RowsA0.G2.L311010200.q_ne)

theorem certSlope29 : certOk lev 134 46 10 128 [3, 2, 2, 0, 3, 0, 0, 6] RowsA0.G2.L211030200.box
    RowsA0.G2.L211030200.q 1 (-1 * powSign [2, 1, 1, 0, 3, 0, 2, 0, 0]) 0
    RowsA0.G2.L211030200.masters 3 slope29 = true := by
  decide +kernel

/-- The reduction of the derivative of the master 29, `-1` times the label `[2, 1, 1, 0, 3, 0, 2,
0, 0]` of the sector `0`. -/
theorem slopeHolds_29 (hL : LevHolds) : SlopeHolds 29 :=
  slopeHolds_of (a := 29) (c := -1) (e := 1) rfl (by decide +kernel) (by norm_num)
    (by decide +kernel)
    (bigO_label (w := 3) certSlope29 RowsA0.G2.L211030200.row
      (by simp [badSet, Finset.insert_subset_iff]) (by norm_num) hL
      RowsA0.G2.L211030200.q_low RowsA0.G2.L211030200.q_ne)

end QED.FourLoop.SetThree.Num.FinStep

end
