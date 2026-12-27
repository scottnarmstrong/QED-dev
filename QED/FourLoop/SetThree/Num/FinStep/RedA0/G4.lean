/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.FinStep.Cert

/-!
# Reductions of masters from the certificates of the sector `0`, group 4

Generated file. For a master, or the derivative of a master, that is a multiple of a label with a
certificate, the kernel checks that the certificate and the reductions `lev` of its masters give the
combination `red` or `slope` of the integrals `cols`.
-/

@[expose] public section

namespace QED.FourLoop.SetThree.Num.FinStep

theorem certRed14 : certOk lev 107 22 9 128 [3, 0, 0, 0, 1, 1] RowsA0.G4.L100020220.box
    RowsA0.G4.L100020220.q 0 (-1 * powSign [1, 0, 0, 0, 2, 0, 2, 2, 0]) 0
    RowsA0.G4.L100020220.masters 3 red14 = true := by
  decide +kernel

/-- The reduction of the master 14, `-1` times the label `[1, 0, 0, 0, 2, 0, 2, 2, 0]` of the
sector `0`. -/
theorem redHolds_14 (hL : LevHolds) : RedHolds 14 :=
  redHolds_of (b := 14) (c := -1) rfl (by norm_num) (by decide +kernel)
    (bigO_label (w := 3) certRed14 RowsA0.G4.L100020220.row
      (by simp [badSet, Finset.insert_subset_iff]) (by norm_num) hL
      RowsA0.G4.L100020220.q_low RowsA0.G4.L100020220.q_ne)

theorem certRed15 : certOk lev 112 26 9 384 [3, 1, 0, 0, 1, 1] RowsA0.G4.L200010220.box
    RowsA0.G4.L200010220.q 0 (-1 * powSign [2, 0, 0, 0, 1, 0, 2, 2, 0]) 0
    RowsA0.G4.L200010220.masters 3 red15 = true := by
  decide +kernel

/-- The reduction of the master 15, `-1` times the label `[2, 0, 0, 0, 1, 0, 2, 2, 0]` of the
sector `0`. -/
theorem redHolds_15 (hL : LevHolds) : RedHolds 15 :=
  redHolds_of (b := 15) (c := -1) rfl (by norm_num) (by decide +kernel)
    (bigO_label (w := 3) certRed15 RowsA0.G4.L200010220.row
      (by simp [badSet, Finset.insert_subset_iff]) (by norm_num) hL
      RowsA0.G4.L200010220.q_low RowsA0.G4.L200010220.q_ne)

theorem certRed16 : certOk lev 121 32 9 384 [3, 1, 0, 0, 2, 2] RowsA0.G4.L100020230.box
    RowsA0.G4.L100020230.q 0 (1 * powSign [1, 0, 0, 0, 2, 0, 2, 3, 0]) 0
    RowsA0.G4.L100020230.masters 3 red16 = true := by
  decide +kernel

/-- The reduction of the master 16, `1` times the label `[1, 0, 0, 0, 2, 0, 2, 3, 0]` of the
sector `0`. -/
theorem redHolds_16 (hL : LevHolds) : RedHolds 16 :=
  redHolds_of (b := 16) (c := 1) rfl (by norm_num) (by decide +kernel)
    (bigO_label (w := 3) certRed16 RowsA0.G4.L100020230.row
      (by simp [badSet, Finset.insert_subset_iff]) (by norm_num) hL
      RowsA0.G4.L100020230.q_low RowsA0.G4.L100020230.q_ne)

theorem certRed44 : certOk lev 127 38 9 384 [3, 1, 0, 0, 2, 0, 0, 5] RowsA0.G4.L111020210.box
    RowsA0.G4.L111020210.q 1 (1 * powSign [1, 1, 1, 0, 2, 0, 2, 1, 0]) 0
    RowsA0.G4.L111020210.masters 2 red44 = true := by
  decide +kernel

/-- The reduction of the master 44, `1` times the label `[1, 1, 1, 0, 2, 0, 2, 1, 0]` of the
sector `0`. -/
theorem redHolds_44 (hL : LevHolds) : RedHolds 44 :=
  redHolds_of (b := 44) (c := 1) rfl (by norm_num) (by decide +kernel)
    (bigO_label (w := 2) certRed44 RowsA0.G4.L111020210.row
      (by simp [badSet, Finset.insert_subset_iff]) (by norm_num) hL
      RowsA0.G4.L111020210.q_low RowsA0.G4.L111020210.q_ne)

theorem certSlope14 : certOk lev 117 30 9 128 [3, 1, 0, 0, 2, 2] RowsA0.G4.L200020220.box
    RowsA0.G4.L200020220.q 0 (1 * powSign [2, 0, 0, 0, 2, 0, 2, 2, 0]) 0
    RowsA0.G4.L200020220.masters 3 slope14 = true := by
  decide +kernel

/-- The reduction of the derivative of the master 14, `1` times the label `[2, 0, 0, 0, 2, 0, 2,
2, 0]` of the sector `0`. -/
theorem slopeHolds_14 (hL : LevHolds) : SlopeHolds 14 :=
  slopeHolds_of (a := 14) (c := 1) (e := 1) rfl (by decide +kernel) (by norm_num)
    (by decide +kernel)
    (bigO_label (w := 3) certSlope14 RowsA0.G4.L200020220.row
      (by simp [badSet, Finset.insert_subset_iff]) (by norm_num) hL
      RowsA0.G4.L200020220.q_low RowsA0.G4.L200020220.q_ne)

theorem certSlope15 : certOk lev 123 34 9 384 [3, 2, 0, 0, 2, 2] RowsA0.G4.L300010220.box
    RowsA0.G4.L300010220.q 0 (2 * powSign [3, 0, 0, 0, 1, 0, 2, 2, 0]) 0
    RowsA0.G4.L300010220.masters 3 slope15 = true := by
  decide +kernel

/-- The reduction of the derivative of the master 15, `2` times the label `[3, 0, 0, 0, 1, 0, 2,
2, 0]` of the sector `0`. -/
theorem slopeHolds_15 (hL : LevHolds) : SlopeHolds 15 :=
  slopeHolds_of (a := 15) (c := 2) (e := 2) rfl (by decide +kernel) (by norm_num)
    (by decide +kernel)
    (bigO_label (w := 3) certSlope15 RowsA0.G4.L300010220.row
      (by simp [badSet, Finset.insert_subset_iff]) (by norm_num) hL
      RowsA0.G4.L300010220.q_low RowsA0.G4.L300010220.q_ne)

theorem certSlope16 : certOk lev 130 40 9 384 [3, 2, 0, 0, 3, 3] RowsA0.G4.L200020230.box
    RowsA0.G4.L200020230.q 0 (-1 * powSign [2, 0, 0, 0, 2, 0, 2, 3, 0]) 0
    RowsA0.G4.L200020230.masters 3 slope16 = true := by
  decide +kernel

/-- The reduction of the derivative of the master 16, `-1` times the label `[2, 0, 0, 0, 2, 0, 2,
3, 0]` of the sector `0`. -/
theorem slopeHolds_16 (hL : LevHolds) : SlopeHolds 16 :=
  slopeHolds_of (a := 16) (c := -1) (e := 1) rfl (by decide +kernel) (by norm_num)
    (by decide +kernel)
    (bigO_label (w := 3) certSlope16 RowsA0.G4.L200020230.row
      (by simp [badSet, Finset.insert_subset_iff]) (by norm_num) hL
      RowsA0.G4.L200020230.q_low RowsA0.G4.L200020230.q_ne)

theorem certSlope35 : certOk lev 126 37 9 384 [3, 1, 0, 0, 2, 0, 0, 5] RowsA0.G4.L211020110.box
    RowsA0.G4.L211020110.q 1 (1 * powSign [2, 1, 1, 0, 2, 0, 1, 1, 0]) 0
    RowsA0.G4.L211020110.masters 2 slope35 = true := by
  decide +kernel

/-- The reduction of the derivative of the master 35, `1` times the label `[2, 1, 1, 0, 2, 0, 1,
1, 0]` of the sector `0`. -/
theorem slopeHolds_35 (hL : LevHolds) : SlopeHolds 35 :=
  slopeHolds_of (a := 35) (c := 1) (e := 1) rfl (by decide +kernel) (by norm_num)
    (by decide +kernel)
    (bigO_label (w := 2) certSlope35 RowsA0.G4.L211020110.row
      (by simp [badSet, Finset.insert_subset_iff]) (by norm_num) hL
      RowsA0.G4.L211020110.q_low RowsA0.G4.L211020110.q_ne)

theorem certSlope38 : certOk lev 129 40 9 384 [3, 2, 0, 0, 2, 0, 0, 5] RowsA0.G4.L311010110.box
    RowsA0.G4.L311010110.q 1 (2 * powSign [3, 1, 1, 0, 1, 0, 1, 1, 0]) 0
    RowsA0.G4.L311010110.masters 2 slope38 = true := by
  decide +kernel

/-- The reduction of the derivative of the master 38, `2` times the label `[3, 1, 1, 0, 1, 0, 1,
1, 0]` of the sector `0`. -/
theorem slopeHolds_38 (hL : LevHolds) : SlopeHolds 38 :=
  slopeHolds_of (a := 38) (c := 2) (e := 2) rfl (by decide +kernel) (by norm_num)
    (by decide +kernel)
    (bigO_label (w := 2) certSlope38 RowsA0.G4.L311010110.row
      (by simp [badSet, Finset.insert_subset_iff]) (by norm_num) hL
      RowsA0.G4.L311010110.q_low RowsA0.G4.L311010110.q_ne)

theorem certSlope44 : certOk lev 137 46 9 384 [3, 2, 0, 0, 3, 1, 0, 5] RowsA0.G4.L211020210.box
    RowsA0.G4.L211020210.q 1 (-1 * powSign [2, 1, 1, 0, 2, 0, 2, 1, 0]) 0
    RowsA0.G4.L211020210.masters 2 slope44 = true := by
  decide +kernel

/-- The reduction of the derivative of the master 44, `-1` times the label `[2, 1, 1, 0, 2, 0, 2,
1, 0]` of the sector `0`. -/
theorem slopeHolds_44 (hL : LevHolds) : SlopeHolds 44 :=
  slopeHolds_of (a := 44) (c := -1) (e := 1) rfl (by decide +kernel) (by norm_num)
    (by decide +kernel)
    (bigO_label (w := 2) certSlope44 RowsA0.G4.L211020210.row
      (by simp [badSet, Finset.insert_subset_iff]) (by norm_num) hL
      RowsA0.G4.L211020210.q_low RowsA0.G4.L211020210.q_ne)

end QED.FourLoop.SetThree.Num.FinStep

end
