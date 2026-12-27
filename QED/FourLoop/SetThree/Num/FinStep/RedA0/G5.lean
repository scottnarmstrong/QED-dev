/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.FinStep.CertDen

/-!
# Reductions of masters from the certificates of the sector `0`, group 5

Generated file. For a master, or the derivative of a master, that is a multiple of a label with a
certificate, the kernel checks that the certificate and the reductions `lev` of its masters give the
combination `red` or `slope` of the integrals `cols`.
-/

@[expose] public section

open QED.Algebra.CompactCert (Poly3)

namespace QED.FourLoop.SetThree.Num.FinStep

theorem certRed12 : certOk lev 102 17 11 512 [4] RowsA0.G5.L000120220.box RowsA0.G5.L000120220.q 1
    (-1 * powSign [0, 0, 0, 1, 2, 0, 2, 2, 0]) 0 RowsA0.G5.L000120220.masters 3 red12 = true := by
  decide +kernel

/-- The reduction of the master 12, `-1` times the label `[0, 0, 0, 1, 2, 0, 2, 2, 0]` of the
sector `0`. -/
theorem redHolds_12 (hL : LevHolds) : RedHolds 12 :=
  redHolds_of (b := 12) (c := -1) rfl (by norm_num) (by decide +kernel)
    (bigO_label (w := 3) certRed12 RowsA0.G5.L000120220.row
      (by simp [badSet]) (by norm_num) hL
      RowsA0.G5.L000120220.q_low RowsA0.G5.L000120220.q_ne)

theorem certRed20 : certOk lev 109 22 11 1536 [4, 0, 0, 0, 1] RowsA0.G5.L100110220.box
    RowsA0.G5.L100110220.q 1 (-1 * powSign [1, 0, 0, 1, 1, 0, 2, 2, 0]) 0
    RowsA0.G5.L100110220.masters 3 red20 = true := by
  decide +kernel

/-- The reduction of the master 20, `-1` times the label `[1, 0, 0, 1, 1, 0, 2, 2, 0]` of the
sector `0`. -/
theorem redHolds_20 (hL : LevHolds) : RedHolds 20 :=
  redHolds_of (b := 20) (c := -1) rfl (by norm_num) (by decide +kernel)
    (bigO_label (w := 3) certRed20 RowsA0.G5.L100110220.row
      (by simp [badSet, Finset.insert_subset_iff]) (by norm_num) hL
      RowsA0.G5.L100110220.q_low RowsA0.G5.L100110220.q_ne)

theorem certRed27 : certOk lev 124 31 11 24576 [4, 1, 0, 0, 2, 1] RowsA0.G5.L100110230.box
    RowsA0.G5.L100110230.q 1 (1 * powSign [1, 0, 0, 1, 1, 0, 2, 3, 0]) 0
    RowsA0.G5.L100110230.masters 3 red27 = true := by
  decide +kernel

/-- The reduction of the master 27, `1` times the label `[1, 0, 0, 1, 1, 0, 2, 3, 0]` of the
sector `0`. -/
theorem redHolds_27 (hL : LevHolds) : RedHolds 27 :=
  redHolds_of (b := 27) (c := 1) rfl (by norm_num) (by decide +kernel)
    (bigO_label (w := 3) certRed27 RowsA0.G5.L100110230.row
      (by simp [badSet, Finset.insert_subset_iff]) (by norm_num) hL
      RowsA0.G5.L100110230.q_low RowsA0.G5.L100110230.q_ne)

theorem certRed33 : certOk lev 109 25 8 64 [3, 0, 0, 0, 2] RowsA0.G5.L101110210.box
    RowsA0.G5.L101110210.q 0 (-1 * powSign [1, 0, 1, 1, 1, 0, 2, 1, 0]) 0
    RowsA0.G5.L101110210.masters 2 red33 = true := by
  decide +kernel

/-- The reduction of the master 33, `-1` times the label `[1, 0, 1, 1, 1, 0, 2, 1, 0]` of the
sector `0`. -/
theorem redHolds_33 (hL : LevHolds) : RedHolds 33 :=
  redHolds_of (b := 33) (c := -1) rfl (by norm_num) (by decide +kernel)
    (bigO_label (w := 2) certRed33 RowsA0.G5.L101110210.row
      (by simp [badSet, Finset.insert_subset_iff]) (by norm_num) hL
      RowsA0.G5.L101110210.q_low RowsA0.G5.L101110210.q_ne)

/-- Terms of higher order in `d - 4` of the denominator for the master 43. -/
def denRed43 : Poly3 := [(5, 6, 0, 183005872128), (6, 6, 0, -457514680320), (7, 6, 0,
  343136010240), (8, 6, 0, -22875734016), (9, 6, 0, -73631268864), (10, 6, 0, 33241300992), (11,
  6, 0, -5718933504), (12, 6, 0, 357433344)]

theorem certRed43 : certOk lev 120 32 10 3072 [4, 1, 0, 0, 3] RowsA0.G5.L101110310.box
    (RowsA0.G5.L101110310.q ++ denRed43) 1 (1 * powSign [1, 0, 1, 1, 1, 0, 3, 1, 0]) 0
    RowsA0.G5.L101110310.masters 2 red43 = true := by
  decide +kernel

/-- The reduction of the master 43, `1` times the label `[1, 0, 1, 1, 1, 0, 3, 1, 0]` of the
sector `0`. -/
theorem redHolds_43 (hL : LevHolds) : RedHolds 43 :=
  redHolds_of (b := 43) (c := 1) rfl (by norm_num) (by decide +kernel)
    (bigO_label_den (p := 3) (w := 2) certRed43 RowsA0.G5.L101110310.row
      (by simp [badSet, Finset.insert_subset_iff]) (by norm_num) hL
      RowsA0.G5.L101110310.q_low RowsA0.G5.L101110310.q_ne
      (by decide +kernel) (PoleAll.poles_of_bound (by decide +kernel)) (by norm_num))

theorem certSlope20 : certOk lev 120 31 11 1536 [4, 1, 0, 0, 2, 1] RowsA0.G5.L200110220.box
    RowsA0.G5.L200110220.q 1 (1 * powSign [2, 0, 0, 1, 1, 0, 2, 2, 0]) 0
    RowsA0.G5.L200110220.masters 3 slope20 = true := by
  decide +kernel

/-- The reduction of the derivative of the master 20, `1` times the label `[2, 0, 0, 1, 1, 0, 2,
2, 0]` of the sector `0`. -/
theorem slopeHolds_20 (hL : LevHolds) : SlopeHolds 20 :=
  slopeHolds_of (a := 20) (c := 1) (e := 1) rfl (by decide +kernel) (by norm_num)
    (by decide +kernel)
    (bigO_label (w := 3) certSlope20 RowsA0.G5.L200110220.row
      (by simp [badSet, Finset.insert_subset_iff]) (by norm_num) hL
      RowsA0.G5.L200110220.q_low RowsA0.G5.L200110220.q_ne)

theorem certSlope27 : certOk lev 138 39 11 24576 [4, 2, 0, 0, 3, 2] RowsA0.G5.L200110230.box
    RowsA0.G5.L200110230.q 1 (-1 * powSign [2, 0, 0, 1, 1, 0, 2, 3, 0]) 0
    RowsA0.G5.L200110230.masters 3 slope27 = true := by
  decide +kernel

/-- The reduction of the derivative of the master 27, `-1` times the label `[2, 0, 0, 1, 1, 0, 2,
3, 0]` of the sector `0`. -/
theorem slopeHolds_27 (hL : LevHolds) : SlopeHolds 27 :=
  slopeHolds_of (a := 27) (c := -1) (e := 1) rfl (by decide +kernel) (by norm_num)
    (by decide +kernel)
    (bigO_label (w := 3) certSlope27 RowsA0.G5.L200110230.row
      (by simp [badSet, Finset.insert_subset_iff]) (by norm_num) hL
      RowsA0.G5.L200110230.q_low RowsA0.G5.L200110230.q_ne)

theorem certSlope33 : certOk lev 115 30 8 192 [3, 1, 0, 0, 3] RowsA0.G5.L201110210.box
    RowsA0.G5.L201110210.q 0 (1 * powSign [2, 0, 1, 1, 1, 0, 2, 1, 0]) 0
    RowsA0.G5.L201110210.masters 2 slope33 = true := by
  decide +kernel

/-- The reduction of the derivative of the master 33, `1` times the label `[2, 0, 1, 1, 1, 0, 2,
1, 0]` of the sector `0`. -/
theorem slopeHolds_33 (hL : LevHolds) : SlopeHolds 33 :=
  slopeHolds_of (a := 33) (c := 1) (e := 1) rfl (by decide +kernel) (by norm_num)
    (by decide +kernel)
    (bigO_label (w := 2) certSlope33 RowsA0.G5.L201110210.row
      (by simp [badSet, Finset.insert_subset_iff]) (by norm_num) hL
      RowsA0.G5.L201110210.q_low RowsA0.G5.L201110210.q_ne)

/-- Terms of higher order in `d - 4` of the denominator for the derivative of the master 43. -/
def denSlope43 : Poly3 := [(6, 6, 0, -226825812836352), (7, 6, 0, 773857543716864), (8, 6, 0,
  -988296939307008), (9, 6, 0, 533253744230400), (10, 6, 0, -26176181501952), (11, 6, 0,
  -114668920111104), (12, 6, 0, 62899123912704), (13, 6, 0, -16118092136448), (14, 6, 0,
  2227623690240), (15, 6, 0, -156237299712), (16, 6, 0, 4147642368)]

theorem certSlope43 : certOk lev 142 42 10 3072 [4, 2, 0, 0, 4, 1] RowsA0.G5.L201110310.box
    (RowsA0.G5.L201110310.q ++ denSlope43) 1 (-1 * powSign [2, 0, 1, 1, 1, 0, 3, 1, 0]) 0
    RowsA0.G5.L201110310.masters 2 slope43 = true := by
  decide +kernel

/-- The reduction of the derivative of the master 43, `-1` times the label `[2, 0, 1, 1, 1, 0, 3,
1, 0]` of the sector `0`. -/
theorem slopeHolds_43 (hL : LevHolds) : SlopeHolds 43 :=
  slopeHolds_of (a := 43) (c := -1) (e := 1) rfl (by decide +kernel) (by norm_num)
    (by decide +kernel)
    (bigO_label_den (p := 3) (w := 2) certSlope43 RowsA0.G5.L201110310.row
      (by simp [badSet, Finset.insert_subset_iff]) (by norm_num) hL
      RowsA0.G5.L201110310.q_low RowsA0.G5.L201110310.q_ne
      (by decide +kernel) (PoleAll.poles_of_bound (by decide +kernel)) (by norm_num))

end QED.FourLoop.SetThree.Num.FinStep

end
