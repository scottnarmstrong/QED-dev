/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.FinStep.CertDen

/-!
# Reductions of masters from the certificates of the sector `6`, group 5

Generated file. For a master, or the derivative of a master, that is a multiple of a label with a
certificate, the kernel checks that the certificate and the reductions `lev` of its masters give the
combination `red` or `slope` of the integrals `cols`.
-/

@[expose] public section

open QED.Algebra.CompactCert (Poly3)

namespace QED.FourLoop.SetThree.Num.FinStep

theorem certRed59 : certOk lev 109 29 9 128 [3, 1, 0, 0, 2] RowsC0.G5.L111102010.box
    RowsC0.G5.L111102010.q 1 (-1 * powSign [1, 1, 1, 1, 0, 2, 0, 1, 0]) 6
    RowsC0.G5.L111102010.masters 2 red59 = true := by
  decide +kernel

/-- The reduction of the master 59, `-1` times the label `[1, 1, 1, 1, 0, 2, 0, 1, 0]` of the
sector `6`. -/
theorem redHolds_59 (hL : LevHolds) : RedHolds 59 :=
  redHolds_of (b := 59) (c := -1) rfl (by norm_num) (by decide +kernel)
    (bigO_label (w := 2) certRed59 RowsC0.G5.L111102010.row
      (by simp [badSet, Finset.insert_subset_iff]) (by norm_num) hL
      RowsC0.G5.L111102010.q_low RowsC0.G5.L111102010.q_ne)

/-- Terms of higher order in `d - 4` of the denominator for the master 64. -/
def denRed64 : Poly3 := [(4, 8, 0, 5714214912), (4, 9, 0, -3501195264), (5, 8, 0, -12856983552),
  (5, 9, 0, 7877689344), (6, 8, 0, 9927475200), (6, 9, 0, -6379388928), (7, 8, 0, -3087544320),
  (7, 9, 0, 2410942464), (8, 8, 0, 266941440), (8, 9, 0, -441676800), (9, 8, 0, 42607872), (9, 9,
  0, 34152192), (10, 8, 0, -6711552), (10, 9, 0, -523008)]

theorem certRed64 : certOk lev 114 36 13 128 [5, 2, 0, 0, 3] RowsC0.G5.L111101210.box
    (RowsC0.G5.L111101210.q ++ denRed64) 3 (1 * powSign [1, 1, 1, 1, 0, 1, 2, 1, 0]) 6
    RowsC0.G5.L111101210.masters 2 red64 = true := by
  decide +kernel

/-- The reduction of the master 64, `1` times the label `[1, 1, 1, 1, 0, 1, 2, 1, 0]` of the
sector `6`. -/
theorem redHolds_64 (hL : LevHolds) : RedHolds 64 :=
  redHolds_of (b := 64) (c := 1) rfl (by norm_num) (by decide +kernel)
    (bigO_label_den (p := 3) (w := 2) certRed64 RowsC0.G5.L111101210.row
      (by simp [badSet, Finset.insert_subset_iff]) (by norm_num) hL
      RowsC0.G5.L111101210.q_low RowsC0.G5.L111101210.q_ne
      (by decide +kernel) (PoleAll.poles_of_bound (by decide +kernel)) (by norm_num))

/-- Terms of higher order in `d - 4` of the denominator for the master 65. -/
def denRed65 : Poly3 := [(4, 7, 0, 40362835968), (5, 7, 0, -110997798912), (6, 7, 0,
  116626194432), (7, 7, 0, -59333419008), (8, 7, 0, 14773819392), (9, 7, 0, -1377151488), (10, 7,
  0, -69633792), (11, 7, 0, 15153408)]

theorem certRed65 : certOk lev 114 36 11 128 [4, 2, 0, 0, 3] RowsC0.G5.L111102110.box
    (RowsC0.G5.L111102110.q ++ denRed65) 2 (1 * powSign [1, 1, 1, 1, 0, 2, 1, 1, 0]) 6
    RowsC0.G5.L111102110.masters 2 red65 = true := by
  decide +kernel

/-- The reduction of the master 65, `1` times the label `[1, 1, 1, 1, 0, 2, 1, 1, 0]` of the
sector `6`. -/
theorem redHolds_65 (hL : LevHolds) : RedHolds 65 :=
  redHolds_of (b := 65) (c := 1) rfl (by norm_num) (by decide +kernel)
    (bigO_label_den (p := 3) (w := 2) certRed65 RowsC0.G5.L111102110.row
      (by simp [badSet, Finset.insert_subset_iff]) (by norm_num) hL
      RowsC0.G5.L111102110.q_low RowsC0.G5.L111102110.q_ne
      (by decide +kernel) (PoleAll.poles_of_bound (by decide +kernel)) (by norm_num))

/-- Terms of higher order in `d - 4` of the denominator for the master 85. -/
def denRed85 : Poly3 := [(5, 8, 0, -45713719296), (5, 9, 0, 28009562112), (6, 8, 0, 137141157888),
  (6, 9, 0, -84028686336), (7, 8, 0, -162275917824), (7, 9, 0, 101802442752), (8, 8, 0,
  97122189312), (8, 9, 0, -65441562624), (9, 8, 0, -30588272640), (9, 9, 0, 24378458112), (10, 8,
  0, 4348329984), (10, 9, 0, -5334220800), (11, 8, 0, 42398208), (11, 9, 0, 650774016), (12, 8, 0,
  -82877184), (12, 9, 0, -37290240), (13, 8, 0, 6711552), (13, 9, 0, 523008)]

theorem certRed85 : certOk lev 119 42 13 128 [5, 3, 0, 0, 4] RowsC0.G5.L211101210.box
    (RowsC0.G5.L211101210.q ++ denRed85) 3 (-1 * powSign [2, 1, 1, 1, 0, 1, 2, 1, 0]) 6
    RowsC0.G5.L211101210.masters 2 red85 = true := by
  decide +kernel

/-- The reduction of the master 85, `-1` times the label `[2, 1, 1, 1, 0, 1, 2, 1, 0]` of the
sector `6`. -/
theorem redHolds_85 (hL : LevHolds) : RedHolds 85 :=
  redHolds_of (b := 85) (c := -1) rfl (by norm_num) (by decide +kernel)
    (bigO_label_den (p := 3) (w := 2) certRed85 RowsC0.G5.L211101210.row
      (by simp [badSet, Finset.insert_subset_iff]) (by norm_num) hL
      RowsC0.G5.L211101210.q_low RowsC0.G5.L211101210.q_ne
      (by decide +kernel) (PoleAll.poles_of_bound (by decide +kernel)) (by norm_num))

theorem certSlope59 : certOk lev 111 32 9 128 [3, 2, 0, 0, 3] RowsC0.G5.L211102010.box
    RowsC0.G5.L211102010.q 1 (1 * powSign [2, 1, 1, 1, 0, 2, 0, 1, 0]) 6
    RowsC0.G5.L211102010.masters 2 slope59 = true := by
  decide +kernel

/-- The reduction of the derivative of the master 59, `1` times the label `[2, 1, 1, 1, 0, 2, 0,
1, 0]` of the sector `6`. -/
theorem slopeHolds_59 (hL : LevHolds) : SlopeHolds 59 :=
  slopeHolds_of (a := 59) (c := 1) (e := 1) rfl (by decide +kernel) (by norm_num)
    (by decide +kernel)
    (bigO_label (w := 2) certSlope59 RowsC0.G5.L211102010.row
      (by simp [badSet, Finset.insert_subset_iff]) (by norm_num) hL
      RowsC0.G5.L211102010.q_low RowsC0.G5.L211102010.q_ne)

/-- Terms of higher order in `d - 4` of the denominator for the derivative of the master 64. -/
def denSlope64 : Poly3 := [(5, 8, 0, -45713719296), (5, 9, 0, 28009562112), (6, 8, 0,
  137141157888), (6, 9, 0, -84028686336), (7, 8, 0, -162275917824), (7, 9, 0, 101802442752), (8,
  8, 0, 97122189312), (8, 9, 0, -65441562624), (9, 8, 0, -30588272640), (9, 9, 0, 24378458112),
  (10, 8, 0, 4348329984), (10, 9, 0, -5334220800), (11, 8, 0, 42398208), (11, 9, 0, 650774016),
  (12, 8, 0, -82877184), (12, 9, 0, -37290240), (13, 8, 0, 6711552), (13, 9, 0, 523008)]

theorem certSlope64 : certOk lev 119 42 13 128 [5, 3, 0, 0, 4] RowsC0.G5.L211101210.box
    (RowsC0.G5.L211101210.q ++ denSlope64) 3 (-1 * powSign [2, 1, 1, 1, 0, 1, 2, 1, 0]) 6
    RowsC0.G5.L211101210.masters 2 slope64 = true := by
  decide +kernel

/-- The reduction of the derivative of the master 64, `-1` times the label `[2, 1, 1, 1, 0, 1, 2,
1, 0]` of the sector `6`. -/
theorem slopeHolds_64 (hL : LevHolds) : SlopeHolds 64 :=
  slopeHolds_of (a := 64) (c := -1) (e := 1) rfl (by decide +kernel) (by norm_num)
    (by decide +kernel)
    (bigO_label_den (p := 3) (w := 2) certSlope64 RowsC0.G5.L211101210.row
      (by simp [badSet, Finset.insert_subset_iff]) (by norm_num) hL
      RowsC0.G5.L211101210.q_low RowsC0.G5.L211101210.q_ne
      (by decide +kernel) (PoleAll.poles_of_bound (by decide +kernel)) (by norm_num))

/-- Terms of higher order in `d - 4` of the denominator for the derivative of the master 65. -/
def denSlope65 : Poly3 := [(5, 7, 0, -45713719296), (6, 7, 0, 137141157888), (7, 7, 0,
  -162275917824), (8, 7, 0, 97122189312), (9, 7, 0, -30588272640), (10, 7, 0, 4348329984), (11, 7,
  0, 42398208), (12, 7, 0, -82877184), (13, 7, 0, 6711552)]

theorem certSlope65 : certOk lev 119 41 11 128 [4, 3, 0, 0, 4] RowsC0.G5.L211102110.box
    (RowsC0.G5.L211102110.q ++ denSlope65) 2 (-1 * powSign [2, 1, 1, 1, 0, 2, 1, 1, 0]) 6
    RowsC0.G5.L211102110.masters 2 slope65 = true := by
  decide +kernel

/-- The reduction of the derivative of the master 65, `-1` times the label `[2, 1, 1, 1, 0, 2, 1,
1, 0]` of the sector `6`. -/
theorem slopeHolds_65 (hL : LevHolds) : SlopeHolds 65 :=
  slopeHolds_of (a := 65) (c := -1) (e := 1) rfl (by decide +kernel) (by norm_num)
    (by decide +kernel)
    (bigO_label_den (p := 3) (w := 2) certSlope65 RowsC0.G5.L211102110.row
      (by simp [badSet, Finset.insert_subset_iff]) (by norm_num) hL
      RowsC0.G5.L211102110.q_low RowsC0.G5.L211102110.q_ne
      (by decide +kernel) (PoleAll.poles_of_bound (by decide +kernel)) (by norm_num))

/-- Terms of higher order in `d - 4` of the denominator for the derivative of the master 85. -/
def denSlope85 : Poly3 := [(6, 8, 0, -182854877184), (6, 9, 0, 112038248448), (7, 8, 0,
  594278350848), (7, 9, 0, -364124307456), (8, 8, 0, -786244829184), (8, 9, 0, 491238457344), (9,
  8, 0, 550764675072), (9, 9, 0, -363568693248), (10, 8, 0, -219475279872), (10, 9, 0,
  162955395072), (11, 8, 0, 47981592576), (11, 9, 0, -45715341312), (12, 8, 0, -4178737152), (12,
  9, 0, 7937316864), (13, 8, 0, -373906944), (13, 9, 0, -799934976), (14, 8, 0, 109723392), (14,
  9, 0, 39382272), (15, 8, 0, -6711552), (15, 9, 0, -523008)]

theorem certSlope85 : certOk lev 125 47 13 128 [5, 4, 0, 0, 5] RowsC0.G5.L311101210.box
    (RowsC0.G5.L311101210.q ++ denSlope85) 3 (2 * powSign [3, 1, 1, 1, 0, 1, 2, 1, 0]) 6
    RowsC0.G5.L311101210.masters 2 slope85 = true := by
  decide +kernel

/-- The reduction of the derivative of the master 85, `2` times the label `[3, 1, 1, 1, 0, 1, 2,
1, 0]` of the sector `6`. -/
theorem slopeHolds_85 (hL : LevHolds) : SlopeHolds 85 :=
  slopeHolds_of (a := 85) (c := 2) (e := 2) rfl (by decide +kernel) (by norm_num)
    (by decide +kernel)
    (bigO_label_den (p := 3) (w := 2) certSlope85 RowsC0.G5.L311101210.row
      (by simp [badSet, Finset.insert_subset_iff]) (by norm_num) hL
      RowsC0.G5.L311101210.q_low RowsC0.G5.L311101210.q_ne
      (by decide +kernel) (PoleAll.poles_of_bound (by decide +kernel)) (by norm_num))

theorem certSlope87 : certOk lev 119 39 9 128 [3, 3, 0, 0, 4] RowsC0.G5.L311101110.box
    RowsC0.G5.L311101110.q 1 (2 * powSign [3, 1, 1, 1, 0, 1, 1, 1, 0]) 6
    RowsC0.G5.L311101110.masters 2 slope87 = true := by
  decide +kernel

/-- The reduction of the derivative of the master 87, `2` times the label `[3, 1, 1, 1, 0, 1, 1,
1, 0]` of the sector `6`. -/
theorem slopeHolds_87 (hL : LevHolds) : SlopeHolds 87 :=
  slopeHolds_of (a := 87) (c := 2) (e := 2) rfl (by decide +kernel) (by norm_num)
    (by decide +kernel)
    (bigO_label (w := 2) certSlope87 RowsC0.G5.L311101110.row
      (by simp [badSet, Finset.insert_subset_iff]) (by norm_num) hL
      RowsC0.G5.L311101110.q_low RowsC0.G5.L311101110.q_ne)

end QED.FourLoop.SetThree.Num.FinStep

end
