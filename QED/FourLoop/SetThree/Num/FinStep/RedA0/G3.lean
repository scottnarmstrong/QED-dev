/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.FinStep.CertDen

/-!
# Reductions of masters from the certificates of the sector `0`, group 3

Generated file. For a master, or the derivative of a master, that is a multiple of a label with a
certificate, the kernel checks that the certificate and the reductions `lev` of its masters give the
combination `red` or `slope` of the integrals `cols`.
-/

@[expose] public section

open QED.Algebra.CompactCert (Poly3)

namespace QED.FourLoop.SetThree.Num.FinStep

theorem certRed21 : certOk lev 105 22 9 128 [3, 1, 0, 0, 2] RowsA0.G3.L101120200.box
    RowsA0.G3.L101120200.q 0 (-1 * powSign [1, 0, 1, 1, 2, 0, 2, 0, 0]) 0
    RowsA0.G3.L101120200.masters 3 red21 = true := by
  decide +kernel

/-- The reduction of the master 21, `-1` times the label `[1, 0, 1, 1, 2, 0, 2, 0, 0]` of the
sector `0`. -/
theorem redHolds_21 (hL : LevHolds) : RedHolds 21 :=
  redHolds_of (b := 21) (c := -1) rfl (by norm_num) (by decide +kernel)
    (bigO_label (w := 3) certRed21 RowsA0.G3.L101120200.row
      (by simp [badSet]) (by norm_num) hL
      RowsA0.G3.L101120200.q_low RowsA0.G3.L101120200.q_ne)

theorem certRed36 : certOk lev 124 35 9 128 [3, 0, 0, 0, 2, 0, 0, 5] RowsA0.G3.L111110200.box
    RowsA0.G3.L111110200.q 1 (-1 * powSign [1, 1, 1, 1, 1, 0, 2, 0, 0]) 0
    RowsA0.G3.L111110200.masters 2 red36 = true := by
  decide +kernel

/-- The reduction of the master 36, `-1` times the label `[1, 1, 1, 1, 1, 0, 2, 0, 0]` of the
sector `0`. -/
theorem redHolds_36 (hL : LevHolds) : RedHolds 36 :=
  redHolds_of (b := 36) (c := -1) rfl (by norm_num) (by decide +kernel)
    (bigO_label (w := 2) certRed36 RowsA0.G3.L111110200.row
      (by simp [badSet, Finset.insert_subset_iff]) (by norm_num) hL
      RowsA0.G3.L111110200.q_low RowsA0.G3.L111110200.q_ne)

/-- Terms of higher order in `d - 4` of the denominator for the master 45. -/
def denRed45 : Poly3 := [(4, 7, 0, 5737807872), (5, 7, 0, -13790871552), (6, 7, 0, 13551796224),
  (7, 7, 0, -7008681984), (8, 7, 0, 2040397824), (9, 7, 0, -329121792), (10, 7, 0, 26345472), (11,
  7, 0, -737280)]

theorem certRed45 : certOk lev 133 43 11 256 [4, 1, 0, 0, 3, 0, 0, 6] RowsA0.G3.L111110300.box
    (RowsA0.G3.L111110300.q ++ denRed45) 1 (1 * powSign [1, 1, 1, 1, 1, 0, 3, 0, 0]) 0
    RowsA0.G3.L111110300.masters 3 red45 = true := by
  decide +kernel

/-- The reduction of the master 45, `1` times the label `[1, 1, 1, 1, 1, 0, 3, 0, 0]` of the
sector `0`. -/
theorem redHolds_45 (hL : LevHolds) : RedHolds 45 :=
  redHolds_of (b := 45) (c := 1) rfl (by norm_num) (by decide +kernel)
    (bigO_label_den (p := 3) (w := 3) certRed45 RowsA0.G3.L111110300.row
      (by simp [badSet, Finset.insert_subset_iff]) (by norm_num) hL
      RowsA0.G3.L111110300.q_low RowsA0.G3.L111110300.q_ne
      (by decide +kernel) (PoleAll.poles_of_bound (by decide +kernel)) (by norm_num))

/-- Terms of higher order in `d - 4` of the denominator for the master 46. -/
def denRed46 : Poly3 := [(4, 7, 0, -5247074304), (5, 7, 0, 10030153728), (6, 7, 0, -7554859008),
  (7, 7, 0, 2867822592), (8, 7, 0, -577560576), (9, 7, 0, 58085376), (10, 7, 0, -2236416)]

theorem certRed46 : certOk lev 132 43 11 128 [4, 1, 0, 0, 3, 0, 0, 6] RowsA0.G3.L111120200.box
    (RowsA0.G3.L111120200.q ++ denRed46) 2 (1 * powSign [1, 1, 1, 1, 2, 0, 2, 0, 0]) 0
    RowsA0.G3.L111120200.masters 2 red46 = true := by
  decide +kernel

/-- The reduction of the master 46, `1` times the label `[1, 1, 1, 1, 2, 0, 2, 0, 0]` of the
sector `0`. -/
theorem redHolds_46 (hL : LevHolds) : RedHolds 46 :=
  redHolds_of (b := 46) (c := 1) rfl (by norm_num) (by decide +kernel)
    (bigO_label_den (p := 3) (w := 2) certRed46 RowsA0.G3.L111120200.row
      (by simp [badSet, Finset.insert_subset_iff]) (by norm_num) hL
      RowsA0.G3.L111120200.q_low RowsA0.G3.L111120200.q_ne
      (by decide +kernel) (PoleAll.poles_of_bound (by decide +kernel)) (by norm_num))

/-- Terms of higher order in `d - 4` of the denominator for the master 47. -/
def denRed47 : Poly3 := [(4, 7, 0, 10494148608), (5, 7, 0, -25307381760), (6, 7, 0, 25139871744),
  (7, 7, 0, -13290504192), (8, 7, 0, 4022943744), (9, 7, 0, -693731328), (10, 7, 0, 62558208),
  (11, 7, 0, -2236416)]

theorem certRed47 : certOk lev 133 44 11 128 [4, 1, 0, 0, 3, 0, 0, 6] RowsA0.G3.L111210200.box
    (RowsA0.G3.L111210200.q ++ denRed47) 2 (1 * powSign [1, 1, 1, 2, 1, 0, 2, 0, 0]) 0
    RowsA0.G3.L111210200.masters 2 red47 = true := by
  decide +kernel

/-- The reduction of the master 47, `1` times the label `[1, 1, 1, 2, 1, 0, 2, 0, 0]` of the
sector `0`. -/
theorem redHolds_47 (hL : LevHolds) : RedHolds 47 :=
  redHolds_of (b := 47) (c := 1) rfl (by norm_num) (by decide +kernel)
    (bigO_label_den (p := 3) (w := 2) certRed47 RowsA0.G3.L111210200.row
      (by simp [badSet, Finset.insert_subset_iff]) (by norm_num) hL
      RowsA0.G3.L111210200.q_low RowsA0.G3.L111210200.q_ne
      (by decide +kernel) (PoleAll.poles_of_bound (by decide +kernel)) (by norm_num))

theorem certSlope21 : certOk lev 111 28 9 128 [3, 2, 0, 0, 3] RowsA0.G3.L201120200.box
    RowsA0.G3.L201120200.q 0 (1 * powSign [2, 0, 1, 1, 2, 0, 2, 0, 0]) 0
    RowsA0.G3.L201120200.masters 3 slope21 = true := by
  decide +kernel

/-- The reduction of the derivative of the master 21, `1` times the label `[2, 0, 1, 1, 2, 0, 2,
0, 0]` of the sector `0`. -/
theorem slopeHolds_21 (hL : LevHolds) : SlopeHolds 21 :=
  slopeHolds_of (a := 21) (c := 1) (e := 1) rfl (by decide +kernel) (by norm_num)
    (by decide +kernel)
    (bigO_label (w := 3) certSlope21 RowsA0.G3.L201120200.row
      (by simp [badSet, Finset.insert_subset_iff]) (by norm_num) hL
      RowsA0.G3.L201120200.q_low RowsA0.G3.L201120200.q_ne)

theorem certSlope36 : certOk lev 127 38 9 128 [3, 1, 0, 0, 3, 0, 0, 5] RowsA0.G3.L211110200.box
    RowsA0.G3.L211110200.q 1 (1 * powSign [2, 1, 1, 1, 1, 0, 2, 0, 0]) 0
    RowsA0.G3.L211110200.masters 2 slope36 = true := by
  decide +kernel

/-- The reduction of the derivative of the master 36, `1` times the label `[2, 1, 1, 1, 1, 0, 2,
0, 0]` of the sector `0`. -/
theorem slopeHolds_36 (hL : LevHolds) : SlopeHolds 36 :=
  slopeHolds_of (a := 36) (c := 1) (e := 1) rfl (by decide +kernel) (by norm_num)
    (by decide +kernel)
    (bigO_label (w := 2) certSlope36 RowsA0.G3.L211110200.row
      (by simp [badSet, Finset.insert_subset_iff]) (by norm_num) hL
      RowsA0.G3.L211110200.q_low RowsA0.G3.L211110200.q_ne)

/-- Terms of higher order in `d - 4` of the denominator for the derivative of the master 45. -/
def denSlope45 : Poly3 := [(5, 7, 0, -603979776), (6, 7, 0, 1283457024), (7, 7, 0, -1094713344),
  (8, 7, 0, 481296384), (9, 7, 0, -115605504), (10, 7, 0, 14450688), (11, 7, 0, -737280)]

theorem certSlope45 : certOk lev 137 47 11 256 [4, 2, 0, 0, 4, 0, 0, 6] RowsA0.G3.L211110300.box
    (RowsA0.G3.L211110300.q ++ denSlope45) 1 (-1 * powSign [2, 1, 1, 1, 1, 0, 3, 0, 0]) 0
    RowsA0.G3.L211110300.masters 3 slope45 = true := by
  decide +kernel

/-- The reduction of the derivative of the master 45, `-1` times the label `[2, 1, 1, 1, 1, 0, 3,
0, 0]` of the sector `0`. -/
theorem slopeHolds_45 (hL : LevHolds) : SlopeHolds 45 :=
  slopeHolds_of (a := 45) (c := -1) (e := 1) rfl (by decide +kernel) (by norm_num)
    (by decide +kernel)
    (bigO_label_den (p := 3) (w := 3) certSlope45 RowsA0.G3.L211110300.row
      (by simp [badSet, Finset.insert_subset_iff]) (by norm_num) hL
      RowsA0.G3.L211110300.q_low RowsA0.G3.L211110300.q_ne
      (by decide +kernel) (PoleAll.poles_of_bound (by decide +kernel)) (by norm_num))

/-- Terms of higher order in `d - 4` of the denominator for the derivative of the master 46. -/
def denSlope46 : Poly3 := [(5, 7, 0, -34275852288), (6, 7, 0, 90081067008), (7, 7, 0,
  -101059657728), (8, 7, 0, 63284183040), (9, 7, 0, -24226234368), (10, 7, 0, 5813452800), (11, 7,
  0, -854999040), (12, 7, 0, 70533120), (13, 7, 0, -2500608)]

theorem certSlope46 : certOk lev 138 49 11 128 [4, 2, 0, 0, 4, 0, 0, 6] RowsA0.G3.L211120200.box
    (RowsA0.G3.L211120200.q ++ denSlope46) 2 (-1 * powSign [2, 1, 1, 1, 2, 0, 2, 0, 0]) 0
    RowsA0.G3.L211120200.masters 2 slope46 = true := by
  decide +kernel

/-- The reduction of the derivative of the master 46, `-1` times the label `[2, 1, 1, 1, 2, 0, 2,
0, 0]` of the sector `0`. -/
theorem slopeHolds_46 (hL : LevHolds) : SlopeHolds 46 :=
  slopeHolds_of (a := 46) (c := -1) (e := 1) rfl (by decide +kernel) (by norm_num)
    (by decide +kernel)
    (bigO_label_den (p := 3) (w := 2) certSlope46 RowsA0.G3.L211120200.row
      (by simp [badSet, Finset.insert_subset_iff]) (by norm_num) hL
      RowsA0.G3.L211120200.q_low RowsA0.G3.L211120200.q_ne
      (by decide +kernel) (PoleAll.poles_of_bound (by decide +kernel)) (by norm_num))

/-- Terms of higher order in `d - 4` of the denominator for the derivative of the master 47. -/
def denSlope47 : Poly3 := [(5, 7, 0, 34275852288), (6, 7, 0, -90081067008), (7, 7, 0,
  101059657728), (8, 7, 0, -63284183040), (9, 7, 0, 24226234368), (10, 7, 0, -5813452800), (11, 7,
  0, 854999040), (12, 7, 0, -70533120), (13, 7, 0, 2500608)]

theorem certSlope47 : certOk lev 138 49 11 128 [4, 2, 0, 0, 4, 0, 0, 6] RowsA0.G3.L211210200.box
    (RowsA0.G3.L211210200.q ++ denSlope47) 2 (-1 * powSign [2, 1, 1, 2, 1, 0, 2, 0, 0]) 0
    RowsA0.G3.L211210200.masters 2 slope47 = true := by
  decide +kernel

/-- The reduction of the derivative of the master 47, `-1` times the label `[2, 1, 1, 2, 1, 0, 2,
0, 0]` of the sector `0`. -/
theorem slopeHolds_47 (hL : LevHolds) : SlopeHolds 47 :=
  slopeHolds_of (a := 47) (c := -1) (e := 1) rfl (by decide +kernel) (by norm_num)
    (by decide +kernel)
    (bigO_label_den (p := 3) (w := 2) certSlope47 RowsA0.G3.L211210200.row
      (by simp [badSet, Finset.insert_subset_iff]) (by norm_num) hL
      RowsA0.G3.L211210200.q_low RowsA0.G3.L211210200.q_ne
      (by decide +kernel) (PoleAll.poles_of_bound (by decide +kernel)) (by norm_num))

end QED.FourLoop.SetThree.Num.FinStep

end
