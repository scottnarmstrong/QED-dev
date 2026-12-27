/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.FinStep.CertDen

/-!
# Reductions of masters from the certificates of the sector `0`, group 6

Generated file. For a master, or the derivative of a master, that is a multiple of a label with a
certificate, the kernel checks that the certificate and the reductions `lev` of its masters give the
combination `red` or `slope` of the integrals `cols`.
-/

@[expose] public section

open QED.Algebra.CompactCert (Poly3)

namespace QED.FourLoop.SetThree.Num.FinStep

/-- Terms of higher order in `d - 4` of the denominator for the master 17. -/
def denRed17 : Poly3 := [(3, 7, 0, -47775744), (4, 7, 0, 11943936), (5, 7, 0, 250822656), (6, 7,
  0, 56733696), (7, 7, 0, -29859840)]

theorem certRed17 : certOk lev 104 23 11 768 [4] RowsA0.G6.L000121120.box (RowsA0.G6.L000121120.q
    ++ denRed17) 1 (-1 * powSign [0, 0, 0, 1, 2, 1, 1, 2, 0]) 0 RowsA0.G6.L000121120.masters 3
    red17 = true := by
  decide +kernel

/-- The reduction of the master 17, `-1` times the label `[0, 0, 0, 1, 2, 1, 1, 2, 0]` of the
sector `0`. -/
theorem redHolds_17 (hL : LevHolds) : RedHolds 17 :=
  redHolds_of (b := 17) (c := -1) rfl (by norm_num) (by decide +kernel)
    (bigO_label_den (p := 3) (w := 3) certRed17 RowsA0.G6.L000121120.row
      (by simp [badSet, Finset.insert_subset_iff]) (by norm_num) hL
      RowsA0.G6.L000121120.q_low RowsA0.G6.L000121120.q_ne
      (by decide +kernel) (PoleAll.poles_of_bound (by decide +kernel)) (by norm_num))

theorem certRed32 : certOk lev 110 30 9 384 [3, 1] RowsA0.G6.L100111120.box RowsA0.G6.L100111120.q
    1 (-1 * powSign [1, 0, 0, 1, 1, 1, 1, 2, 0]) 0 RowsA0.G6.L100111120.masters 2 red32 = true :=
    by
  decide +kernel

/-- The reduction of the master 32, `-1` times the label `[1, 0, 0, 1, 1, 1, 1, 2, 0]` of the
sector `0`. -/
theorem redHolds_32 (hL : LevHolds) : RedHolds 32 :=
  redHolds_of (b := 32) (c := -1) rfl (by norm_num) (by decide +kernel)
    (bigO_label (w := 2) certRed32 RowsA0.G6.L100111120.row
      (by simp [badSet, Finset.insert_subset_iff]) (by norm_num) hL
      RowsA0.G6.L100111120.q_low RowsA0.G6.L100111120.q_ne)

/-- Terms of higher order in `d - 4` of the denominator for the master 40. -/
def denRed40 : Poly3 := [(5, 7, 0, -25744637952), (6, 7, 0, 51489275904), (7, 7, 0, 114241830912),
  (8, 7, 0, -216415862784), (9, 7, 0, -12470059008), (10, 7, 0, 106397761536), (11, 7, 0,
  -7642939392), (12, 7, 0, -11866669056), (13, 7, 0, 2011299840)]

theorem certRed40 : certOk lev 121 38 11 3072 [4, 2, 0, 0, 2] RowsA0.G6.L100111130.box
    (RowsA0.G6.L100111130.q ++ denRed40) 1 (1 * powSign [1, 0, 0, 1, 1, 1, 1, 3, 0]) 0
    RowsA0.G6.L100111130.masters 3 red40 = true := by
  decide +kernel

/-- The reduction of the master 40, `1` times the label `[1, 0, 0, 1, 1, 1, 1, 3, 0]` of the
sector `0`. -/
theorem redHolds_40 (hL : LevHolds) : RedHolds 40 :=
  redHolds_of (b := 40) (c := 1) rfl (by norm_num) (by decide +kernel)
    (bigO_label_den (p := 3) (w := 3) certRed40 RowsA0.G6.L100111130.row
      (by simp [badSet, Finset.insert_subset_iff]) (by norm_num) hL
      RowsA0.G6.L100111130.q_low RowsA0.G6.L100111130.q_ne
      (by decide +kernel) (PoleAll.poles_of_bound (by decide +kernel)) (by norm_num))

/-- Terms of higher order in `d - 4` of the denominator for the master 41. -/
def denRed41 : Poly3 := [(5, 7, 0, 12872318976), (6, 7, 0, -25744637952), (7, 7, 0, -57120915456),
  (8, 7, 0, 108207931392), (9, 7, 0, 6235029504), (10, 7, 0, -53198880768), (11, 7, 0,
  3821469696), (12, 7, 0, 5933334528), (13, 7, 0, -1005649920)]

theorem certRed41 : certOk lev 120 38 11 1536 [4, 2, 0, 0, 2] RowsA0.G6.L100111220.box
    (RowsA0.G6.L100111220.q ++ denRed41) 1 (1 * powSign [1, 0, 0, 1, 1, 1, 2, 2, 0]) 0
    RowsA0.G6.L100111220.masters 3 red41 = true := by
  decide +kernel

/-- The reduction of the master 41, `1` times the label `[1, 0, 0, 1, 1, 1, 2, 2, 0]` of the
sector `0`. -/
theorem redHolds_41 (hL : LevHolds) : RedHolds 41 :=
  redHolds_of (b := 41) (c := 1) rfl (by norm_num) (by decide +kernel)
    (bigO_label_den (p := 3) (w := 3) certRed41 RowsA0.G6.L100111220.row
      (by simp [badSet, Finset.insert_subset_iff]) (by norm_num) hL
      RowsA0.G6.L100111220.q_low RowsA0.G6.L100111220.q_ne
      (by decide +kernel) (PoleAll.poles_of_bound (by decide +kernel)) (by norm_num))

/-- Terms of higher order in `d - 4` of the denominator for the master 42. -/
def denRed42 : Poly3 := [(5, 7, 0, 102978551808), (6, 7, 0, -231701741568), (7, 7, 0,
  -405478047744), (8, 7, 0, 979905282048), (9, 7, 0, -166535626752), (10, 7, 0, -438061105152),
  (11, 7, 0, 136969519104), (12, 7, 0, 39823736832), (13, 7, 0, -19911868416), (14, 7, 0,
  2011299840)]

theorem certRed42 : certOk lev 123 37 11 3072 [4, 2, 0, 0, 1] RowsA0.G6.L100112120.box
    (RowsA0.G6.L100112120.q ++ denRed42) 1 (1 * powSign [1, 0, 0, 1, 1, 2, 1, 2, 0]) 0
    RowsA0.G6.L100112120.masters 3 red42 = true := by
  decide +kernel

/-- The reduction of the master 42, `1` times the label `[1, 0, 0, 1, 1, 2, 1, 2, 0]` of the
sector `0`. -/
theorem redHolds_42 (hL : LevHolds) : RedHolds 42 :=
  redHolds_of (b := 42) (c := 1) rfl (by norm_num) (by decide +kernel)
    (bigO_label_den (p := 3) (w := 3) certRed42 RowsA0.G6.L100112120.row
      (by simp [badSet, Finset.insert_subset_iff]) (by norm_num) hL
      RowsA0.G6.L100112120.q_low RowsA0.G6.L100112120.q_ne
      (by decide +kernel) (PoleAll.poles_of_bound (by decide +kernel)) (by norm_num))

theorem certSlope32 : certOk lev 115 35 9 384 [3, 2, 0, 0, 1] RowsA0.G6.L200111120.box
    RowsA0.G6.L200111120.q 1 (1 * powSign [2, 0, 0, 1, 1, 1, 1, 2, 0]) 0
    RowsA0.G6.L200111120.masters 2 slope32 = true := by
  decide +kernel

/-- The reduction of the derivative of the master 32, `1` times the label `[2, 0, 0, 1, 1, 1, 1,
2, 0]` of the sector `0`. -/
theorem slopeHolds_32 (hL : LevHolds) : SlopeHolds 32 :=
  slopeHolds_of (a := 32) (c := 1) (e := 1) rfl (by decide +kernel) (by norm_num)
    (by decide +kernel)
    (bigO_label (w := 2) certSlope32 RowsA0.G6.L200111120.row
      (by simp [badSet, Finset.insert_subset_iff]) (by norm_num) hL
      RowsA0.G6.L200111120.q_low RowsA0.G6.L200111120.q_ne)

/-- Terms of higher order in `d - 4` of the denominator for the derivative of the master 40. -/
def denSlope40 : Poly3 := [(6, 7, 0, 1647656828928), (7, 7, 0, -3810206416896), (8, 7, 0,
  -6255947022336), (9, 7, 0, 16083962560512), (10, 7, 0, -3644475310080), (11, 7, 0,
  -6842442055680), (12, 7, 0, 2629573410816), (13, 7, 0, 500210270208), (14, 7, 0, -358413631488),
  (15, 7, 0, 52092665856), (16, 7, 0, -2011299840)]

theorem certSlope40 : certOk lev 138 47 11 3072 [4, 3, 0, 0, 3, 1] RowsA0.G6.L200111130.box
    (RowsA0.G6.L200111130.q ++ denSlope40) 1 (-1 * powSign [2, 0, 0, 1, 1, 1, 1, 3, 0]) 0
    RowsA0.G6.L200111130.masters 3 slope40 = true := by
  decide +kernel

/-- The reduction of the derivative of the master 40, `-1` times the label `[2, 0, 0, 1, 1, 1, 1,
3, 0]` of the sector `0`. -/
theorem slopeHolds_40 (hL : LevHolds) : SlopeHolds 40 :=
  slopeHolds_of (a := 40) (c := -1) (e := 1) rfl (by decide +kernel) (by norm_num)
    (by decide +kernel)
    (bigO_label_den (p := 3) (w := 3) certSlope40 RowsA0.G6.L200111130.row
      (by simp [badSet, Finset.insert_subset_iff]) (by norm_num) hL
      RowsA0.G6.L200111130.q_low RowsA0.G6.L200111130.q_ne
      (by decide +kernel) (PoleAll.poles_of_bound (by decide +kernel)) (by norm_num))

/-- Terms of higher order in `d - 4` of the denominator for the derivative of the master 41. -/
def denSlope41 : Poly3 := [(6, 7, 0, 823828414464), (7, 7, 0, -1905103208448), (8, 7, 0,
  -3127973511168), (9, 7, 0, 8041981280256), (10, 7, 0, -1822237655040), (11, 7, 0,
  -3421221027840), (12, 7, 0, 1314786705408), (13, 7, 0, 250105135104), (14, 7, 0, -179206815744),
  (15, 7, 0, 26046332928), (16, 7, 0, -1005649920)]

theorem certSlope41 : certOk lev 136 47 11 1536 [4, 3, 0, 0, 3, 1] RowsA0.G6.L200111220.box
    (RowsA0.G6.L200111220.q ++ denSlope41) 1 (-1 * powSign [2, 0, 0, 1, 1, 1, 2, 2, 0]) 0
    RowsA0.G6.L200111220.masters 3 slope41 = true := by
  decide +kernel

/-- The reduction of the derivative of the master 41, `-1` times the label `[2, 0, 0, 1, 1, 1, 2,
2, 0]` of the sector `0`. -/
theorem slopeHolds_41 (hL : LevHolds) : SlopeHolds 41 :=
  slopeHolds_of (a := 41) (c := -1) (e := 1) rfl (by decide +kernel) (by norm_num)
    (by decide +kernel)
    (bigO_label_den (p := 3) (w := 3) certSlope41 RowsA0.G6.L200111220.row
      (by simp [badSet, Finset.insert_subset_iff]) (by norm_num) hL
      RowsA0.G6.L200111220.q_low RowsA0.G6.L200111220.q_ne
      (by decide +kernel) (PoleAll.poles_of_bound (by decide +kernel)) (by norm_num))

/-- Terms of higher order in `d - 4` of the denominator for the derivative of the master 42. -/
def denSlope42 : Poly3 := [(6, 7, 0, 411914207232), (7, 7, 0, -1029785518080), (8, 7, 0,
  -1390210449408), (9, 7, 0, 4325099175936), (10, 7, 0, -1646047789056), (11, 7, 0,
  -1585708793856), (12, 7, 0, 985939181568), (13, 7, 0, 22325428224), (14, 7, 0, -119471210496),
  (15, 7, 0, 27957067776), (16, 7, 0, -2011299840)]

theorem certSlope42 : certOk lev 129 43 11 3072 [4, 3, 0, 0, 2] RowsA0.G6.L200112120.box
    (RowsA0.G6.L200112120.q ++ denSlope42) 1 (-1 * powSign [2, 0, 0, 1, 1, 2, 1, 2, 0]) 0
    RowsA0.G6.L200112120.masters 3 slope42 = true := by
  decide +kernel

/-- The reduction of the derivative of the master 42, `-1` times the label `[2, 0, 0, 1, 1, 2, 1,
2, 0]` of the sector `0`. -/
theorem slopeHolds_42 (hL : LevHolds) : SlopeHolds 42 :=
  slopeHolds_of (a := 42) (c := -1) (e := 1) rfl (by decide +kernel) (by norm_num)
    (by decide +kernel)
    (bigO_label_den (p := 3) (w := 3) certSlope42 RowsA0.G6.L200112120.row
      (by simp [badSet, Finset.insert_subset_iff]) (by norm_num) hL
      RowsA0.G6.L200112120.q_low RowsA0.G6.L200112120.q_ne
      (by decide +kernel) (PoleAll.poles_of_bound (by decide +kernel)) (by norm_num))

end QED.FourLoop.SetThree.Num.FinStep

end
