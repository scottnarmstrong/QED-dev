/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.FinStep.CertDen

/-!
# Reductions of masters from the certificates of the sector `7`, group 3

Generated file. For a master, or the derivative of a master, that is a multiple of a label with a
certificate, the kernel checks that the certificate and the reductions `lev` of its masters give the
combination `red` or `slope` of the integrals `cols`.
-/

@[expose] public section

open QED.Algebra.CompactCert (Poly3)

namespace QED.FourLoop.SetThree.Num.FinStep

theorem certRed78 : certOk lev 124 33 10 384 [3, 1, 0, 0, 1, 0, 0, 6] RowsC1.G3.L111012100.box
    RowsC1.G3.L111012100.q 1 (-1 * powSign [1, 1, 1, 0, 1, 2, 1, 0, 0]) 7
    RowsC1.G3.L111012100.masters 3 red78 = true := by
  decide +kernel

/-- The reduction of the master 78, `-1` times the label `[1, 1, 1, 0, 1, 2, 1, 0, 0]` of the
sector `7`. -/
theorem redHolds_78 (hL : LevHolds) : RedHolds 78 :=
  redHolds_of (b := 78) (c := -1) rfl (by norm_num) (by decide +kernel)
    (bigO_label (w := 3) certRed78 RowsC1.G3.L111012100.row
      (by simp [badSet, Finset.insert_subset_iff]) (by norm_num) hL
      RowsC1.G3.L111012100.q_low RowsC1.G3.L111012100.q_ne)

/-- Terms of higher order in `d - 4` of the denominator for the master 82. -/
def denRed82 : Poly3 := [(2, 7, 0, -459276288), (2, 8, 0, -335020032), (3, 7, 0, 611057664), (3,
  8, 0, 434110464), (4, 7, 0, -135168000), (4, 8, 0, -80314368), (5, 7, 0, -51658752), (5, 8, 0,
  -44187648), (6, 7, 0, 52819968), (6, 8, 0, 36765696), (7, 7, 0, -21402624), (7, 8, 0,
  -13412352), (8, 7, 0, 3870720), (8, 8, 0, 2171904), (9, 7, 0, -242688), (9, 8, 0, -113664)]

theorem certRed82 : certOk lev 127 37 11 384 [4, 1, 0, 0, 2, 0, 0, 6] RowsC1.G3.L111012200.box
    (RowsC1.G3.L111012200.q ++ denRed82) 2 (1 * powSign [1, 1, 1, 0, 1, 2, 2, 0, 0]) 7
    RowsC1.G3.L111012200.masters 2 red82 = true := by
  decide +kernel

/-- The reduction of the master 82, `1` times the label `[1, 1, 1, 0, 1, 2, 2, 0, 0]` of the
sector `7`. -/
theorem redHolds_82 (hL : LevHolds) : RedHolds 82 :=
  redHolds_of (b := 82) (c := 1) rfl (by norm_num) (by decide +kernel)
    (bigO_label_den (p := 3) (w := 2) certRed82 RowsC1.G3.L111012200.row
      (by simp [badSet, Finset.insert_subset_iff]) (by norm_num) hL
      RowsC1.G3.L111012200.q_low RowsC1.G3.L111012200.q_ne
      (by decide +kernel) (PoleAll.poles_of_bound (by decide +kernel)) (by norm_num))

/-- Terms of higher order in `d - 4` of the denominator for the derivative of the master 77. -/
def denSlope77 : Poly3 := [(3, 7, 0, 83755008), (4, 7, 0, -108527616), (5, 7, 0, 20078592), (6, 7,
  0, 11046912), (7, 7, 0, -9191424), (8, 7, 0, 3353088), (9, 7, 0, -542976), (10, 7, 0, 28416)]

theorem certSlope77 : certOk lev 124 35 10 384 [3, 2, 0, 0, 2, 0, 0, 5] RowsC1.G3.L121011200.box
    (RowsC1.G3.L121011200.q ++ denSlope77) 1 (1 * powSign [1, 2, 1, 0, 1, 1, 2, 0, 0]) 7
    RowsC1.G3.L121011200.masters 3 slope77 = true := by
  decide +kernel

/-- The reduction of the derivative of the master 77, `1` times the label `[1, 2, 1, 0, 1, 1, 2,
0, 0]` of the sector `7`. -/
theorem slopeHolds_77 (hL : LevHolds) : SlopeHolds 77 :=
  slopeHolds_of (a := 77) (c := 1) (e := 1) rfl (by decide +kernel) (by norm_num)
    (by decide +kernel)
    (bigO_label_den (p := 3) (w := 3) certSlope77 RowsC1.G3.L121011200.row
      (by simp [badSet, Finset.insert_subset_iff]) (by norm_num) hL
      RowsC1.G3.L121011200.q_low RowsC1.G3.L121011200.q_ne
      (by decide +kernel) (PoleAll.poles_of_bound (by decide +kernel)) (by norm_num))

/-- Terms of higher order in `d - 4` of the denominator for the derivative of the master 78. -/
def denSlope78 : Poly3 := [(3, 7, 0, -83755008), (4, 7, 0, 108527616), (5, 7, 0, -20078592), (6,
  7, 0, -11046912), (7, 7, 0, 9191424), (8, 7, 0, -3353088), (9, 7, 0, 542976), (10, 7, 0,
  -28416)]

theorem certSlope78 : certOk lev 128 38 10 384 [3, 2, 0, 0, 2, 0, 0, 6] RowsC1.G3.L121012100.box
    (RowsC1.G3.L121012100.q ++ denSlope78) 1 (1 * powSign [1, 2, 1, 0, 1, 2, 1, 0, 0]) 7
    RowsC1.G3.L121012100.masters 3 slope78 = true := by
  decide +kernel

/-- The reduction of the derivative of the master 78, `1` times the label `[1, 2, 1, 0, 1, 2, 1,
0, 0]` of the sector `7`. -/
theorem slopeHolds_78 (hL : LevHolds) : SlopeHolds 78 :=
  slopeHolds_of (a := 78) (c := 1) (e := 1) rfl (by decide +kernel) (by norm_num)
    (by decide +kernel)
    (bigO_label_den (p := 3) (w := 3) certSlope78 RowsC1.G3.L121012100.row
      (by simp [badSet, Finset.insert_subset_iff]) (by norm_num) hL
      RowsC1.G3.L121012100.q_low RowsC1.G3.L121012100.q_ne
      (by decide +kernel) (PoleAll.poles_of_bound (by decide +kernel)) (by norm_num))

/-- Terms of higher order in `d - 4` of the denominator for the derivative of the master 80. -/
def denSlope80 : Poly3 := [(3, 6, 0, -71565312), (4, 6, 0, 93192192), (5, 6, 0, -17793024), (6, 6,
  0, -9289728), (7, 6, 0, 7928832), (8, 6, 0, -2929152), (9, 6, 0, 482304), (10, 6, 0, -26112)]

theorem certSlope80 : certOk lev 125 35 9 384 [3, 2, 0, 0, 2, 0, 0, 5] RowsC1.G3.L131011100.box
    (RowsC1.G3.L131011100.q ++ denSlope80) 1 (2 * powSign [1, 3, 1, 0, 1, 1, 1, 0, 0]) 7
    RowsC1.G3.L131011100.masters 2 slope80 = true := by
  decide +kernel

/-- The reduction of the derivative of the master 80, `2` times the label `[1, 3, 1, 0, 1, 1, 1,
0, 0]` of the sector `7`. -/
theorem slopeHolds_80 (hL : LevHolds) : SlopeHolds 80 :=
  slopeHolds_of (a := 80) (c := 2) (e := 2) rfl (by decide +kernel) (by norm_num)
    (by decide +kernel)
    (bigO_label_den (p := 3) (w := 2) certSlope80 RowsC1.G3.L131011100.row
      (by simp [badSet, Finset.insert_subset_iff]) (by norm_num) hL
      RowsC1.G3.L131011100.q_low RowsC1.G3.L131011100.q_ne
      (by decide +kernel) (PoleAll.poles_of_bound (by decide +kernel)) (by norm_num))

/-- Terms of higher order in `d - 4` of the denominator for the derivative of the master 82. -/
def denSlope82 : Poly3 := [(3, 6, 0, -7348420608), (3, 7, 0, -29393682432), (4, 6, 0,
  12866027520), (4, 7, 0, 48293216256), (5, 6, 0, -7110918144), (5, 7, 0, -21331181568), (6, 6, 0,
  1290928128), (6, 7, 0, 8257536), (7, 6, 0, 898793472), (7, 7, 0, 4278484992), (8, 6, 0,
  -864387072), (8, 7, 0, -2477826048), (9, 6, 0, 322990080), (9, 7, 0, 728598528), (10, 6, 0,
  -60149760), (10, 7, 0, -114349056), (11, 6, 0, 5299200), (11, 7, 0, 8724480), (12, 6, 0,
  -162816), (12, 7, 0, -242688)]

theorem certSlope82 : certOk lev 134 43 10 384 [4, 2, 0, 0, 3, 1, 0, 5] RowsC1.G3.L121012200.box
    (RowsC1.G3.L121012200.q ++ denSlope82) 2 (-1 * powSign [1, 2, 1, 0, 1, 2, 2, 0, 0]) 7
    RowsC1.G3.L121012200.masters 1 slope82 = true := by
  decide +kernel

/-- The reduction of the derivative of the master 82, `-1` times the label `[1, 2, 1, 0, 1, 2, 2,
0, 0]` of the sector `7`. -/
theorem slopeHolds_82 (hL : LevHolds) : SlopeHolds 82 :=
  slopeHolds_of (a := 82) (c := -1) (e := 1) rfl (by decide +kernel) (by norm_num)
    (by decide +kernel)
    (bigO_label_den (p := 3) (w := 1) certSlope82 RowsC1.G3.L121012200.row
      (by simp [badSet, Finset.insert_subset_iff]) (by norm_num) hL
      RowsC1.G3.L121012200.q_low RowsC1.G3.L121012200.q_ne
      (by decide +kernel) (PoleAll.poles_of_bound (by decide +kernel)) (by norm_num))

end QED.FourLoop.SetThree.Num.FinStep

end
