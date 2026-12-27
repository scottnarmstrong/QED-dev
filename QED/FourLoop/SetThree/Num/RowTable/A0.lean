/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.RowsA0.G1.L100020110
public import QED.FourLoop.SetThree.Num.RowsA0.G1.L10m1010110
public import QED.FourLoop.SetThree.Num.RowsA0.G2.L102010100
public import QED.FourLoop.SetThree.Num.RowsA0.G2.L111020200
public import QED.FourLoop.SetThree.Num.RowsA0.G2.L111030200
public import QED.FourLoop.SetThree.Num.RowsA0.G2.L112010100
public import QED.FourLoop.SetThree.Num.RowsA0.G2.L120010100
public import QED.FourLoop.SetThree.Num.RowsA0.G2.L210030300
public import QED.FourLoop.SetThree.Num.RowsA0.G2.L211010200
public import QED.FourLoop.SetThree.Num.RowsA0.G2.L211020200
public import QED.FourLoop.SetThree.Num.RowsA0.G2.L211030200
public import QED.FourLoop.SetThree.Num.RowsA0.G2.L310020300
public import QED.FourLoop.SetThree.Num.RowsA0.G2.L311010200
public import QED.FourLoop.SetThree.Num.RowsA0.G3.L101120200
public import QED.FourLoop.SetThree.Num.RowsA0.G3.L111110200
public import QED.FourLoop.SetThree.Num.RowsA0.G3.L111110300
public import QED.FourLoop.SetThree.Num.RowsA0.G3.L111120200
public import QED.FourLoop.SetThree.Num.RowsA0.G3.L111210200
public import QED.FourLoop.SetThree.Num.RowsA0.G3.L201120200
public import QED.FourLoop.SetThree.Num.RowsA0.G3.L211110200
public import QED.FourLoop.SetThree.Num.RowsA0.G3.L211110300
public import QED.FourLoop.SetThree.Num.RowsA0.G3.L211120200
public import QED.FourLoop.SetThree.Num.RowsA0.G3.L211210200
public import QED.FourLoop.SetThree.Num.RowsA0.G4.L100020220
public import QED.FourLoop.SetThree.Num.RowsA0.G4.L100020230
public import QED.FourLoop.SetThree.Num.RowsA0.G4.L111010120
public import QED.FourLoop.SetThree.Num.RowsA0.G4.L111020210
public import QED.FourLoop.SetThree.Num.RowsA0.G4.L200010220
public import QED.FourLoop.SetThree.Num.RowsA0.G4.L200020110
public import QED.FourLoop.SetThree.Num.RowsA0.G4.L200020220
public import QED.FourLoop.SetThree.Num.RowsA0.G4.L200020230
public import QED.FourLoop.SetThree.Num.RowsA0.G4.L211020110
public import QED.FourLoop.SetThree.Num.RowsA0.G4.L211020210
public import QED.FourLoop.SetThree.Num.RowsA0.G4.L300010220
public import QED.FourLoop.SetThree.Num.RowsA0.G4.L311010110
public import QED.FourLoop.SetThree.Num.RowsA0.G5.L000120220
public import QED.FourLoop.SetThree.Num.RowsA0.G5.L100110220
public import QED.FourLoop.SetThree.Num.RowsA0.G5.L100110230
public import QED.FourLoop.SetThree.Num.RowsA0.G5.L101110210
public import QED.FourLoop.SetThree.Num.RowsA0.G5.L101110310
public import QED.FourLoop.SetThree.Num.RowsA0.G5.L200110220
public import QED.FourLoop.SetThree.Num.RowsA0.G5.L200110230
public import QED.FourLoop.SetThree.Num.RowsA0.G5.L201110210
public import QED.FourLoop.SetThree.Num.RowsA0.G5.L201110310
public import QED.FourLoop.SetThree.Num.RowsA0.G6.L000121120
public import QED.FourLoop.SetThree.Num.RowsA0.G6.L100111120
public import QED.FourLoop.SetThree.Num.RowsA0.G6.L100111130
public import QED.FourLoop.SetThree.Num.RowsA0.G6.L100111220
public import QED.FourLoop.SetThree.Num.RowsA0.G6.L100112120
public import QED.FourLoop.SetThree.Num.RowsA0.G6.L200111120
public import QED.FourLoop.SetThree.Num.RowsA0.G6.L200111130
public import QED.FourLoop.SetThree.Num.RowsA0.G6.L200111220
public import QED.FourLoop.SetThree.Num.RowsA0.G6.L200112120
public import QED.FourLoop.SetThree.Num.RowTable.Basic

/-!
# The rows of `f3a` with the massive photon 0

Generated file. Each label with a certificate gives a `Row`: the label minus its combination of
masters has the stated order in `d - 4`, outside the points of `badSet`.
-/

@[expose] public section

namespace QED.FourLoop.SetThree.Num

/-- The row of the label `[0, 0, 0, 1, 2, 0, 2, 2, 0]`. -/
noncomputable def rowOf_a0_000120220 : Row :=
  .ofLabel 28058351206 (rightComb RowsA0.G5.L000120220.box RowsA0.G5.L000120220.q
    (powSign [0, 0, 0, 1, 2, 0, 2, 2, 0]) 0 RowsA0.G5.L000120220.masters) 3

theorem row_a0_000120220 : rowOf_a0_000120220.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet])
    RowsA0.G5.L000120220.row

/-- The row of the label `[0, 0, 0, 1, 2, 1, 1, 2, 0]`. -/
noncomputable def rowOf_a0_000121120 : Row :=
  .ofLabel 28042622566 (rightComb RowsA0.G6.L000121120.box RowsA0.G6.L000121120.q
    (powSign [0, 0, 0, 1, 2, 1, 1, 2, 0]) 0 RowsA0.G6.L000121120.masters) 3

theorem row_a0_000121120 : rowOf_a0_000121120.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet, Finset.insert_subset_iff])
    RowsA0.G6.L000121120.row

/-- The row of the label `[1, 0, -1, 0, 1, 0, 1, 1, 0]`. -/
noncomputable def rowOf_a0_10m1010110 : Row :=
  .ofLabel 27773068647 (rightComb RowsA0.G1.L10m1010110.box RowsA0.G1.L10m1010110.q
    (powSign [1, 0, -1, 0, 1, 0, 1, 1, 0]) 0 RowsA0.G1.L10m1010110.masters) 3

theorem row_a0_10m1010110 : rowOf_a0_10m1010110.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet])
    RowsA0.G1.L10m1010110.row

/-- The row of the label `[1, 0, 0, 0, 2, 0, 1, 1, 0]`. -/
noncomputable def rowOf_a0_100020110 : Row :=
  .ofLabel 27773134439 (rightComb RowsA0.G1.L100020110.box RowsA0.G1.L100020110.q
    (powSign [1, 0, 0, 0, 2, 0, 1, 1, 0]) 0 RowsA0.G1.L100020110.masters) 3

theorem row_a0_100020110 : rowOf_a0_100020110.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet])
    RowsA0.G1.L100020110.row

/-- The row of the label `[1, 0, 0, 0, 2, 0, 2, 2, 0]`. -/
noncomputable def rowOf_a0_100020220 : Row :=
  .ofLabel 28058347111 (rightComb RowsA0.G4.L100020220.box RowsA0.G4.L100020220.q
    (powSign [1, 0, 0, 0, 2, 0, 2, 2, 0]) 0 RowsA0.G4.L100020220.masters) 3

theorem row_a0_100020220 : rowOf_a0_100020220.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet, Finset.insert_subset_iff])
    RowsA0.G4.L100020220.row

/-- The row of the label `[1, 0, 0, 0, 2, 0, 2, 3, 0]`. -/
noncomputable def rowOf_a0_100020230 : Row :=
  .ofLabel 28326782567 (rightComb RowsA0.G4.L100020230.box RowsA0.G4.L100020230.q
    (powSign [1, 0, 0, 0, 2, 0, 2, 3, 0]) 0 RowsA0.G4.L100020230.masters) 3

theorem row_a0_100020230 : rowOf_a0_100020230.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet, Finset.insert_subset_iff])
    RowsA0.G4.L100020230.row

/-- The row of the label `[1, 0, 0, 1, 1, 0, 2, 2, 0]`. -/
noncomputable def rowOf_a0_100110220 : Row :=
  .ofLabel 28058285671 (rightComb RowsA0.G5.L100110220.box RowsA0.G5.L100110220.q
    (powSign [1, 0, 0, 1, 1, 0, 2, 2, 0]) 0 RowsA0.G5.L100110220.masters) 3

theorem row_a0_100110220 : rowOf_a0_100110220.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet, Finset.insert_subset_iff])
    RowsA0.G5.L100110220.row

/-- The row of the label `[1, 0, 0, 1, 1, 0, 2, 3, 0]`. -/
noncomputable def rowOf_a0_100110230 : Row :=
  .ofLabel 28326721127 (rightComb RowsA0.G5.L100110230.box RowsA0.G5.L100110230.q
    (powSign [1, 0, 0, 1, 1, 0, 2, 3, 0]) 0 RowsA0.G5.L100110230.masters) 3

theorem row_a0_100110230 : rowOf_a0_100110230.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet, Finset.insert_subset_iff])
    RowsA0.G5.L100110230.row

/-- The row of the label `[1, 0, 0, 1, 1, 1, 1, 2, 0]`. -/
noncomputable def rowOf_a0_100111120 : Row :=
  .ofLabel 28042557031 (rightComb RowsA0.G6.L100111120.box RowsA0.G6.L100111120.q
    (powSign [1, 0, 0, 1, 1, 1, 1, 2, 0]) 0 RowsA0.G6.L100111120.masters) 2

theorem row_a0_100111120 : rowOf_a0_100111120.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet, Finset.insert_subset_iff])
    RowsA0.G6.L100111120.row

/-- The row of the label `[1, 0, 0, 1, 1, 1, 1, 3, 0]`. -/
noncomputable def rowOf_a0_100111130 : Row :=
  .ofLabel 28310992487 (rightComb RowsA0.G6.L100111130.box RowsA0.G6.L100111130.q
    (powSign [1, 0, 0, 1, 1, 1, 1, 3, 0]) 0 RowsA0.G6.L100111130.masters) 3

theorem row_a0_100111130 : rowOf_a0_100111130.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet, Finset.insert_subset_iff])
    RowsA0.G6.L100111130.row

/-- The row of the label `[1, 0, 0, 1, 1, 1, 2, 2, 0]`. -/
noncomputable def rowOf_a0_100111220 : Row :=
  .ofLabel 28059334247 (rightComb RowsA0.G6.L100111220.box RowsA0.G6.L100111220.q
    (powSign [1, 0, 0, 1, 1, 1, 2, 2, 0]) 0 RowsA0.G6.L100111220.masters) 3

theorem row_a0_100111220 : rowOf_a0_100111220.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet, Finset.insert_subset_iff])
    RowsA0.G6.L100111220.row

/-- The row of the label `[1, 0, 0, 1, 1, 2, 1, 2, 0]`. -/
noncomputable def rowOf_a0_100112120 : Row :=
  .ofLabel 28043605607 (rightComb RowsA0.G6.L100112120.box RowsA0.G6.L100112120.q
    (powSign [1, 0, 0, 1, 1, 2, 1, 2, 0]) 0 RowsA0.G6.L100112120.masters) 3

theorem row_a0_100112120 : rowOf_a0_100112120.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet, Finset.insert_subset_iff])
    RowsA0.G6.L100112120.row

/-- The row of the label `[1, 0, 1, 1, 1, 0, 2, 1, 0]`. -/
noncomputable def rowOf_a0_101110210 : Row :=
  .ofLabel 27789850471 (rightComb RowsA0.G5.L101110210.box RowsA0.G5.L101110210.q
    (powSign [1, 0, 1, 1, 1, 0, 2, 1, 0]) 0 RowsA0.G5.L101110210.masters) 2

theorem row_a0_101110210 : rowOf_a0_101110210.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet, Finset.insert_subset_iff])
    RowsA0.G5.L101110210.row

/-- The row of the label `[1, 0, 1, 1, 1, 0, 3, 1, 0]`. -/
noncomputable def rowOf_a0_101110310 : Row :=
  .ofLabel 27806627687 (rightComb RowsA0.G5.L101110310.box RowsA0.G5.L101110310.q
    (powSign [1, 0, 1, 1, 1, 0, 3, 1, 0]) 0 RowsA0.G5.L101110310.masters) 2

theorem row_a0_101110310 : rowOf_a0_101110310.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet, Finset.insert_subset_iff])
    RowsA0.G5.L101110310.row

/-- The row of the label `[1, 0, 1, 1, 2, 0, 2, 0, 0]`. -/
noncomputable def rowOf_a0_101120200 : Row :=
  .ofLabel 27521480551 (rightComb RowsA0.G3.L101120200.box RowsA0.G3.L101120200.q
    (powSign [1, 0, 1, 1, 2, 0, 2, 0, 0]) 0 RowsA0.G3.L101120200.masters) 3

theorem row_a0_101120200 : rowOf_a0_101120200.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet])
    RowsA0.G3.L101120200.row

/-- The row of the label `[1, 0, 2, 0, 1, 0, 1, 0, 0]`. -/
noncomputable def rowOf_a0_102010100 : Row :=
  .ofLabel 27504633959 (rightComb RowsA0.G2.L102010100.box RowsA0.G2.L102010100.q
    (powSign [1, 0, 2, 0, 1, 0, 1, 0, 0]) 0 RowsA0.G2.L102010100.masters) 2

theorem row_a0_102010100 : rowOf_a0_102010100.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet])
    RowsA0.G2.L102010100.row

/-- The row of the label `[1, 1, 1, 0, 1, 0, 1, 2, 0]`. -/
noncomputable def rowOf_a0_111010120 : Row :=
  .ofLabel 28041504631 (rightComb RowsA0.G4.L111010120.box RowsA0.G4.L111010120.q
    (powSign [1, 1, 1, 0, 1, 0, 1, 2, 0]) 0 RowsA0.G4.L111010120.masters) 2

theorem row_a0_111010120 : rowOf_a0_111010120.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet, Finset.insert_subset_iff])
    RowsA0.G4.L111010120.row

/-- The row of the label `[1, 1, 1, 0, 2, 0, 2, 0, 0]`. -/
noncomputable def rowOf_a0_111020200 : Row :=
  .ofLabel 27521476471 (rightComb RowsA0.G2.L111020200.box RowsA0.G2.L111020200.q
    (powSign [1, 1, 1, 0, 2, 0, 2, 0, 0]) 0 RowsA0.G2.L111020200.masters) 3

theorem row_a0_111020200 : rowOf_a0_111020200.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet, Finset.insert_subset_iff])
    RowsA0.G2.L111020200.row

/-- The row of the label `[1, 1, 1, 0, 2, 0, 2, 1, 0]`. -/
noncomputable def rowOf_a0_111020210 : Row :=
  .ofLabel 27789911927 (rightComb RowsA0.G4.L111020210.box RowsA0.G4.L111020210.q
    (powSign [1, 1, 1, 0, 2, 0, 2, 1, 0]) 0 RowsA0.G4.L111020210.masters) 2

theorem row_a0_111020210 : rowOf_a0_111020210.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet, Finset.insert_subset_iff])
    RowsA0.G4.L111020210.row

/-- The row of the label `[1, 1, 1, 0, 3, 0, 2, 0, 0]`. -/
noncomputable def rowOf_a0_111030200 : Row :=
  .ofLabel 27521542007 (rightComb RowsA0.G2.L111030200.box RowsA0.G2.L111030200.q
    (powSign [1, 1, 1, 0, 3, 0, 2, 0, 0]) 0 RowsA0.G2.L111030200.masters) 3

theorem row_a0_111030200 : rowOf_a0_111030200.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet, Finset.insert_subset_iff])
    RowsA0.G2.L111030200.row

/-- The row of the label `[1, 1, 1, 1, 1, 0, 2, 0, 0]`. -/
noncomputable def rowOf_a0_111110200 : Row :=
  .ofLabel 27521415031 (rightComb RowsA0.G3.L111110200.box RowsA0.G3.L111110200.q
    (powSign [1, 1, 1, 1, 1, 0, 2, 0, 0]) 0 RowsA0.G3.L111110200.masters) 2

theorem row_a0_111110200 : rowOf_a0_111110200.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet, Finset.insert_subset_iff])
    RowsA0.G3.L111110200.row

/-- The row of the label `[1, 1, 1, 1, 1, 0, 3, 0, 0]`. -/
noncomputable def rowOf_a0_111110300 : Row :=
  .ofLabel 27538192247 (rightComb RowsA0.G3.L111110300.box RowsA0.G3.L111110300.q
    (powSign [1, 1, 1, 1, 1, 0, 3, 0, 0]) 0 RowsA0.G3.L111110300.masters) 3

theorem row_a0_111110300 : rowOf_a0_111110300.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet, Finset.insert_subset_iff])
    RowsA0.G3.L111110300.row

/-- The row of the label `[1, 1, 1, 1, 2, 0, 2, 0, 0]`. -/
noncomputable def rowOf_a0_111120200 : Row :=
  .ofLabel 27521480567 (rightComb RowsA0.G3.L111120200.box RowsA0.G3.L111120200.q
    (powSign [1, 1, 1, 1, 2, 0, 2, 0, 0]) 0 RowsA0.G3.L111120200.masters) 2

theorem row_a0_111120200 : rowOf_a0_111120200.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet, Finset.insert_subset_iff])
    RowsA0.G3.L111120200.row

/-- The row of the label `[1, 1, 1, 2, 1, 0, 2, 0, 0]`. -/
noncomputable def rowOf_a0_111210200 : Row :=
  .ofLabel 27521419127 (rightComb RowsA0.G3.L111210200.box RowsA0.G3.L111210200.q
    (powSign [1, 1, 1, 2, 1, 0, 2, 0, 0]) 0 RowsA0.G3.L111210200.masters) 2

theorem row_a0_111210200 : rowOf_a0_111210200.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet, Finset.insert_subset_iff])
    RowsA0.G3.L111210200.row

/-- The row of the label `[1, 1, 2, 0, 1, 0, 1, 0, 0]`. -/
noncomputable def rowOf_a0_112010100 : Row :=
  .ofLabel 27504633975 (rightComb RowsA0.G2.L112010100.box RowsA0.G2.L112010100.q
    (powSign [1, 1, 2, 0, 1, 0, 1, 0, 0]) 0 RowsA0.G2.L112010100.masters) 2

theorem row_a0_112010100 : rowOf_a0_112010100.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet, Finset.insert_subset_iff])
    RowsA0.G2.L112010100.row

/-- The row of the label `[1, 2, 0, 0, 1, 0, 1, 0, 0]`. -/
noncomputable def rowOf_a0_120010100 : Row :=
  .ofLabel 27504633479 (rightComb RowsA0.G2.L120010100.box RowsA0.G2.L120010100.q
    (powSign [1, 2, 0, 0, 1, 0, 1, 0, 0]) 0 RowsA0.G2.L120010100.masters) 3

theorem row_a0_120010100 : rowOf_a0_120010100.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet])
    RowsA0.G2.L120010100.row

/-- The row of the label `[2, 0, 0, 0, 1, 0, 2, 2, 0]`. -/
noncomputable def rowOf_a0_200010220 : Row :=
  .ofLabel 28058281576 (rightComb RowsA0.G4.L200010220.box RowsA0.G4.L200010220.q
    (powSign [2, 0, 0, 0, 1, 0, 2, 2, 0]) 0 RowsA0.G4.L200010220.masters) 3

theorem row_a0_200010220 : rowOf_a0_200010220.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet, Finset.insert_subset_iff])
    RowsA0.G4.L200010220.row

/-- The row of the label `[2, 0, 0, 0, 2, 0, 1, 1, 0]`. -/
noncomputable def rowOf_a0_200020110 : Row :=
  .ofLabel 27773134440 (rightComb RowsA0.G4.L200020110.box RowsA0.G4.L200020110.q
    (powSign [2, 0, 0, 0, 2, 0, 1, 1, 0]) 0 RowsA0.G4.L200020110.masters) 3

theorem row_a0_200020110 : rowOf_a0_200020110.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet])
    RowsA0.G4.L200020110.row

/-- The row of the label `[2, 0, 0, 0, 2, 0, 2, 2, 0]`. -/
noncomputable def rowOf_a0_200020220 : Row :=
  .ofLabel 28058347112 (rightComb RowsA0.G4.L200020220.box RowsA0.G4.L200020220.q
    (powSign [2, 0, 0, 0, 2, 0, 2, 2, 0]) 0 RowsA0.G4.L200020220.masters) 3

theorem row_a0_200020220 : rowOf_a0_200020220.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet, Finset.insert_subset_iff])
    RowsA0.G4.L200020220.row

/-- The row of the label `[2, 0, 0, 0, 2, 0, 2, 3, 0]`. -/
noncomputable def rowOf_a0_200020230 : Row :=
  .ofLabel 28326782568 (rightComb RowsA0.G4.L200020230.box RowsA0.G4.L200020230.q
    (powSign [2, 0, 0, 0, 2, 0, 2, 3, 0]) 0 RowsA0.G4.L200020230.masters) 3

theorem row_a0_200020230 : rowOf_a0_200020230.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet, Finset.insert_subset_iff])
    RowsA0.G4.L200020230.row

/-- The row of the label `[2, 0, 0, 1, 1, 0, 2, 2, 0]`. -/
noncomputable def rowOf_a0_200110220 : Row :=
  .ofLabel 28058285672 (rightComb RowsA0.G5.L200110220.box RowsA0.G5.L200110220.q
    (powSign [2, 0, 0, 1, 1, 0, 2, 2, 0]) 0 RowsA0.G5.L200110220.masters) 3

theorem row_a0_200110220 : rowOf_a0_200110220.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet, Finset.insert_subset_iff])
    RowsA0.G5.L200110220.row

/-- The row of the label `[2, 0, 0, 1, 1, 0, 2, 3, 0]`. -/
noncomputable def rowOf_a0_200110230 : Row :=
  .ofLabel 28326721128 (rightComb RowsA0.G5.L200110230.box RowsA0.G5.L200110230.q
    (powSign [2, 0, 0, 1, 1, 0, 2, 3, 0]) 0 RowsA0.G5.L200110230.masters) 3

theorem row_a0_200110230 : rowOf_a0_200110230.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet, Finset.insert_subset_iff])
    RowsA0.G5.L200110230.row

/-- The row of the label `[2, 0, 0, 1, 1, 1, 1, 2, 0]`. -/
noncomputable def rowOf_a0_200111120 : Row :=
  .ofLabel 28042557032 (rightComb RowsA0.G6.L200111120.box RowsA0.G6.L200111120.q
    (powSign [2, 0, 0, 1, 1, 1, 1, 2, 0]) 0 RowsA0.G6.L200111120.masters) 2

theorem row_a0_200111120 : rowOf_a0_200111120.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet, Finset.insert_subset_iff])
    RowsA0.G6.L200111120.row

/-- The row of the label `[2, 0, 0, 1, 1, 1, 1, 3, 0]`. -/
noncomputable def rowOf_a0_200111130 : Row :=
  .ofLabel 28310992488 (rightComb RowsA0.G6.L200111130.box RowsA0.G6.L200111130.q
    (powSign [2, 0, 0, 1, 1, 1, 1, 3, 0]) 0 RowsA0.G6.L200111130.masters) 3

theorem row_a0_200111130 : rowOf_a0_200111130.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet, Finset.insert_subset_iff])
    RowsA0.G6.L200111130.row

/-- The row of the label `[2, 0, 0, 1, 1, 1, 2, 2, 0]`. -/
noncomputable def rowOf_a0_200111220 : Row :=
  .ofLabel 28059334248 (rightComb RowsA0.G6.L200111220.box RowsA0.G6.L200111220.q
    (powSign [2, 0, 0, 1, 1, 1, 2, 2, 0]) 0 RowsA0.G6.L200111220.masters) 3

theorem row_a0_200111220 : rowOf_a0_200111220.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet, Finset.insert_subset_iff])
    RowsA0.G6.L200111220.row

/-- The row of the label `[2, 0, 0, 1, 1, 2, 1, 2, 0]`. -/
noncomputable def rowOf_a0_200112120 : Row :=
  .ofLabel 28043605608 (rightComb RowsA0.G6.L200112120.box RowsA0.G6.L200112120.q
    (powSign [2, 0, 0, 1, 1, 2, 1, 2, 0]) 0 RowsA0.G6.L200112120.masters) 3

theorem row_a0_200112120 : rowOf_a0_200112120.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet, Finset.insert_subset_iff])
    RowsA0.G6.L200112120.row

/-- The row of the label `[2, 0, 1, 1, 1, 0, 2, 1, 0]`. -/
noncomputable def rowOf_a0_201110210 : Row :=
  .ofLabel 27789850472 (rightComb RowsA0.G5.L201110210.box RowsA0.G5.L201110210.q
    (powSign [2, 0, 1, 1, 1, 0, 2, 1, 0]) 0 RowsA0.G5.L201110210.masters) 2

theorem row_a0_201110210 : rowOf_a0_201110210.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet, Finset.insert_subset_iff])
    RowsA0.G5.L201110210.row

/-- The row of the label `[2, 0, 1, 1, 1, 0, 3, 1, 0]`. -/
noncomputable def rowOf_a0_201110310 : Row :=
  .ofLabel 27806627688 (rightComb RowsA0.G5.L201110310.box RowsA0.G5.L201110310.q
    (powSign [2, 0, 1, 1, 1, 0, 3, 1, 0]) 0 RowsA0.G5.L201110310.masters) 2

theorem row_a0_201110310 : rowOf_a0_201110310.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet, Finset.insert_subset_iff])
    RowsA0.G5.L201110310.row

/-- The row of the label `[2, 0, 1, 1, 2, 0, 2, 0, 0]`. -/
noncomputable def rowOf_a0_201120200 : Row :=
  .ofLabel 27521480552 (rightComb RowsA0.G3.L201120200.box RowsA0.G3.L201120200.q
    (powSign [2, 0, 1, 1, 2, 0, 2, 0, 0]) 0 RowsA0.G3.L201120200.masters) 3

theorem row_a0_201120200 : rowOf_a0_201120200.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet, Finset.insert_subset_iff])
    RowsA0.G3.L201120200.row

/-- The row of the label `[2, 1, 0, 0, 3, 0, 3, 0, 0]`. -/
noncomputable def rowOf_a0_210030300 : Row :=
  .ofLabel 27538318968 (rightComb RowsA0.G2.L210030300.box RowsA0.G2.L210030300.q
    (powSign [2, 1, 0, 0, 3, 0, 3, 0, 0]) 0 RowsA0.G2.L210030300.masters) 5

theorem row_a0_210030300 : rowOf_a0_210030300.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet])
    RowsA0.G2.L210030300.row

/-- The row of the label `[2, 1, 1, 0, 1, 0, 2, 0, 0]`. -/
noncomputable def rowOf_a0_211010200 : Row :=
  .ofLabel 27521410936 (rightComb RowsA0.G2.L211010200.box RowsA0.G2.L211010200.q
    (powSign [2, 1, 1, 0, 1, 0, 2, 0, 0]) 0 RowsA0.G2.L211010200.masters) 3

theorem row_a0_211010200 : rowOf_a0_211010200.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet, Finset.insert_subset_iff])
    RowsA0.G2.L211010200.row

/-- The row of the label `[2, 1, 1, 0, 2, 0, 1, 1, 0]`. -/
noncomputable def rowOf_a0_211020110 : Row :=
  .ofLabel 27773134712 (rightComb RowsA0.G4.L211020110.box RowsA0.G4.L211020110.q
    (powSign [2, 1, 1, 0, 2, 0, 1, 1, 0]) 0 RowsA0.G4.L211020110.masters) 2

theorem row_a0_211020110 : rowOf_a0_211020110.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet, Finset.insert_subset_iff])
    RowsA0.G4.L211020110.row

/-- The row of the label `[2, 1, 1, 0, 2, 0, 2, 0, 0]`. -/
noncomputable def rowOf_a0_211020200 : Row :=
  .ofLabel 27521476472 (rightComb RowsA0.G2.L211020200.box RowsA0.G2.L211020200.q
    (powSign [2, 1, 1, 0, 2, 0, 2, 0, 0]) 0 RowsA0.G2.L211020200.masters) 3

theorem row_a0_211020200 : rowOf_a0_211020200.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet, Finset.insert_subset_iff])
    RowsA0.G2.L211020200.row

/-- The row of the label `[2, 1, 1, 0, 2, 0, 2, 1, 0]`. -/
noncomputable def rowOf_a0_211020210 : Row :=
  .ofLabel 27789911928 (rightComb RowsA0.G4.L211020210.box RowsA0.G4.L211020210.q
    (powSign [2, 1, 1, 0, 2, 0, 2, 1, 0]) 0 RowsA0.G4.L211020210.masters) 2

theorem row_a0_211020210 : rowOf_a0_211020210.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet, Finset.insert_subset_iff])
    RowsA0.G4.L211020210.row

/-- The row of the label `[2, 1, 1, 0, 3, 0, 2, 0, 0]`. -/
noncomputable def rowOf_a0_211030200 : Row :=
  .ofLabel 27521542008 (rightComb RowsA0.G2.L211030200.box RowsA0.G2.L211030200.q
    (powSign [2, 1, 1, 0, 3, 0, 2, 0, 0]) 0 RowsA0.G2.L211030200.masters) 3

theorem row_a0_211030200 : rowOf_a0_211030200.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet, Finset.insert_subset_iff])
    RowsA0.G2.L211030200.row

/-- The row of the label `[2, 1, 1, 1, 1, 0, 2, 0, 0]`. -/
noncomputable def rowOf_a0_211110200 : Row :=
  .ofLabel 27521415032 (rightComb RowsA0.G3.L211110200.box RowsA0.G3.L211110200.q
    (powSign [2, 1, 1, 1, 1, 0, 2, 0, 0]) 0 RowsA0.G3.L211110200.masters) 2

theorem row_a0_211110200 : rowOf_a0_211110200.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet, Finset.insert_subset_iff])
    RowsA0.G3.L211110200.row

/-- The row of the label `[2, 1, 1, 1, 1, 0, 3, 0, 0]`. -/
noncomputable def rowOf_a0_211110300 : Row :=
  .ofLabel 27538192248 (rightComb RowsA0.G3.L211110300.box RowsA0.G3.L211110300.q
    (powSign [2, 1, 1, 1, 1, 0, 3, 0, 0]) 0 RowsA0.G3.L211110300.masters) 3

theorem row_a0_211110300 : rowOf_a0_211110300.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet, Finset.insert_subset_iff])
    RowsA0.G3.L211110300.row

/-- The row of the label `[2, 1, 1, 1, 2, 0, 2, 0, 0]`. -/
noncomputable def rowOf_a0_211120200 : Row :=
  .ofLabel 27521480568 (rightComb RowsA0.G3.L211120200.box RowsA0.G3.L211120200.q
    (powSign [2, 1, 1, 1, 2, 0, 2, 0, 0]) 0 RowsA0.G3.L211120200.masters) 2

theorem row_a0_211120200 : rowOf_a0_211120200.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet, Finset.insert_subset_iff])
    RowsA0.G3.L211120200.row

/-- The row of the label `[2, 1, 1, 2, 1, 0, 2, 0, 0]`. -/
noncomputable def rowOf_a0_211210200 : Row :=
  .ofLabel 27521419128 (rightComb RowsA0.G3.L211210200.box RowsA0.G3.L211210200.q
    (powSign [2, 1, 1, 2, 1, 0, 2, 0, 0]) 0 RowsA0.G3.L211210200.masters) 2

theorem row_a0_211210200 : rowOf_a0_211210200.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet, Finset.insert_subset_iff])
    RowsA0.G3.L211210200.row

/-- The row of the label `[3, 0, 0, 0, 1, 0, 2, 2, 0]`. -/
noncomputable def rowOf_a0_300010220 : Row :=
  .ofLabel 28058281577 (rightComb RowsA0.G4.L300010220.box RowsA0.G4.L300010220.q
    (powSign [3, 0, 0, 0, 1, 0, 2, 2, 0]) 0 RowsA0.G4.L300010220.masters) 3

theorem row_a0_300010220 : rowOf_a0_300010220.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet, Finset.insert_subset_iff])
    RowsA0.G4.L300010220.row

/-- The row of the label `[3, 1, 0, 0, 2, 0, 3, 0, 0]`. -/
noncomputable def rowOf_a0_310020300 : Row :=
  .ofLabel 27538253433 (rightComb RowsA0.G2.L310020300.box RowsA0.G2.L310020300.q
    (powSign [3, 1, 0, 0, 2, 0, 3, 0, 0]) 0 RowsA0.G2.L310020300.masters) 5

theorem row_a0_310020300 : rowOf_a0_310020300.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet])
    RowsA0.G2.L310020300.row

/-- The row of the label `[3, 1, 1, 0, 1, 0, 1, 1, 0]`. -/
noncomputable def rowOf_a0_311010110 : Row :=
  .ofLabel 27773069177 (rightComb RowsA0.G4.L311010110.box RowsA0.G4.L311010110.q
    (powSign [3, 1, 1, 0, 1, 0, 1, 1, 0]) 0 RowsA0.G4.L311010110.masters) 2

theorem row_a0_311010110 : rowOf_a0_311010110.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet, Finset.insert_subset_iff])
    RowsA0.G4.L311010110.row

/-- The row of the label `[3, 1, 1, 0, 1, 0, 2, 0, 0]`. -/
noncomputable def rowOf_a0_311010200 : Row :=
  .ofLabel 27521410937 (rightComb RowsA0.G2.L311010200.box RowsA0.G2.L311010200.q
    (powSign [3, 1, 1, 0, 1, 0, 2, 0, 0]) 0 RowsA0.G2.L311010200.masters) 3

theorem row_a0_311010200 : rowOf_a0_311010200.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet, Finset.insert_subset_iff])
    RowsA0.G2.L311010200.row

/-- The rows of this pair. -/
noncomputable def rowsA0 : List Row := [
  rowOf_a0_000120220,
  rowOf_a0_000121120,
  rowOf_a0_10m1010110,
  rowOf_a0_100020110,
  rowOf_a0_100020220,
  rowOf_a0_100020230,
  rowOf_a0_100110220,
  rowOf_a0_100110230,
  rowOf_a0_100111120,
  rowOf_a0_100111130,
  rowOf_a0_100111220,
  rowOf_a0_100112120,
  rowOf_a0_101110210,
  rowOf_a0_101110310,
  rowOf_a0_101120200,
  rowOf_a0_102010100,
  rowOf_a0_111010120,
  rowOf_a0_111020200,
  rowOf_a0_111020210,
  rowOf_a0_111030200,
  rowOf_a0_111110200,
  rowOf_a0_111110300,
  rowOf_a0_111120200,
  rowOf_a0_111210200,
  rowOf_a0_112010100,
  rowOf_a0_120010100,
  rowOf_a0_200010220,
  rowOf_a0_200020110,
  rowOf_a0_200020220,
  rowOf_a0_200020230,
  rowOf_a0_200110220,
  rowOf_a0_200110230,
  rowOf_a0_200111120,
  rowOf_a0_200111130,
  rowOf_a0_200111220,
  rowOf_a0_200112120,
  rowOf_a0_201110210,
  rowOf_a0_201110310,
  rowOf_a0_201120200,
  rowOf_a0_210030300,
  rowOf_a0_211010200,
  rowOf_a0_211020110,
  rowOf_a0_211020200,
  rowOf_a0_211020210,
  rowOf_a0_211030200,
  rowOf_a0_211110200,
  rowOf_a0_211110300,
  rowOf_a0_211120200,
  rowOf_a0_211210200,
  rowOf_a0_300010220,
  rowOf_a0_310020300,
  rowOf_a0_311010110,
  rowOf_a0_311010200]

theorem rowsA0_holds : ∀ r ∈ rowsA0, r.Holds prob badSet :=
  List.forall_iff_forall_mem.1 ⟨
    row_a0_000120220,
    row_a0_000121120,
    row_a0_10m1010110,
    row_a0_100020110,
    row_a0_100020220,
    row_a0_100020230,
    row_a0_100110220,
    row_a0_100110230,
    row_a0_100111120,
    row_a0_100111130,
    row_a0_100111220,
    row_a0_100112120,
    row_a0_101110210,
    row_a0_101110310,
    row_a0_101120200,
    row_a0_102010100,
    row_a0_111010120,
    row_a0_111020200,
    row_a0_111020210,
    row_a0_111030200,
    row_a0_111110200,
    row_a0_111110300,
    row_a0_111120200,
    row_a0_111210200,
    row_a0_112010100,
    row_a0_120010100,
    row_a0_200010220,
    row_a0_200020110,
    row_a0_200020220,
    row_a0_200020230,
    row_a0_200110220,
    row_a0_200110230,
    row_a0_200111120,
    row_a0_200111130,
    row_a0_200111220,
    row_a0_200112120,
    row_a0_201110210,
    row_a0_201110310,
    row_a0_201120200,
    row_a0_210030300,
    row_a0_211010200,
    row_a0_211020110,
    row_a0_211020200,
    row_a0_211020210,
    row_a0_211030200,
    row_a0_211110200,
    row_a0_211110300,
    row_a0_211120200,
    row_a0_211210200,
    row_a0_300010220,
    row_a0_310020300,
    row_a0_311010110,
    row_a0_311010200⟩

end QED.FourLoop.SetThree.Num
