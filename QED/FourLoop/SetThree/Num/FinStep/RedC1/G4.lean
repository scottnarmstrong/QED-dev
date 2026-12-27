/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.FinStep.CertDen

/-!
# Reductions of masters from the certificates of the sector `7`, group 4

Generated file. For a master, or the derivative of a master, that is a multiple of a label with a
certificate, the kernel checks that the certificate and the reductions `lev` of its masters give the
combination `red` or `slope` of the integrals `cols`.
-/

@[expose] public section

open QED.Algebra.CompactCert (Poly3)

namespace QED.FourLoop.SetThree.Num.FinStep

theorem certRed74 : certOk lev 106 27 10 384 [3, 1] RowsC1.G4.L010111120.box
    RowsC1.G4.L010111120.q 2 (-1 * powSign [0, 1, 0, 1, 1, 1, 1, 2, 0]) 7
    RowsC1.G4.L010111120.masters 2 red74 = true := by
  decide +kernel

/-- The reduction of the master 74, `-1` times the label `[0, 1, 0, 1, 1, 1, 1, 2, 0]` of the
sector `7`. -/
theorem redHolds_74 (hL : LevHolds) : RedHolds 74 :=
  redHolds_of (b := 74) (c := -1) rfl (by norm_num) (by decide +kernel)
    (bigO_label (w := 2) certRed74 RowsC1.G4.L010111120.row
      (by simp [badSet, Finset.insert_subset_iff]) (by norm_num) hL
      RowsC1.G4.L010111120.q_low RowsC1.G4.L010111120.q_ne)

/-- Terms of higher order in `d - 4` of the denominator for the master 75. -/
def denRed75 : Poly3 := [(4, 8, 0, -951091200), (5, 8, 0, 1581465600), (6, 8, 0, -695347200), (8,
  8, 0, 130291200), (9, 8, 0, -88473600), (10, 8, 0, 25747200), (11, 8, 0, -2592000)]

theorem certRed75 : certOk lev 110 31 12 384 [4, 1, 0, 0, 1] RowsC1.G4.L010112110.box
    (RowsC1.G4.L010112110.q ++ denRed75) 3 (-1 * powSign [0, 1, 0, 1, 1, 2, 1, 1, 0]) 7
    RowsC1.G4.L010112110.masters 2 red75 = true := by
  decide +kernel

/-- The reduction of the master 75, `-1` times the label `[0, 1, 0, 1, 1, 2, 1, 1, 0]` of the
sector `7`. -/
theorem redHolds_75 (hL : LevHolds) : RedHolds 75 :=
  redHolds_of (b := 75) (c := -1) rfl (by norm_num) (by decide +kernel)
    (bigO_label_den (p := 3) (w := 2) certRed75 RowsC1.G4.L010112110.row
      (by simp [badSet, Finset.insert_subset_iff]) (by norm_num) hL
      RowsC1.G4.L010112110.q_low RowsC1.G4.L010112110.q_ne
      (by decide +kernel) (PoleAll.poles_of_bound (by decide +kernel)) (by norm_num))

theorem certSlope74 : certOk lev 113 34 10 384 [3, 2, 0, 0, 2] RowsC1.G4.L020111120.box
    RowsC1.G4.L020111120.q 2 (1 * powSign [0, 2, 0, 1, 1, 1, 1, 2, 0]) 7
    RowsC1.G4.L020111120.masters 2 slope74 = true := by
  decide +kernel

/-- The reduction of the derivative of the master 74, `1` times the label `[0, 2, 0, 1, 1, 1, 1,
2, 0]` of the sector `7`. -/
theorem slopeHolds_74 (hL : LevHolds) : SlopeHolds 74 :=
  slopeHolds_of (a := 74) (c := 1) (e := 1) rfl (by decide +kernel) (by norm_num)
    (by decide +kernel)
    (bigO_label (w := 2) certSlope74 RowsC1.G4.L020111120.row
      (by simp [badSet, Finset.insert_subset_iff]) (by norm_num) hL
      RowsC1.G4.L020111120.q_low RowsC1.G4.L020111120.q_ne)

/-- Terms of higher order in `d - 4` of the denominator for the derivative of the master 75. -/
def denSlope75 : Poly3 := [(5, 7, 0, 3804364800), (6, 7, 0, -7276953600), (7, 7, 0, 4362854400),
  (8, 7, 0, -695347200), (9, 7, 0, -521164800), (10, 7, 0, 484185600), (11, 7, 0, -191462400),
  (12, 7, 0, 36115200), (13, 7, 0, -2592000)]

theorem certSlope75 : certOk lev 114 36 11 384 [4, 2, 0, 0, 2] RowsC1.G4.L020112110.box
    (RowsC1.G4.L020112110.q ++ denSlope75) 2 (1 * powSign [0, 2, 0, 1, 1, 2, 1, 1, 0]) 7
    RowsC1.G4.L020112110.masters 2 slope75 = true := by
  decide +kernel

/-- The reduction of the derivative of the master 75, `1` times the label `[0, 2, 0, 1, 1, 2, 1,
1, 0]` of the sector `7`. -/
theorem slopeHolds_75 (hL : LevHolds) : SlopeHolds 75 :=
  slopeHolds_of (a := 75) (c := 1) (e := 1) rfl (by decide +kernel) (by norm_num)
    (by decide +kernel)
    (bigO_label_den (p := 3) (w := 2) certSlope75 RowsC1.G4.L020112110.row
      (by simp [badSet, Finset.insert_subset_iff]) (by norm_num) hL
      RowsC1.G4.L020112110.q_low RowsC1.G4.L020112110.q_ne
      (by decide +kernel) (PoleAll.poles_of_bound (by decide +kernel)) (by norm_num))

end QED.FourLoop.SetThree.Num.FinStep

end
