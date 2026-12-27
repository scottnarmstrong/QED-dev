/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.FinStep.CertDen

/-!
# Reductions of masters from the certificates of the sector `7`, group 1

Generated file. For a master, or the derivative of a master, that is a multiple of a label with a
certificate, the kernel checks that the certificate and the reductions `lev` of its masters give the
combination `red` or `slope` of the integrals `cols`.
-/

@[expose] public section

open QED.Algebra.CompactCert (Poly3)

namespace QED.FourLoop.SetThree.Num.FinStep

theorem certRed79 : certOk lev 104 23 10 96 [4, 1, 0, 0, 1] RowsC1.G1.L111102010.box
    RowsC1.G1.L111102010.q 1 (-1 * powSign [1, 1, 1, 1, 0, 2, 0, 1, 0]) 7
    RowsC1.G1.L111102010.masters 2 red79 = true := by
  decide +kernel

/-- The reduction of the master 79, `-1` times the label `[1, 1, 1, 1, 0, 2, 0, 1, 0]` of the
sector `7`. -/
theorem redHolds_79 (hL : LevHolds) : RedHolds 79 :=
  redHolds_of (b := 79) (c := -1) rfl (by norm_num) (by decide +kernel)
    (bigO_label (w := 2) certRed79 RowsC1.G1.L111102010.row
      (by simp [badSet, Finset.insert_subset_iff]) (by norm_num) hL
      RowsC1.G1.L111102010.q_low RowsC1.G1.L111102010.q_ne)

/-- Terms of higher order in `d - 4` of the denominator for the derivative of the master 79. -/
def denSlope79 : Poly3 := [(3, 6, 0, 217645056), (4, 6, 0, -236224512), (5, 6, 0, -2985984), (6,
  6, 0, 34504704), (7, 6, 0, -17127936), (8, 6, 0, 4292352), (9, 6, 0, -20736), (10, 6, 0,
  -82944)]

theorem certSlope79 : certOk lev 109 28 10 96 [4, 2, 0, 0, 2] RowsC1.G1.L121102010.box
    (RowsC1.G1.L121102010.q ++ denSlope79) 1 (1 * powSign [1, 2, 1, 1, 0, 2, 0, 1, 0]) 7
    RowsC1.G1.L121102010.masters 2 slope79 = true := by
  decide +kernel

/-- The reduction of the derivative of the master 79, `1` times the label `[1, 2, 1, 1, 0, 2, 0,
1, 0]` of the sector `7`. -/
theorem slopeHolds_79 (hL : LevHolds) : SlopeHolds 79 :=
  slopeHolds_of (a := 79) (c := 1) (e := 1) rfl (by decide +kernel) (by norm_num)
    (by decide +kernel)
    (bigO_label_den (p := 3) (w := 2) certSlope79 RowsC1.G1.L121102010.row
      (by simp [badSet, Finset.insert_subset_iff]) (by norm_num) hL
      RowsC1.G1.L121102010.q_low RowsC1.G1.L121102010.q_ne
      (by decide +kernel) (PoleAll.poles_of_bound (by decide +kernel)) (by norm_num))

/-- Terms of higher order in `d - 4` of the denominator for the derivative of the master 81. -/
def denSlope81 : Poly3 := [(3, 6, 0, 435290112), (4, 6, 0, -472449024), (5, 6, 0, -5971968), (6,
  6, 0, 69009408), (7, 6, 0, -34255872), (8, 6, 0, 8584704), (9, 6, 0, -41472), (10, 6, 0,
  -165888)]

theorem certSlope81 : certOk lev 109 27 10 96 [4, 2, 0, 0, 2] RowsC1.G1.L131101010.box
    (RowsC1.G1.L131101010.q ++ denSlope81) 1 (2 * powSign [1, 3, 1, 1, 0, 1, 0, 1, 0]) 7
    RowsC1.G1.L131101010.masters 2 slope81 = true := by
  decide +kernel

/-- The reduction of the derivative of the master 81, `2` times the label `[1, 3, 1, 1, 0, 1, 0,
1, 0]` of the sector `7`. -/
theorem slopeHolds_81 (hL : LevHolds) : SlopeHolds 81 :=
  slopeHolds_of (a := 81) (c := 2) (e := 2) rfl (by decide +kernel) (by norm_num)
    (by decide +kernel)
    (bigO_label_den (p := 3) (w := 2) certSlope81 RowsC1.G1.L131101010.row
      (by simp [badSet, Finset.insert_subset_iff]) (by norm_num) hL
      RowsC1.G1.L131101010.q_low RowsC1.G1.L131101010.q_ne
      (by decide +kernel) (PoleAll.poles_of_bound (by decide +kernel)) (by norm_num))

end QED.FourLoop.SetThree.Num.FinStep

end
