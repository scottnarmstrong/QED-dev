/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.FinStep.CertDen

/-!
# Reductions of masters from the certificates of the sector `1`, group 3

Generated file. For a master, or the derivative of a master, that is a multiple of a label with a
certificate, the kernel checks that the certificate and the reductions `lev` of its masters give the
combination `red` or `slope` of the integrals `cols`.
-/

@[expose] public section

open QED.Algebra.CompactCert (Poly3)

namespace QED.FourLoop.SetThree.Num.FinStep

theorem certRed18 : certOk lev 101 21 11 128 [4, 0, 0, 0, 2] RowsA1.G3.L010120120.box
    RowsA1.G3.L010120120.q 1 (-1 * powSign [0, 1, 0, 1, 2, 0, 1, 2, 0]) 1
    RowsA1.G3.L010120120.masters 3 red18 = true := by
  decide +kernel

/-- The reduction of the master 18, `-1` times the label `[0, 1, 0, 1, 2, 0, 1, 2, 0]` of the
sector `1`. -/
theorem redHolds_18 (hL : LevHolds) : RedHolds 18 :=
  redHolds_of (b := 18) (c := -1) rfl (by norm_num) (by decide +kernel)
    (bigO_label (w := 3) certRed18 RowsA1.G3.L010120120.row
      (by simp [badSet]) (by norm_num) hL
      RowsA1.G3.L010120120.q_low RowsA1.G3.L010120120.q_ne)

/-- Terms of higher order in `d - 4` of the denominator for the master 39. -/
def denRed39 : Poly3 := [(2, 7, 0, 63700992), (3, 7, 0, -47775744), (4, 7, 0, 11943936), (5, 7, 0,
  -995328)]

theorem certRed39 : certOk lev 106 24 11 768 [4, 0, 0, 0, 2] RowsA1.G3.L010121120.box
    (RowsA1.G3.L010121120.q ++ denRed39) 1 (1 * powSign [0, 1, 0, 1, 2, 1, 1, 2, 0]) 1
    RowsA1.G3.L010121120.masters 3 red39 = true := by
  decide +kernel

/-- The reduction of the master 39, `1` times the label `[0, 1, 0, 1, 2, 1, 1, 2, 0]` of the
sector `1`. -/
theorem redHolds_39 (hL : LevHolds) : RedHolds 39 :=
  redHolds_of (b := 39) (c := 1) rfl (by norm_num) (by decide +kernel)
    (bigO_label_den (p := 3) (w := 3) certRed39 RowsA1.G3.L010121120.row
      (by simp [badSet]) (by norm_num) hL
      RowsA1.G3.L010121120.q_low RowsA1.G3.L010121120.q_ne
      (by decide +kernel) (PoleAll.poles_of_bound (by decide +kernel)) (by norm_num))

theorem certSlope18 : certOk lev 106 27 11 128 [4, 1, 0, 0, 3] RowsA1.G3.L020120120.box
    RowsA1.G3.L020120120.q 1 (1 * powSign [0, 2, 0, 1, 2, 0, 1, 2, 0]) 1
    RowsA1.G3.L020120120.masters 3 slope18 = true := by
  decide +kernel

/-- The reduction of the derivative of the master 18, `1` times the label `[0, 2, 0, 1, 2, 0, 1,
2, 0]` of the sector `1`. -/
theorem slopeHolds_18 (hL : LevHolds) : SlopeHolds 18 :=
  slopeHolds_of (a := 18) (c := 1) (e := 1) rfl (by decide +kernel) (by norm_num)
    (by decide +kernel)
    (bigO_label (w := 3) certSlope18 RowsA1.G3.L020120120.row
      (by simp [badSet]) (by norm_num) hL
      RowsA1.G3.L020120120.q_low RowsA1.G3.L020120120.q_ne)

/-- Terms of higher order in `d - 4` of the denominator for the derivative of the master 39. -/
def denSlope39 : Poly3 := [(3, 7, 0, -254803968), (4, 7, 0, 254803968), (5, 7, 0, -95551488), (6,
  7, 0, 15925248), (7, 7, 0, -995328)]

theorem certSlope39 : certOk lev 111 29 11 768 [4, 1, 0, 0, 3] RowsA1.G3.L020121120.box
    (RowsA1.G3.L020121120.q ++ denSlope39) 1 (-1 * powSign [0, 2, 0, 1, 2, 1, 1, 2, 0]) 1
    RowsA1.G3.L020121120.masters 3 slope39 = true := by
  decide +kernel

/-- The reduction of the derivative of the master 39, `-1` times the label `[0, 2, 0, 1, 2, 1, 1,
2, 0]` of the sector `1`. -/
theorem slopeHolds_39 (hL : LevHolds) : SlopeHolds 39 :=
  slopeHolds_of (a := 39) (c := -1) (e := 1) rfl (by decide +kernel) (by norm_num)
    (by decide +kernel)
    (bigO_label_den (p := 3) (w := 3) certSlope39 RowsA1.G3.L020121120.row
      (by simp [badSet]) (by norm_num) hL
      RowsA1.G3.L020121120.q_low RowsA1.G3.L020121120.q_ne
      (by decide +kernel) (PoleAll.poles_of_bound (by decide +kernel)) (by norm_num))

end QED.FourLoop.SetThree.Num.FinStep

end
