/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.FinStep.CertDen

/-!
# Reductions of masters from the certificates of the sector `6`, group 3

Generated file. For a master, or the derivative of a master, that is a multiple of a label with a
certificate, the kernel checks that the certificate and the reductions `lev` of its masters give the
combination `red` or `slope` of the integrals `cols`.
-/

@[expose] public section

open QED.Algebra.CompactCert (Poly3)

namespace QED.FourLoop.SetThree.Num.FinStep

theorem certRed56 : certOk lev 122 38 10 128 [3, 1, 0, 0, 2, 0, 0, 5] RowsC0.G3.L111011200.box
    RowsC0.G3.L111011200.q 1 (-1 * powSign [1, 1, 1, 0, 1, 1, 2, 0, 0]) 6
    RowsC0.G3.L111011200.masters 3 red56 = true := by
  decide +kernel

/-- The reduction of the master 56, `-1` times the label `[1, 1, 1, 0, 1, 1, 2, 0, 0]` of the
sector `6`. -/
theorem redHolds_56 (hL : LevHolds) : RedHolds 56 :=
  redHolds_of (b := 56) (c := -1) rfl (by norm_num) (by decide +kernel)
    (bigO_label (w := 3) certRed56 RowsC0.G3.L111011200.row
      (by simp [badSet, Finset.insert_subset_iff]) (by norm_num) hL
      RowsC0.G3.L111011200.q_low RowsC0.G3.L111011200.q_ne)

/-- Terms of higher order in `d - 4` of the denominator for the master 57. -/
def denRed57 : Poly3 := [(3, 8, 0, 147456), (4, 8, 0, -16384), (5, 8, 0, -23552), (6, 8, 0, 5632),
  (7, 8, 0, -256)]

theorem certRed57 : certOk lev 126 42 12 128 [4, 1, 0, 0, 2, 0, 0, 6] RowsC0.G3.L111012100.box
    (RowsC0.G3.L111012100.q ++ denRed57) 2 (-1 * powSign [1, 1, 1, 0, 1, 2, 1, 0, 0]) 6
    RowsC0.G3.L111012100.masters 3 red57 = true := by
  decide +kernel

/-- The reduction of the master 57, `-1` times the label `[1, 1, 1, 0, 1, 2, 1, 0, 0]` of the
sector `6`. -/
theorem redHolds_57 (hL : LevHolds) : RedHolds 57 :=
  redHolds_of (b := 57) (c := -1) rfl (by norm_num) (by decide +kernel)
    (bigO_label_den (p := 3) (w := 3) certRed57 RowsC0.G3.L111012100.row
      (by simp [badSet, Finset.insert_subset_iff]) (by norm_num) hL
      RowsC0.G3.L111012100.q_low RowsC0.G3.L111012100.q_ne
      (by decide +kernel) (PoleAll.poles_of_bound (by decide +kernel)) (by norm_num))

/-- Terms of higher order in `d - 4` of the denominator for the master 58. -/
def denRed58 : Poly3 := [(3, 8, 0, 147456), (4, 8, 0, -16384), (5, 8, 0, -23552), (6, 8, 0, 5632),
  (7, 8, 0, -256)]

theorem certRed58 : certOk lev 123 40 12 128 [4, 1, 0, 0, 2, 0, 0, 5] RowsC0.G3.L111021100.box
    (RowsC0.G3.L111021100.q ++ denRed58) 2 (-1 * powSign [1, 1, 1, 0, 2, 1, 1, 0, 0]) 6
    RowsC0.G3.L111021100.masters 3 red58 = true := by
  decide +kernel

/-- The reduction of the master 58, `-1` times the label `[1, 1, 1, 0, 2, 1, 1, 0, 0]` of the
sector `6`. -/
theorem redHolds_58 (hL : LevHolds) : RedHolds 58 :=
  redHolds_of (b := 58) (c := -1) rfl (by norm_num) (by decide +kernel)
    (bigO_label_den (p := 3) (w := 3) certRed58 RowsC0.G3.L111021100.row
      (by simp [badSet, Finset.insert_subset_iff]) (by norm_num) hL
      RowsC0.G3.L111021100.q_low RowsC0.G3.L111021100.q_ne
      (by decide +kernel) (PoleAll.poles_of_bound (by decide +kernel)) (by norm_num))

theorem certSlope56 : certOk lev 126 42 10 128 [3, 2, 0, 0, 3, 0, 0, 5] RowsC0.G3.L211011200.box
    RowsC0.G3.L211011200.q 1 (1 * powSign [2, 1, 1, 0, 1, 1, 2, 0, 0]) 6
    RowsC0.G3.L211011200.masters 3 slope56 = true := by
  decide +kernel

/-- The reduction of the derivative of the master 56, `1` times the label `[2, 1, 1, 0, 1, 1, 2,
0, 0]` of the sector `6`. -/
theorem slopeHolds_56 (hL : LevHolds) : SlopeHolds 56 :=
  slopeHolds_of (a := 56) (c := 1) (e := 1) rfl (by decide +kernel) (by norm_num)
    (by decide +kernel)
    (bigO_label (w := 3) certSlope56 RowsC0.G3.L211011200.row
      (by simp [badSet, Finset.insert_subset_iff]) (by norm_num) hL
      RowsC0.G3.L211011200.q_low RowsC0.G3.L211011200.q_ne)

/-- Terms of higher order in `d - 4` of the denominator for the derivative of the master 57. -/
def denSlope57 : Poly3 := [(4, 8, 0, 589824), (5, 8, 0, -212992), (6, 8, 0, -77824), (7, 8, 0,
  46080), (8, 8, 0, -6656), (9, 8, 0, 256)]

theorem certSlope57 : certOk lev 131 47 12 128 [4, 2, 0, 0, 3, 0, 0, 6] RowsC0.G3.L211012100.box
    (RowsC0.G3.L211012100.q ++ denSlope57) 2 (1 * powSign [2, 1, 1, 0, 1, 2, 1, 0, 0]) 6
    RowsC0.G3.L211012100.masters 3 slope57 = true := by
  decide +kernel

/-- The reduction of the derivative of the master 57, `1` times the label `[2, 1, 1, 0, 1, 2, 1,
0, 0]` of the sector `6`. -/
theorem slopeHolds_57 (hL : LevHolds) : SlopeHolds 57 :=
  slopeHolds_of (a := 57) (c := 1) (e := 1) rfl (by decide +kernel) (by norm_num)
    (by decide +kernel)
    (bigO_label_den (p := 3) (w := 3) certSlope57 RowsC0.G3.L211012100.row
      (by simp [badSet, Finset.insert_subset_iff]) (by norm_num) hL
      RowsC0.G3.L211012100.q_low RowsC0.G3.L211012100.q_ne
      (by decide +kernel) (PoleAll.poles_of_bound (by decide +kernel)) (by norm_num))

/-- Terms of higher order in `d - 4` of the denominator for the derivative of the master 58. -/
def denSlope58 : Poly3 := [(4, 8, 0, 589824), (5, 8, 0, -212992), (6, 8, 0, -77824), (7, 8, 0,
  46080), (8, 8, 0, -6656), (9, 8, 0, 256)]

theorem certSlope58 : certOk lev 131 47 12 128 [4, 2, 0, 0, 3, 0, 0, 6] RowsC0.G3.L211021100.box
    (RowsC0.G3.L211021100.q ++ denSlope58) 2 (1 * powSign [2, 1, 1, 0, 2, 1, 1, 0, 0]) 6
    RowsC0.G3.L211021100.masters 3 slope58 = true := by
  decide +kernel

/-- The reduction of the derivative of the master 58, `1` times the label `[2, 1, 1, 0, 2, 1, 1,
0, 0]` of the sector `6`. -/
theorem slopeHolds_58 (hL : LevHolds) : SlopeHolds 58 :=
  slopeHolds_of (a := 58) (c := 1) (e := 1) rfl (by decide +kernel) (by norm_num)
    (by decide +kernel)
    (bigO_label_den (p := 3) (w := 3) certSlope58 RowsC0.G3.L211021100.row
      (by simp [badSet, Finset.insert_subset_iff]) (by norm_num) hL
      RowsC0.G3.L211021100.q_low RowsC0.G3.L211021100.q_ne
      (by decide +kernel) (PoleAll.poles_of_bound (by decide +kernel)) (by norm_num))

end QED.FourLoop.SetThree.Num.FinStep

end
