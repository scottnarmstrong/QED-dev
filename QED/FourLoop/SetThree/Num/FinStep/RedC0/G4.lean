/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.FinStep.CertDen

/-!
# Reductions of masters from the certificates of the sector `6`, group 4

Generated file. For a master, or the derivative of a master, that is a multiple of a label with a
certificate, the kernel checks that the certificate and the reductions `lev` of its masters give the
combination `red` or `slope` of the integrals `cols`.
-/

@[expose] public section

open QED.Algebra.CompactCert (Poly3)

namespace QED.FourLoop.SetThree.Num.FinStep

theorem certRed49 : certOk lev 97 14 10 128 [3] RowsC0.G4.L011102110.box RowsC0.G4.L011102110.q 2
    (-1 * powSign [0, 1, 1, 1, 0, 2, 1, 1, 0]) 6 RowsC0.G4.L011102110.masters 2 red49 = true := by
  decide +kernel

/-- The reduction of the master 49, `-1` times the label `[0, 1, 1, 1, 0, 2, 1, 1, 0]` of the
sector `6`. -/
theorem redHolds_49 (hL : LevHolds) : RedHolds 49 :=
  redHolds_of (b := 49) (c := -1) rfl (by norm_num) (by decide +kernel)
    (bigO_label (w := 2) certRed49 RowsC0.G4.L011102110.row
      (by simp [badSet, Finset.insert_subset_iff]) (by norm_num) hL
      RowsC0.G4.L011102110.q_low RowsC0.G4.L011102110.q_ne)

/-- Terms of higher order in `d - 4` of the denominator for the master 60. -/
def denRed60 : Poly3 := [(1, 8, 0, -65536), (2, 8, 0, 16384), (3, 8, 0, 16384), (4, 8, 0, -4096)]

theorem certRed60 : certOk lev 100 16 13 512 [5] RowsC0.G4.L011102210.box (RowsC0.G4.L011102210.q
    ++ denRed60) 3 (1 * powSign [0, 1, 1, 1, 0, 2, 2, 1, 0]) 6 RowsC0.G4.L011102210.masters 2
    red60 = true := by
  decide +kernel

/-- The reduction of the master 60, `1` times the label `[0, 1, 1, 1, 0, 2, 2, 1, 0]` of the
sector `6`. -/
theorem redHolds_60 (hL : LevHolds) : RedHolds 60 :=
  redHolds_of (b := 60) (c := 1) rfl (by norm_num) (by decide +kernel)
    (bigO_label_den (p := 3) (w := 2) certRed60 RowsC0.G4.L011102210.row
      (by simp [badSet, Finset.insert_subset_iff]) (by norm_num) hL
      RowsC0.G4.L011102210.q_low RowsC0.G4.L011102210.q_ne
      (by decide +kernel) (PoleAll.poles_of_bound (by decide +kernel)) (by norm_num))

/-- Terms of higher order in `d - 4` of the denominator for the master 61. -/
def denRed61 : Poly3 := [(1, 7, 0, 491520), (2, 7, 0, -122880), (3, 7, 0, -122880), (4, 7, 0,
  30720)]

theorem certRed61 : certOk lev 100 15 11 1024 [4] RowsC0.G4.L011103110.box (RowsC0.G4.L011103110.q
    ++ denRed61) 2 (1 * powSign [0, 1, 1, 1, 0, 3, 1, 1, 0]) 6 RowsC0.G4.L011103110.masters 2
    red61 = true := by
  decide +kernel

/-- The reduction of the master 61, `1` times the label `[0, 1, 1, 1, 0, 3, 1, 1, 0]` of the
sector `6`. -/
theorem redHolds_61 (hL : LevHolds) : RedHolds 61 :=
  redHolds_of (b := 61) (c := 1) rfl (by norm_num) (by decide +kernel)
    (bigO_label_den (p := 3) (w := 2) certRed61 RowsC0.G4.L011103110.row
      (by simp [badSet, Finset.insert_subset_iff]) (by norm_num) hL
      RowsC0.G4.L011103110.q_low RowsC0.G4.L011103110.q_ne
      (by decide +kernel) (PoleAll.poles_of_bound (by decide +kernel)) (by norm_num))

end QED.FourLoop.SetThree.Num.FinStep

end
