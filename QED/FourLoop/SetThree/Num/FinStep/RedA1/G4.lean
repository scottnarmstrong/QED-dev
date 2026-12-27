/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.FinStep.Cert

/-!
# Reductions of masters from the certificates of the sector `1`, group 4

Generated file. For a master, or the derivative of a master, that is a multiple of a label with a
certificate, the kernel checks that the certificate and the reductions `lev` of its masters give the
combination `red` or `slope` of the integrals `cols`.
-/

@[expose] public section

namespace QED.FourLoop.SetThree.Num.FinStep

theorem certRed34 : certOk lev 92 13 10 128 [3] RowsA1.G4.L101110210.box RowsA1.G4.L101110210.q 2
    (-1 * powSign [1, 0, 1, 1, 1, 0, 2, 1, 0]) 1 RowsA1.G4.L101110210.masters 2 red34 = true := by
  decide +kernel

/-- The reduction of the master 34, `-1` times the label `[1, 0, 1, 1, 1, 0, 2, 1, 0]` of the
sector `1`. -/
theorem redHolds_34 (hL : LevHolds) : RedHolds 34 :=
  redHolds_of (b := 34) (c := -1) rfl (by norm_num) (by decide +kernel)
    (bigO_label (w := 2) certRed34 RowsA1.G4.L101110210.row
      (Finset.empty_subset _) (by norm_num) hL
      RowsA1.G4.L101110210.q_low RowsA1.G4.L101110210.q_ne)

theorem certSlope86 : certOk lev 128 43 9 128 [3, 2, 0, 0, 4, 0, 0, 5] RowsA1.G4.L131110110.box
    RowsA1.G4.L131110110.q 1 (2 * powSign [1, 3, 1, 1, 1, 0, 1, 1, 0]) 1
    RowsA1.G4.L131110110.masters 2 slope86 = true := by
  decide +kernel

/-- The reduction of the derivative of the master 86, `2` times the label `[1, 3, 1, 1, 1, 0, 1,
1, 0]` of the sector `1`. -/
theorem slopeHolds_86 (hL : LevHolds) : SlopeHolds 86 :=
  slopeHolds_of (a := 86) (c := 2) (e := 2) rfl (by decide +kernel) (by norm_num)
    (by decide +kernel)
    (bigO_label (w := 2) certSlope86 RowsA1.G4.L131110110.row
      (by simp [badSet, Finset.insert_subset_iff]) (by norm_num) hL
      RowsA1.G4.L131110110.q_low RowsA1.G4.L131110110.q_ne)

end QED.FourLoop.SetThree.Num.FinStep

end
