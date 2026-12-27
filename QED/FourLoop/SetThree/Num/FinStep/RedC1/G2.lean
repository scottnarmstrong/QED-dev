/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.FinStep.Cert

/-!
# Reductions of masters from the certificates of the sector `7`, group 2

Generated file. For a master, or the derivative of a master, that is a multiple of a label with a
certificate, the kernel checks that the certificate and the reductions `lev` of its masters give the
combination `red` or `slope` of the integrals `cols`.
-/

@[expose] public section

namespace QED.FourLoop.SetThree.Num.FinStep

theorem certSlope89 : certOk lev 120 37 8 384 [3, 2, 0, 0, 3, 1] RowsC1.G2.L130111020.box
    RowsC1.G2.L130111020.q 0 (2 * powSign [1, 3, 0, 1, 1, 1, 0, 2, 0]) 7
    RowsC1.G2.L130111020.masters 2 slope89 = true := by
  decide +kernel

/-- The reduction of the derivative of the master 89, `2` times the label `[1, 3, 0, 1, 1, 1, 0,
2, 0]` of the sector `7`. -/
theorem slopeHolds_89 (hL : LevHolds) : SlopeHolds 89 :=
  slopeHolds_of (a := 89) (c := 2) (e := 2) rfl (by decide +kernel) (by norm_num)
    (by decide +kernel)
    (bigO_label (w := 2) certSlope89 RowsC1.G2.L130111020.row
      (by simp [badSet, Finset.insert_subset_iff]) (by norm_num) hL
      RowsC1.G2.L130111020.q_low RowsC1.G2.L130111020.q_ne)

end QED.FourLoop.SetThree.Num.FinStep

end
