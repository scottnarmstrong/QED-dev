/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.RowsA1.G1.L111020200
public import QED.FourLoop.SetThree.Num.RowsA1.G1.L111020300
public import QED.FourLoop.SetThree.Num.RowsA1.G1.L121020200
public import QED.FourLoop.SetThree.Num.RowsA1.G1.L121020300
public import QED.FourLoop.SetThree.Num.RowsA1.G1.L131020200
public import QED.FourLoop.SetThree.Num.RowsA1.G2.L001210100
public import QED.FourLoop.SetThree.Num.RowsA1.G2.L001220200
public import QED.FourLoop.SetThree.Num.RowsA1.G2.L011120200
public import QED.FourLoop.SetThree.Num.RowsA1.G2.L011120300
public import QED.FourLoop.SetThree.Num.RowsA1.G2.L012110100
public import QED.FourLoop.SetThree.Num.RowsA1.G2.L021120200
public import QED.FourLoop.SetThree.Num.RowsA1.G2.L021120300
public import QED.FourLoop.SetThree.Num.RowsA1.G2.L111110200
public import QED.FourLoop.SetThree.Num.RowsA1.G2.L121110200
public import QED.FourLoop.SetThree.Num.RowsA1.G3.L010120120
public import QED.FourLoop.SetThree.Num.RowsA1.G3.L010121120
public import QED.FourLoop.SetThree.Num.RowsA1.G3.L020120120
public import QED.FourLoop.SetThree.Num.RowsA1.G3.L020121120
public import QED.FourLoop.SetThree.Num.RowsA1.G4.L101110210
public import QED.FourLoop.SetThree.Num.RowsA1.G4.L131110110
public import QED.FourLoop.SetThree.Num.RowsA1.G4.L211110110
public import QED.FourLoop.SetThree.Num.RowTable.Basic

/-!
# The rows of `f3a` with the massive photon 1

Generated file. Each label with a certificate gives a `Row`: the label minus its combination of
masters has the stated order in `d - 4`, outside the points of `badSet`.
-/

@[expose] public section

namespace QED.FourLoop.SetThree.Num

/-- The row of the label `[0, 0, 1, 2, 1, 0, 1, 0, 0]`. -/
noncomputable def rowOf_a1_001210100 : Row :=
  .ofLabel 96224118630 (rightComb RowsA1.G2.L001210100.box RowsA1.G2.L001210100.q
    (powSign [0, 0, 1, 2, 1, 0, 1, 0, 0]) 1 RowsA1.G2.L001210100.masters) 4

theorem row_a1_001210100 : rowOf_a1_001210100.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet])
    RowsA1.G2.L001210100.row

/-- The row of the label `[0, 0, 1, 2, 2, 0, 2, 0, 0]`. -/
noncomputable def rowOf_a1_001220200 : Row :=
  .ofLabel 96240961382 (rightComb RowsA1.G2.L001220200.box RowsA1.G2.L001220200.q
    (powSign [0, 0, 1, 2, 2, 0, 2, 0, 0]) 1 RowsA1.G2.L001220200.masters) 3

theorem row_a1_001220200 : rowOf_a1_001220200.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet])
    RowsA1.G2.L001220200.row

/-- The row of the label `[0, 1, 0, 1, 2, 0, 1, 2, 0]`. -/
noncomputable def rowOf_a1_010120120 : Row :=
  .ofLabel 96761050742 (rightComb RowsA1.G3.L010120120.box RowsA1.G3.L010120120.q
    (powSign [0, 1, 0, 1, 2, 0, 1, 2, 0]) 1 RowsA1.G3.L010120120.masters) 3

theorem row_a1_010120120 : rowOf_a1_010120120.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet])
    RowsA1.G3.L010120120.row

/-- The row of the label `[0, 1, 0, 1, 2, 1, 1, 2, 0]`. -/
noncomputable def rowOf_a1_010121120 : Row :=
  .ofLabel 96762099318 (rightComb RowsA1.G3.L010121120.box RowsA1.G3.L010121120.q
    (powSign [0, 1, 0, 1, 2, 1, 1, 2, 0]) 1 RowsA1.G3.L010121120.masters) 3

theorem row_a1_010121120 : rowOf_a1_010121120.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet])
    RowsA1.G3.L010121120.row

/-- The row of the label `[0, 1, 1, 1, 2, 0, 2, 0, 0]`. -/
noncomputable def rowOf_a1_011120200 : Row :=
  .ofLabel 96240957302 (rightComb RowsA1.G2.L011120200.box RowsA1.G2.L011120200.q
    (powSign [0, 1, 1, 1, 2, 0, 2, 0, 0]) 1 RowsA1.G2.L011120200.masters) 3

theorem row_a1_011120200 : rowOf_a1_011120200.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet])
    RowsA1.G2.L011120200.row

/-- The row of the label `[0, 1, 1, 1, 2, 0, 3, 0, 0]`. -/
noncomputable def rowOf_a1_011120300 : Row :=
  .ofLabel 96257734518 (rightComb RowsA1.G2.L011120300.box RowsA1.G2.L011120300.q
    (powSign [0, 1, 1, 1, 2, 0, 3, 0, 0]) 1 RowsA1.G2.L011120300.masters) 3

theorem row_a1_011120300 : rowOf_a1_011120300.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet])
    RowsA1.G2.L011120300.row

/-- The row of the label `[0, 1, 2, 1, 1, 0, 1, 0, 0]`. -/
noncomputable def rowOf_a1_012110100 : Row :=
  .ofLabel 96224114806 (rightComb RowsA1.G2.L012110100.box RowsA1.G2.L012110100.q
    (powSign [0, 1, 2, 1, 1, 0, 1, 0, 0]) 1 RowsA1.G2.L012110100.masters) 2

theorem row_a1_012110100 : rowOf_a1_012110100.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet])
    RowsA1.G2.L012110100.row

/-- The row of the label `[0, 2, 0, 1, 2, 0, 1, 2, 0]`. -/
noncomputable def rowOf_a1_020120120 : Row :=
  .ofLabel 96761050758 (rightComb RowsA1.G3.L020120120.box RowsA1.G3.L020120120.q
    (powSign [0, 2, 0, 1, 2, 0, 1, 2, 0]) 1 RowsA1.G3.L020120120.masters) 3

theorem row_a1_020120120 : rowOf_a1_020120120.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet])
    RowsA1.G3.L020120120.row

/-- The row of the label `[0, 2, 0, 1, 2, 1, 1, 2, 0]`. -/
noncomputable def rowOf_a1_020121120 : Row :=
  .ofLabel 96762099334 (rightComb RowsA1.G3.L020121120.box RowsA1.G3.L020121120.q
    (powSign [0, 2, 0, 1, 2, 1, 1, 2, 0]) 1 RowsA1.G3.L020121120.masters) 3

theorem row_a1_020121120 : rowOf_a1_020121120.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet])
    RowsA1.G3.L020121120.row

/-- The row of the label `[0, 2, 1, 1, 2, 0, 2, 0, 0]`. -/
noncomputable def rowOf_a1_021120200 : Row :=
  .ofLabel 96240957318 (rightComb RowsA1.G2.L021120200.box RowsA1.G2.L021120200.q
    (powSign [0, 2, 1, 1, 2, 0, 2, 0, 0]) 1 RowsA1.G2.L021120200.masters) 3

theorem row_a1_021120200 : rowOf_a1_021120200.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet])
    RowsA1.G2.L021120200.row

/-- The row of the label `[0, 2, 1, 1, 2, 0, 3, 0, 0]`. -/
noncomputable def rowOf_a1_021120300 : Row :=
  .ofLabel 96257734534 (rightComb RowsA1.G2.L021120300.box RowsA1.G2.L021120300.q
    (powSign [0, 2, 1, 1, 2, 0, 3, 0, 0]) 1 RowsA1.G2.L021120300.masters) 3

theorem row_a1_021120300 : rowOf_a1_021120300.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet])
    RowsA1.G2.L021120300.row

/-- The row of the label `[1, 0, 1, 1, 1, 0, 2, 1, 0]`. -/
noncomputable def rowOf_a1_101110210 : Row :=
  .ofLabel 96509327207 (rightComb RowsA1.G4.L101110210.box RowsA1.G4.L101110210.q
    (powSign [1, 0, 1, 1, 1, 0, 2, 1, 0]) 1 RowsA1.G4.L101110210.masters) 2

theorem row_a1_101110210 : rowOf_a1_101110210.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet])
    RowsA1.G4.L101110210.row

/-- The row of the label `[1, 1, 1, 0, 2, 0, 2, 0, 0]`. -/
noncomputable def rowOf_a1_111020200 : Row :=
  .ofLabel 96240953207 (rightComb RowsA1.G1.L111020200.box RowsA1.G1.L111020200.q
    (powSign [1, 1, 1, 0, 2, 0, 2, 0, 0]) 1 RowsA1.G1.L111020200.masters) 3

theorem row_a1_111020200 : rowOf_a1_111020200.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet, Finset.insert_subset_iff])
    RowsA1.G1.L111020200.row

/-- The row of the label `[1, 1, 1, 0, 2, 0, 3, 0, 0]`. -/
noncomputable def rowOf_a1_111020300 : Row :=
  .ofLabel 96257730423 (rightComb RowsA1.G1.L111020300.box RowsA1.G1.L111020300.q
    (powSign [1, 1, 1, 0, 2, 0, 3, 0, 0]) 1 RowsA1.G1.L111020300.masters) 3

theorem row_a1_111020300 : rowOf_a1_111020300.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet, Finset.insert_subset_iff])
    RowsA1.G1.L111020300.row

/-- The row of the label `[1, 1, 1, 1, 1, 0, 2, 0, 0]`. -/
noncomputable def rowOf_a1_111110200 : Row :=
  .ofLabel 96240891767 (rightComb RowsA1.G2.L111110200.box RowsA1.G2.L111110200.q
    (powSign [1, 1, 1, 1, 1, 0, 2, 0, 0]) 1 RowsA1.G2.L111110200.masters) 2

theorem row_a1_111110200 : rowOf_a1_111110200.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet, Finset.insert_subset_iff])
    RowsA1.G2.L111110200.row

/-- The row of the label `[1, 2, 1, 0, 2, 0, 2, 0, 0]`. -/
noncomputable def rowOf_a1_121020200 : Row :=
  .ofLabel 96240953223 (rightComb RowsA1.G1.L121020200.box RowsA1.G1.L121020200.q
    (powSign [1, 2, 1, 0, 2, 0, 2, 0, 0]) 1 RowsA1.G1.L121020200.masters) 3

theorem row_a1_121020200 : rowOf_a1_121020200.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet, Finset.insert_subset_iff])
    RowsA1.G1.L121020200.row

/-- The row of the label `[1, 2, 1, 0, 2, 0, 3, 0, 0]`. -/
noncomputable def rowOf_a1_121020300 : Row :=
  .ofLabel 96257730439 (rightComb RowsA1.G1.L121020300.box RowsA1.G1.L121020300.q
    (powSign [1, 2, 1, 0, 2, 0, 3, 0, 0]) 1 RowsA1.G1.L121020300.masters) 3

theorem row_a1_121020300 : rowOf_a1_121020300.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet, Finset.insert_subset_iff])
    RowsA1.G1.L121020300.row

/-- The row of the label `[1, 2, 1, 1, 1, 0, 2, 0, 0]`. -/
noncomputable def rowOf_a1_121110200 : Row :=
  .ofLabel 96240891783 (rightComb RowsA1.G2.L121110200.box RowsA1.G2.L121110200.q
    (powSign [1, 2, 1, 1, 1, 0, 2, 0, 0]) 1 RowsA1.G2.L121110200.masters) 2

theorem row_a1_121110200 : rowOf_a1_121110200.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet, Finset.insert_subset_iff])
    RowsA1.G2.L121110200.row

/-- The row of the label `[1, 3, 1, 0, 2, 0, 2, 0, 0]`. -/
noncomputable def rowOf_a1_131020200 : Row :=
  .ofLabel 96240953239 (rightComb RowsA1.G1.L131020200.box RowsA1.G1.L131020200.q
    (powSign [1, 3, 1, 0, 2, 0, 2, 0, 0]) 1 RowsA1.G1.L131020200.masters) 3

theorem row_a1_131020200 : rowOf_a1_131020200.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet, Finset.insert_subset_iff])
    RowsA1.G1.L131020200.row

/-- The row of the label `[1, 3, 1, 1, 1, 0, 1, 1, 0]`. -/
noncomputable def rowOf_a1_131110110 : Row :=
  .ofLabel 96492550039 (rightComb RowsA1.G4.L131110110.box RowsA1.G4.L131110110.q
    (powSign [1, 3, 1, 1, 1, 0, 1, 1, 0]) 1 RowsA1.G4.L131110110.masters) 2

theorem row_a1_131110110 : rowOf_a1_131110110.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet, Finset.insert_subset_iff])
    RowsA1.G4.L131110110.row

/-- The row of the label `[2, 1, 1, 1, 1, 0, 1, 1, 0]`. -/
noncomputable def rowOf_a1_211110110 : Row :=
  .ofLabel 96492550008 (rightComb RowsA1.G4.L211110110.box RowsA1.G4.L211110110.q
    (powSign [2, 1, 1, 1, 1, 0, 1, 1, 0]) 1 RowsA1.G4.L211110110.masters) 2

theorem row_a1_211110110 : rowOf_a1_211110110.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet, Finset.insert_subset_iff])
    RowsA1.G4.L211110110.row

/-- The rows of this pair. -/
noncomputable def rowsA1 : List Row := [
  rowOf_a1_001210100,
  rowOf_a1_001220200,
  rowOf_a1_010120120,
  rowOf_a1_010121120,
  rowOf_a1_011120200,
  rowOf_a1_011120300,
  rowOf_a1_012110100,
  rowOf_a1_020120120,
  rowOf_a1_020121120,
  rowOf_a1_021120200,
  rowOf_a1_021120300,
  rowOf_a1_101110210,
  rowOf_a1_111020200,
  rowOf_a1_111020300,
  rowOf_a1_111110200,
  rowOf_a1_121020200,
  rowOf_a1_121020300,
  rowOf_a1_121110200,
  rowOf_a1_131020200,
  rowOf_a1_131110110,
  rowOf_a1_211110110]

theorem rowsA1_holds : ∀ r ∈ rowsA1, r.Holds prob badSet :=
  List.forall_iff_forall_mem.1 ⟨
    row_a1_001210100,
    row_a1_001220200,
    row_a1_010120120,
    row_a1_010121120,
    row_a1_011120200,
    row_a1_011120300,
    row_a1_012110100,
    row_a1_020120120,
    row_a1_020121120,
    row_a1_021120200,
    row_a1_021120300,
    row_a1_101110210,
    row_a1_111020200,
    row_a1_111020300,
    row_a1_111110200,
    row_a1_121020200,
    row_a1_121020300,
    row_a1_121110200,
    row_a1_131020200,
    row_a1_131110110,
    row_a1_211110110⟩

end QED.FourLoop.SetThree.Num
