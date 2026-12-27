/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.RowsC1.G1.L111102010
public import QED.FourLoop.SetThree.Num.RowsC1.G1.L121102010
public import QED.FourLoop.SetThree.Num.RowsC1.G1.L131101010
public import QED.FourLoop.SetThree.Num.RowsC1.G2.L110111010
public import QED.FourLoop.SetThree.Num.RowsC1.G2.L130111020
public import QED.FourLoop.SetThree.Num.RowsC1.G2.L210111010
public import QED.FourLoop.SetThree.Num.RowsC1.G3.L111011200
public import QED.FourLoop.SetThree.Num.RowsC1.G3.L111012100
public import QED.FourLoop.SetThree.Num.RowsC1.G3.L111012200
public import QED.FourLoop.SetThree.Num.RowsC1.G3.L121011200
public import QED.FourLoop.SetThree.Num.RowsC1.G3.L121012100
public import QED.FourLoop.SetThree.Num.RowsC1.G3.L121012200
public import QED.FourLoop.SetThree.Num.RowsC1.G3.L131011100
public import QED.FourLoop.SetThree.Num.RowsC1.G4.L010111120
public import QED.FourLoop.SetThree.Num.RowsC1.G4.L010112110
public import QED.FourLoop.SetThree.Num.RowsC1.G4.L020111120
public import QED.FourLoop.SetThree.Num.RowsC1.G4.L020112110
public import QED.FourLoop.SetThree.Num.RowsC1.G5.L111111210
public import QED.FourLoop.SetThree.Num.RowsC1.G5.L121111210
public import QED.FourLoop.SetThree.Num.RowsC1.G5.L131111110
public import QED.FourLoop.SetThree.Num.RowTable.Basic

/-!
# The rows of `f3c` with the massive photon 1

Generated file. Each label with a certificate gives a `Row`: the label minus its combination of
masters has the stated order in `d - 4`, outside the points of `badSet`.
-/

@[expose] public section

namespace QED.FourLoop.SetThree.Num

/-- The row of the label `[0, 1, 0, 1, 1, 1, 1, 2, 0]`. -/
noncomputable def rowOf_c1_010111120 : Row :=
  .ofLabel 509078894198 (rightComb RowsC1.G4.L010111120.box RowsC1.G4.L010111120.q
    (powSign [0, 1, 0, 1, 1, 1, 1, 2, 0]) 7 RowsC1.G4.L010111120.masters) 2

theorem row_c1_010111120 : rowOf_c1_010111120.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet, Finset.insert_subset_iff])
    RowsC1.G4.L010111120.row

/-- The row of the label `[0, 1, 0, 1, 1, 2, 1, 1, 0]`. -/
noncomputable def rowOf_c1_010112110 : Row :=
  .ofLabel 508811507318 (rightComb RowsC1.G4.L010112110.box RowsC1.G4.L010112110.q
    (powSign [0, 1, 0, 1, 1, 2, 1, 1, 0]) 7 RowsC1.G4.L010112110.masters) 2

theorem row_c1_010112110 : rowOf_c1_010112110.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet, Finset.insert_subset_iff])
    RowsC1.G4.L010112110.row

/-- The row of the label `[0, 2, 0, 1, 1, 1, 1, 2, 0]`. -/
noncomputable def rowOf_c1_020111120 : Row :=
  .ofLabel 509078894214 (rightComb RowsC1.G4.L020111120.box RowsC1.G4.L020111120.q
    (powSign [0, 2, 0, 1, 1, 1, 1, 2, 0]) 7 RowsC1.G4.L020111120.masters) 2

theorem row_c1_020111120 : rowOf_c1_020111120.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet, Finset.insert_subset_iff])
    RowsC1.G4.L020111120.row

/-- The row of the label `[0, 2, 0, 1, 1, 2, 1, 1, 0]`. -/
noncomputable def rowOf_c1_020112110 : Row :=
  .ofLabel 508811507334 (rightComb RowsC1.G4.L020112110.box RowsC1.G4.L020112110.q
    (powSign [0, 2, 0, 1, 1, 2, 1, 1, 0]) 7 RowsC1.G4.L020112110.masters) 2

theorem row_c1_020112110 : rowOf_c1_020112110.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet, Finset.insert_subset_iff])
    RowsC1.G4.L020112110.row

/-- The row of the label `[1, 1, 0, 1, 1, 1, 0, 1, 0]`. -/
noncomputable def rowOf_c1_110111010 : Row :=
  .ofLabel 508793681527 (rightComb RowsC1.G2.L110111010.box RowsC1.G2.L110111010.q
    (powSign [1, 1, 0, 1, 1, 1, 0, 1, 0]) 7 RowsC1.G2.L110111010.masters) 2

theorem row_c1_110111010 : rowOf_c1_110111010.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet, Finset.insert_subset_iff])
    RowsC1.G2.L110111010.row

/-- The row of the label `[1, 1, 1, 0, 1, 1, 2, 0, 0]`. -/
noncomputable def rowOf_c1_111011200 : Row :=
  .ofLabel 508558796663 (rightComb RowsC1.G3.L111011200.box RowsC1.G3.L111011200.q
    (powSign [1, 1, 1, 0, 1, 1, 2, 0, 0]) 7 RowsC1.G3.L111011200.masters) 3

theorem row_c1_111011200 : rowOf_c1_111011200.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet])
    RowsC1.G3.L111011200.row

/-- The row of the label `[1, 1, 1, 0, 1, 2, 1, 0, 0]`. -/
noncomputable def rowOf_c1_111012100 : Row :=
  .ofLabel 508543068023 (rightComb RowsC1.G3.L111012100.box RowsC1.G3.L111012100.q
    (powSign [1, 1, 1, 0, 1, 2, 1, 0, 0]) 7 RowsC1.G3.L111012100.masters) 3

theorem row_c1_111012100 : rowOf_c1_111012100.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet, Finset.insert_subset_iff])
    RowsC1.G3.L111012100.row

/-- The row of the label `[1, 1, 1, 0, 1, 2, 2, 0, 0]`. -/
noncomputable def rowOf_c1_111012200 : Row :=
  .ofLabel 508559845239 (rightComb RowsC1.G3.L111012200.box RowsC1.G3.L111012200.q
    (powSign [1, 1, 1, 0, 1, 2, 2, 0, 0]) 7 RowsC1.G3.L111012200.masters) 2

theorem row_c1_111012200 : rowOf_c1_111012200.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet, Finset.insert_subset_iff])
    RowsC1.G3.L111012200.row

/-- The row of the label `[1, 1, 1, 1, 0, 2, 0, 1, 0]`. -/
noncomputable def rowOf_c1_111102010 : Row :=
  .ofLabel 508794664823 (rightComb RowsC1.G1.L111102010.box RowsC1.G1.L111102010.q
    (powSign [1, 1, 1, 1, 0, 2, 0, 1, 0]) 7 RowsC1.G1.L111102010.masters) 2

theorem row_c1_111102010 : rowOf_c1_111102010.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet, Finset.insert_subset_iff])
    RowsC1.G1.L111102010.row

/-- The row of the label `[1, 1, 1, 1, 1, 1, 2, 1, 0]`. -/
noncomputable def rowOf_c1_111111210 : Row :=
  .ofLabel 508827236215 (rightComb RowsC1.G5.L111111210.box RowsC1.G5.L111111210.q
    (powSign [1, 1, 1, 1, 1, 1, 2, 1, 0]) 7 RowsC1.G5.L111111210.masters) 1

theorem row_c1_111111210 : rowOf_c1_111111210.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet, Finset.insert_subset_iff])
    RowsC1.G5.L111111210.row

/-- The row of the label `[1, 2, 1, 0, 1, 1, 2, 0, 0]`. -/
noncomputable def rowOf_c1_121011200 : Row :=
  .ofLabel 508558796679 (rightComb RowsC1.G3.L121011200.box RowsC1.G3.L121011200.q
    (powSign [1, 2, 1, 0, 1, 1, 2, 0, 0]) 7 RowsC1.G3.L121011200.masters) 3

theorem row_c1_121011200 : rowOf_c1_121011200.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet, Finset.insert_subset_iff])
    RowsC1.G3.L121011200.row

/-- The row of the label `[1, 2, 1, 0, 1, 2, 1, 0, 0]`. -/
noncomputable def rowOf_c1_121012100 : Row :=
  .ofLabel 508543068039 (rightComb RowsC1.G3.L121012100.box RowsC1.G3.L121012100.q
    (powSign [1, 2, 1, 0, 1, 2, 1, 0, 0]) 7 RowsC1.G3.L121012100.masters) 3

theorem row_c1_121012100 : rowOf_c1_121012100.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet, Finset.insert_subset_iff])
    RowsC1.G3.L121012100.row

/-- The row of the label `[1, 2, 1, 0, 1, 2, 2, 0, 0]`. -/
noncomputable def rowOf_c1_121012200 : Row :=
  .ofLabel 508559845255 (rightComb RowsC1.G3.L121012200.box RowsC1.G3.L121012200.q
    (powSign [1, 2, 1, 0, 1, 2, 2, 0, 0]) 7 RowsC1.G3.L121012200.masters) 1

theorem row_c1_121012200 : rowOf_c1_121012200.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet, Finset.insert_subset_iff])
    RowsC1.G3.L121012200.row

/-- The row of the label `[1, 2, 1, 1, 0, 2, 0, 1, 0]`. -/
noncomputable def rowOf_c1_121102010 : Row :=
  .ofLabel 508794664839 (rightComb RowsC1.G1.L121102010.box RowsC1.G1.L121102010.q
    (powSign [1, 2, 1, 1, 0, 2, 0, 1, 0]) 7 RowsC1.G1.L121102010.masters) 2

theorem row_c1_121102010 : rowOf_c1_121102010.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet, Finset.insert_subset_iff])
    RowsC1.G1.L121102010.row

/-- The row of the label `[1, 2, 1, 1, 1, 1, 2, 1, 0]`. -/
noncomputable def rowOf_c1_121111210 : Row :=
  .ofLabel 508827236231 (rightComb RowsC1.G5.L121111210.box RowsC1.G5.L121111210.q
    (powSign [1, 2, 1, 1, 1, 1, 2, 1, 0]) 7 RowsC1.G5.L121111210.masters) 1

theorem row_c1_121111210 : rowOf_c1_121111210.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet, Finset.insert_subset_iff])
    RowsC1.G5.L121111210.row

/-- The row of the label `[1, 3, 0, 1, 1, 1, 0, 2, 0]`. -/
noncomputable def rowOf_c1_130111020 : Row :=
  .ofLabel 509062117015 (rightComb RowsC1.G2.L130111020.box RowsC1.G2.L130111020.q
    (powSign [1, 3, 0, 1, 1, 1, 0, 2, 0]) 7 RowsC1.G2.L130111020.masters) 2

theorem row_c1_130111020 : rowOf_c1_130111020.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet, Finset.insert_subset_iff])
    RowsC1.G2.L130111020.row

/-- The row of the label `[1, 3, 1, 0, 1, 1, 1, 0, 0]`. -/
noncomputable def rowOf_c1_131011100 : Row :=
  .ofLabel 508542019479 (rightComb RowsC1.G3.L131011100.box RowsC1.G3.L131011100.q
    (powSign [1, 3, 1, 0, 1, 1, 1, 0, 0]) 7 RowsC1.G3.L131011100.masters) 2

theorem row_c1_131011100 : rowOf_c1_131011100.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet, Finset.insert_subset_iff])
    RowsC1.G3.L131011100.row

/-- The row of the label `[1, 3, 1, 1, 0, 1, 0, 1, 0]`. -/
noncomputable def rowOf_c1_131101010 : Row :=
  .ofLabel 508793616279 (rightComb RowsC1.G1.L131101010.box RowsC1.G1.L131101010.q
    (powSign [1, 3, 1, 1, 0, 1, 0, 1, 0]) 7 RowsC1.G1.L131101010.masters) 2

theorem row_c1_131101010 : rowOf_c1_131101010.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet, Finset.insert_subset_iff])
    RowsC1.G1.L131101010.row

/-- The row of the label `[1, 3, 1, 1, 1, 1, 1, 1, 0]`. -/
noncomputable def rowOf_c1_131111110 : Row :=
  .ofLabel 508810459031 (rightComb RowsC1.G5.L131111110.box RowsC1.G5.L131111110.q
    (powSign [1, 3, 1, 1, 1, 1, 1, 1, 0]) 7 RowsC1.G5.L131111110.masters) 2

theorem row_c1_131111110 : rowOf_c1_131111110.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet, Finset.insert_subset_iff])
    RowsC1.G5.L131111110.row

/-- The row of the label `[2, 1, 0, 1, 1, 1, 0, 1, 0]`. -/
noncomputable def rowOf_c1_210111010 : Row :=
  .ofLabel 508793681528 (rightComb RowsC1.G2.L210111010.box RowsC1.G2.L210111010.q
    (powSign [2, 1, 0, 1, 1, 1, 0, 1, 0]) 7 RowsC1.G2.L210111010.masters) 2

theorem row_c1_210111010 : rowOf_c1_210111010.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet, Finset.insert_subset_iff])
    RowsC1.G2.L210111010.row

/-- The rows of this pair. -/
noncomputable def rowsC1 : List Row := [
  rowOf_c1_010111120,
  rowOf_c1_010112110,
  rowOf_c1_020111120,
  rowOf_c1_020112110,
  rowOf_c1_110111010,
  rowOf_c1_111011200,
  rowOf_c1_111012100,
  rowOf_c1_111012200,
  rowOf_c1_111102010,
  rowOf_c1_111111210,
  rowOf_c1_121011200,
  rowOf_c1_121012100,
  rowOf_c1_121012200,
  rowOf_c1_121102010,
  rowOf_c1_121111210,
  rowOf_c1_130111020,
  rowOf_c1_131011100,
  rowOf_c1_131101010,
  rowOf_c1_131111110,
  rowOf_c1_210111010]

theorem rowsC1_holds : ∀ r ∈ rowsC1, r.Holds prob badSet :=
  List.forall_iff_forall_mem.1 ⟨
    row_c1_010111120,
    row_c1_010112110,
    row_c1_020111120,
    row_c1_020112110,
    row_c1_110111010,
    row_c1_111011200,
    row_c1_111012100,
    row_c1_111012200,
    row_c1_111102010,
    row_c1_111111210,
    row_c1_121011200,
    row_c1_121012100,
    row_c1_121012200,
    row_c1_121102010,
    row_c1_121111210,
    row_c1_130111020,
    row_c1_131011100,
    row_c1_131101010,
    row_c1_131111110,
    row_c1_210111010⟩

end QED.FourLoop.SetThree.Num
