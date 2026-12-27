/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.RowsC0.G1.L210011020
public import QED.FourLoop.SetThree.Num.RowsC0.G1.L210011030
public import QED.FourLoop.SetThree.Num.RowsC0.G1.L310011020
public import QED.FourLoop.SetThree.Num.RowsC0.G1.L310011030
public import QED.FourLoop.SetThree.Num.RowsC0.G2.L110111020
public import QED.FourLoop.SetThree.Num.RowsC0.G2.L210111020
public import QED.FourLoop.SetThree.Num.RowsC0.G3.L111011200
public import QED.FourLoop.SetThree.Num.RowsC0.G3.L111012100
public import QED.FourLoop.SetThree.Num.RowsC0.G3.L111021100
public import QED.FourLoop.SetThree.Num.RowsC0.G3.L211011200
public import QED.FourLoop.SetThree.Num.RowsC0.G3.L211012100
public import QED.FourLoop.SetThree.Num.RowsC0.G3.L211021100
public import QED.FourLoop.SetThree.Num.RowsC0.G4.L011102110
public import QED.FourLoop.SetThree.Num.RowsC0.G4.L011102210
public import QED.FourLoop.SetThree.Num.RowsC0.G4.L011103110
public import QED.FourLoop.SetThree.Num.RowsC0.G5.L111101210
public import QED.FourLoop.SetThree.Num.RowsC0.G5.L111102010
public import QED.FourLoop.SetThree.Num.RowsC0.G5.L111102110
public import QED.FourLoop.SetThree.Num.RowsC0.G5.L211101210
public import QED.FourLoop.SetThree.Num.RowsC0.G5.L211102010
public import QED.FourLoop.SetThree.Num.RowsC0.G5.L211102110
public import QED.FourLoop.SetThree.Num.RowsC0.G5.L311101110
public import QED.FourLoop.SetThree.Num.RowsC0.G5.L311101210
public import QED.FourLoop.SetThree.Num.RowsC0.G6.L110011120
public import QED.FourLoop.SetThree.Num.RowsC0.G6.L110011210
public import QED.FourLoop.SetThree.Num.RowsC0.G6.L210011120
public import QED.FourLoop.SetThree.Num.RowsC0.G6.L210011210
public import QED.FourLoop.SetThree.Num.RowsC0.G6.L210021110
public import QED.FourLoop.SetThree.Num.RowsC0.G7.L011111200
public import QED.FourLoop.SetThree.Num.RowsC0.G7.L011112100
public import QED.FourLoop.SetThree.Num.RowsC0.G7.L111111200
public import QED.FourLoop.SetThree.Num.RowsC0.G7.L111112100
public import QED.FourLoop.SetThree.Num.RowsC0.G7.L111121100
public import QED.FourLoop.SetThree.Num.RowsC0.G7.L111211100
public import QED.FourLoop.SetThree.Num.RowsC0.G7.L211111200
public import QED.FourLoop.SetThree.Num.RowsC0.G7.L211112100
public import QED.FourLoop.SetThree.Num.RowsC0.G7.L211121100
public import QED.FourLoop.SetThree.Num.RowsC0.G7.L211211100
public import QED.FourLoop.SetThree.Num.RowsC0.G7.L311111100
public import QED.FourLoop.SetThree.Num.RowsC0.G8.L111111210
public import QED.FourLoop.SetThree.Num.RowsC0.G8.L111112110
public import QED.FourLoop.SetThree.Num.RowsC0.G8.L211111210
public import QED.FourLoop.SetThree.Num.RowsC0.G8.L211112110
public import QED.FourLoop.SetThree.Num.RowsC0.G8.L311111110
public import QED.FourLoop.SetThree.Num.RowTable.Basic

/-!
# The rows of `f3c` with the massive photon 0

Generated file. Each label with a certificate gives a `Row`: the label minus its combination of
masters has the stated order in `d - 4`, outside the points of `badSet`.
-/

@[expose] public section

namespace QED.FourLoop.SetThree.Num

/-- The row of the label `[0, 1, 1, 1, 0, 2, 1, 1, 0]`. -/
noncomputable def rowOf_c0_011102110 : Row :=
  .ofLabel 440091965302 (rightComb RowsC0.G4.L011102110.box RowsC0.G4.L011102110.q
    (powSign [0, 1, 1, 1, 0, 2, 1, 1, 0]) 6 RowsC0.G4.L011102110.masters) 2

theorem row_c0_011102110 : rowOf_c0_011102110.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet, Finset.insert_subset_iff])
    RowsC0.G4.L011102110.row

/-- The row of the label `[0, 1, 1, 1, 0, 2, 2, 1, 0]`. -/
noncomputable def rowOf_c0_011102210 : Row :=
  .ofLabel 440108742518 (rightComb RowsC0.G4.L011102210.box RowsC0.G4.L011102210.q
    (powSign [0, 1, 1, 1, 0, 2, 2, 1, 0]) 6 RowsC0.G4.L011102210.masters) 2

theorem row_c0_011102210 : rowOf_c0_011102210.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet, Finset.insert_subset_iff])
    RowsC0.G4.L011102210.row

/-- The row of the label `[0, 1, 1, 1, 0, 3, 1, 1, 0]`. -/
noncomputable def rowOf_c0_011103110 : Row :=
  .ofLabel 440093013878 (rightComb RowsC0.G4.L011103110.box RowsC0.G4.L011103110.q
    (powSign [0, 1, 1, 1, 0, 3, 1, 1, 0]) 6 RowsC0.G4.L011103110.masters) 2

theorem row_c0_011103110 : rowOf_c0_011103110.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet, Finset.insert_subset_iff])
    RowsC0.G4.L011103110.row

/-- The row of the label `[0, 1, 1, 1, 1, 1, 2, 0, 0]`. -/
noncomputable def rowOf_c0_011111200 : Row :=
  .ofLabel 439839324022 (rightComb RowsC0.G7.L011111200.box RowsC0.G7.L011111200.q
    (powSign [0, 1, 1, 1, 1, 1, 2, 0, 0]) 6 RowsC0.G7.L011111200.masters) 2

theorem row_c0_011111200 : rowOf_c0_011111200.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet, Finset.insert_subset_iff])
    RowsC0.G7.L011111200.row

/-- The row of the label `[0, 1, 1, 1, 1, 2, 1, 0, 0]`. -/
noncomputable def rowOf_c0_011112100 : Row :=
  .ofLabel 439823595382 (rightComb RowsC0.G7.L011112100.box RowsC0.G7.L011112100.q
    (powSign [0, 1, 1, 1, 1, 2, 1, 0, 0]) 6 RowsC0.G7.L011112100.masters) 2

theorem row_c0_011112100 : rowOf_c0_011112100.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet, Finset.insert_subset_iff])
    RowsC0.G7.L011112100.row

/-- The row of the label `[1, 1, 0, 0, 1, 1, 1, 2, 0]`. -/
noncomputable def rowOf_c0_110011120 : Row :=
  .ofLabel 440359413367 (rightComb RowsC0.G6.L110011120.box RowsC0.G6.L110011120.q
    (powSign [1, 1, 0, 0, 1, 1, 1, 2, 0]) 6 RowsC0.G6.L110011120.masters) 3

theorem row_c0_110011120 : rowOf_c0_110011120.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet, Finset.insert_subset_iff])
    RowsC0.G6.L110011120.row

/-- The row of the label `[1, 1, 0, 0, 1, 1, 2, 1, 0]`. -/
noncomputable def rowOf_c0_110011210 : Row :=
  .ofLabel 440107755127 (rightComb RowsC0.G6.L110011210.box RowsC0.G6.L110011210.q
    (powSign [1, 1, 0, 0, 1, 1, 2, 1, 0]) 6 RowsC0.G6.L110011210.masters) 3

theorem row_c0_110011210 : rowOf_c0_110011210.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet, Finset.insert_subset_iff])
    RowsC0.G6.L110011210.row

/-- The row of the label `[1, 1, 0, 1, 1, 1, 0, 2, 0]`. -/
noncomputable def rowOf_c0_110111020 : Row :=
  .ofLabel 440342640247 (rightComb RowsC0.G2.L110111020.box RowsC0.G2.L110111020.q
    (powSign [1, 1, 0, 1, 1, 1, 0, 2, 0]) 6 RowsC0.G2.L110111020.masters) 2

theorem row_c0_110111020 : rowOf_c0_110111020.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet, Finset.insert_subset_iff])
    RowsC0.G2.L110111020.row

/-- The row of the label `[1, 1, 1, 0, 1, 1, 2, 0, 0]`. -/
noncomputable def rowOf_c0_111011200 : Row :=
  .ofLabel 439839319927 (rightComb RowsC0.G3.L111011200.box RowsC0.G3.L111011200.q
    (powSign [1, 1, 1, 0, 1, 1, 2, 0, 0]) 6 RowsC0.G3.L111011200.masters) 3

theorem row_c0_111011200 : rowOf_c0_111011200.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet, Finset.insert_subset_iff])
    RowsC0.G3.L111011200.row

/-- The row of the label `[1, 1, 1, 0, 1, 2, 1, 0, 0]`. -/
noncomputable def rowOf_c0_111012100 : Row :=
  .ofLabel 439823591287 (rightComb RowsC0.G3.L111012100.box RowsC0.G3.L111012100.q
    (powSign [1, 1, 1, 0, 1, 2, 1, 0, 0]) 6 RowsC0.G3.L111012100.masters) 3

theorem row_c0_111012100 : rowOf_c0_111012100.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet, Finset.insert_subset_iff])
    RowsC0.G3.L111012100.row

/-- The row of the label `[1, 1, 1, 0, 2, 1, 1, 0, 0]`. -/
noncomputable def rowOf_c0_111021100 : Row :=
  .ofLabel 439822608247 (rightComb RowsC0.G3.L111021100.box RowsC0.G3.L111021100.q
    (powSign [1, 1, 1, 0, 2, 1, 1, 0, 0]) 6 RowsC0.G3.L111021100.masters) 3

theorem row_c0_111021100 : rowOf_c0_111021100.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet, Finset.insert_subset_iff])
    RowsC0.G3.L111021100.row

/-- The row of the label `[1, 1, 1, 1, 0, 1, 2, 1, 0]`. -/
noncomputable def rowOf_c0_111101210 : Row :=
  .ofLabel 440107693943 (rightComb RowsC0.G5.L111101210.box RowsC0.G5.L111101210.q
    (powSign [1, 1, 1, 1, 0, 1, 2, 1, 0]) 6 RowsC0.G5.L111101210.masters) 2

theorem row_c0_111101210 : rowOf_c0_111101210.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet, Finset.insert_subset_iff])
    RowsC0.G5.L111101210.row

/-- The row of the label `[1, 1, 1, 1, 0, 2, 0, 1, 0]`. -/
noncomputable def rowOf_c0_111102010 : Row :=
  .ofLabel 440075188087 (rightComb RowsC0.G5.L111102010.box RowsC0.G5.L111102010.q
    (powSign [1, 1, 1, 1, 0, 2, 0, 1, 0]) 6 RowsC0.G5.L111102010.masters) 2

theorem row_c0_111102010 : rowOf_c0_111102010.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet, Finset.insert_subset_iff])
    RowsC0.G5.L111102010.row

/-- The row of the label `[1, 1, 1, 1, 0, 2, 1, 1, 0]`. -/
noncomputable def rowOf_c0_111102110 : Row :=
  .ofLabel 440091965303 (rightComb RowsC0.G5.L111102110.box RowsC0.G5.L111102110.q
    (powSign [1, 1, 1, 1, 0, 2, 1, 1, 0]) 6 RowsC0.G5.L111102110.masters) 2

theorem row_c0_111102110 : rowOf_c0_111102110.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet, Finset.insert_subset_iff])
    RowsC0.G5.L111102110.row

/-- The row of the label `[1, 1, 1, 1, 1, 1, 2, 0, 0]`. -/
noncomputable def rowOf_c0_111111200 : Row :=
  .ofLabel 439839324023 (rightComb RowsC0.G7.L111111200.box RowsC0.G7.L111111200.q
    (powSign [1, 1, 1, 1, 1, 1, 2, 0, 0]) 6 RowsC0.G7.L111111200.masters) 2

theorem row_c0_111111200 : rowOf_c0_111111200.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet, Finset.insert_subset_iff])
    RowsC0.G7.L111111200.row

/-- The row of the label `[1, 1, 1, 1, 1, 1, 2, 1, 0]`. -/
noncomputable def rowOf_c0_111111210 : Row :=
  .ofLabel 440107759479 (rightComb RowsC0.G8.L111111210.box RowsC0.G8.L111111210.q
    (powSign [1, 1, 1, 1, 1, 1, 2, 1, 0]) 6 RowsC0.G8.L111111210.masters) 2

theorem row_c0_111111210 : rowOf_c0_111111210.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet, Finset.insert_subset_iff])
    RowsC0.G8.L111111210.row

/-- The row of the label `[1, 1, 1, 1, 1, 2, 1, 0, 0]`. -/
noncomputable def rowOf_c0_111112100 : Row :=
  .ofLabel 439823595383 (rightComb RowsC0.G7.L111112100.box RowsC0.G7.L111112100.q
    (powSign [1, 1, 1, 1, 1, 2, 1, 0, 0]) 6 RowsC0.G7.L111112100.masters) 2

theorem row_c0_111112100 : rowOf_c0_111112100.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet, Finset.insert_subset_iff])
    RowsC0.G7.L111112100.row

/-- The row of the label `[1, 1, 1, 1, 1, 2, 1, 1, 0]`. -/
noncomputable def rowOf_c0_111112110 : Row :=
  .ofLabel 440092030839 (rightComb RowsC0.G8.L111112110.box RowsC0.G8.L111112110.q
    (powSign [1, 1, 1, 1, 1, 2, 1, 1, 0]) 6 RowsC0.G8.L111112110.masters) 2

theorem row_c0_111112110 : rowOf_c0_111112110.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet, Finset.insert_subset_iff])
    RowsC0.G8.L111112110.row

/-- The row of the label `[1, 1, 1, 1, 2, 1, 1, 0, 0]`. -/
noncomputable def rowOf_c0_111121100 : Row :=
  .ofLabel 439822612343 (rightComb RowsC0.G7.L111121100.box RowsC0.G7.L111121100.q
    (powSign [1, 1, 1, 1, 2, 1, 1, 0, 0]) 6 RowsC0.G7.L111121100.masters) 2

theorem row_c0_111121100 : rowOf_c0_111121100.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet, Finset.insert_subset_iff])
    RowsC0.G7.L111121100.row

/-- The row of the label `[1, 1, 1, 2, 1, 1, 1, 0, 0]`. -/
noncomputable def rowOf_c0_111211100 : Row :=
  .ofLabel 439822550903 (rightComb RowsC0.G7.L111211100.box RowsC0.G7.L111211100.q
    (powSign [1, 1, 1, 2, 1, 1, 1, 0, 0]) 6 RowsC0.G7.L111211100.masters) 2

theorem row_c0_111211100 : rowOf_c0_111211100.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet, Finset.insert_subset_iff])
    RowsC0.G7.L111211100.row

/-- The row of the label `[2, 1, 0, 0, 1, 1, 0, 2, 0]`. -/
noncomputable def rowOf_c0_210011020 : Row :=
  .ofLabel 440342636152 (rightComb RowsC0.G1.L210011020.box RowsC0.G1.L210011020.q
    (powSign [2, 1, 0, 0, 1, 1, 0, 2, 0]) 6 RowsC0.G1.L210011020.masters) 3

theorem row_c0_210011020 : rowOf_c0_210011020.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet])
    RowsC0.G1.L210011020.row

/-- The row of the label `[2, 1, 0, 0, 1, 1, 0, 3, 0]`. -/
noncomputable def rowOf_c0_210011030 : Row :=
  .ofLabel 440611071608 (rightComb RowsC0.G1.L210011030.box RowsC0.G1.L210011030.q
    (powSign [2, 1, 0, 0, 1, 1, 0, 3, 0]) 6 RowsC0.G1.L210011030.masters) 3

theorem row_c0_210011030 : rowOf_c0_210011030.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet])
    RowsC0.G1.L210011030.row

/-- The row of the label `[2, 1, 0, 0, 1, 1, 1, 2, 0]`. -/
noncomputable def rowOf_c0_210011120 : Row :=
  .ofLabel 440359413368 (rightComb RowsC0.G6.L210011120.box RowsC0.G6.L210011120.q
    (powSign [2, 1, 0, 0, 1, 1, 1, 2, 0]) 6 RowsC0.G6.L210011120.masters) 3

theorem row_c0_210011120 : rowOf_c0_210011120.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet, Finset.insert_subset_iff])
    RowsC0.G6.L210011120.row

/-- The row of the label `[2, 1, 0, 0, 1, 1, 2, 1, 0]`. -/
noncomputable def rowOf_c0_210011210 : Row :=
  .ofLabel 440107755128 (rightComb RowsC0.G6.L210011210.box RowsC0.G6.L210011210.q
    (powSign [2, 1, 0, 0, 1, 1, 2, 1, 0]) 6 RowsC0.G6.L210011210.masters) 3

theorem row_c0_210011210 : rowOf_c0_210011210.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet, Finset.insert_subset_iff])
    RowsC0.G6.L210011210.row

/-- The row of the label `[2, 1, 0, 0, 2, 1, 1, 1, 0]`. -/
noncomputable def rowOf_c0_210021110 : Row :=
  .ofLabel 440091043448 (rightComb RowsC0.G6.L210021110.box RowsC0.G6.L210021110.q
    (powSign [2, 1, 0, 0, 2, 1, 1, 1, 0]) 6 RowsC0.G6.L210021110.masters) 2

theorem row_c0_210021110 : rowOf_c0_210021110.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet, Finset.insert_subset_iff])
    RowsC0.G6.L210021110.row

/-- The row of the label `[2, 1, 0, 1, 1, 1, 0, 2, 0]`. -/
noncomputable def rowOf_c0_210111020 : Row :=
  .ofLabel 440342640248 (rightComb RowsC0.G2.L210111020.box RowsC0.G2.L210111020.q
    (powSign [2, 1, 0, 1, 1, 1, 0, 2, 0]) 6 RowsC0.G2.L210111020.masters) 2

theorem row_c0_210111020 : rowOf_c0_210111020.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet, Finset.insert_subset_iff])
    RowsC0.G2.L210111020.row

/-- The row of the label `[2, 1, 1, 0, 1, 1, 2, 0, 0]`. -/
noncomputable def rowOf_c0_211011200 : Row :=
  .ofLabel 439839319928 (rightComb RowsC0.G3.L211011200.box RowsC0.G3.L211011200.q
    (powSign [2, 1, 1, 0, 1, 1, 2, 0, 0]) 6 RowsC0.G3.L211011200.masters) 3

theorem row_c0_211011200 : rowOf_c0_211011200.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet, Finset.insert_subset_iff])
    RowsC0.G3.L211011200.row

/-- The row of the label `[2, 1, 1, 0, 1, 2, 1, 0, 0]`. -/
noncomputable def rowOf_c0_211012100 : Row :=
  .ofLabel 439823591288 (rightComb RowsC0.G3.L211012100.box RowsC0.G3.L211012100.q
    (powSign [2, 1, 1, 0, 1, 2, 1, 0, 0]) 6 RowsC0.G3.L211012100.masters) 3

theorem row_c0_211012100 : rowOf_c0_211012100.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet, Finset.insert_subset_iff])
    RowsC0.G3.L211012100.row

/-- The row of the label `[2, 1, 1, 0, 2, 1, 1, 0, 0]`. -/
noncomputable def rowOf_c0_211021100 : Row :=
  .ofLabel 439822608248 (rightComb RowsC0.G3.L211021100.box RowsC0.G3.L211021100.q
    (powSign [2, 1, 1, 0, 2, 1, 1, 0, 0]) 6 RowsC0.G3.L211021100.masters) 3

theorem row_c0_211021100 : rowOf_c0_211021100.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet, Finset.insert_subset_iff])
    RowsC0.G3.L211021100.row

/-- The row of the label `[2, 1, 1, 1, 0, 1, 2, 1, 0]`. -/
noncomputable def rowOf_c0_211101210 : Row :=
  .ofLabel 440107693944 (rightComb RowsC0.G5.L211101210.box RowsC0.G5.L211101210.q
    (powSign [2, 1, 1, 1, 0, 1, 2, 1, 0]) 6 RowsC0.G5.L211101210.masters) 2

theorem row_c0_211101210 : rowOf_c0_211101210.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet, Finset.insert_subset_iff])
    RowsC0.G5.L211101210.row

/-- The row of the label `[2, 1, 1, 1, 0, 2, 0, 1, 0]`. -/
noncomputable def rowOf_c0_211102010 : Row :=
  .ofLabel 440075188088 (rightComb RowsC0.G5.L211102010.box RowsC0.G5.L211102010.q
    (powSign [2, 1, 1, 1, 0, 2, 0, 1, 0]) 6 RowsC0.G5.L211102010.masters) 2

theorem row_c0_211102010 : rowOf_c0_211102010.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet, Finset.insert_subset_iff])
    RowsC0.G5.L211102010.row

/-- The row of the label `[2, 1, 1, 1, 0, 2, 1, 1, 0]`. -/
noncomputable def rowOf_c0_211102110 : Row :=
  .ofLabel 440091965304 (rightComb RowsC0.G5.L211102110.box RowsC0.G5.L211102110.q
    (powSign [2, 1, 1, 1, 0, 2, 1, 1, 0]) 6 RowsC0.G5.L211102110.masters) 2

theorem row_c0_211102110 : rowOf_c0_211102110.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet, Finset.insert_subset_iff])
    RowsC0.G5.L211102110.row

/-- The row of the label `[2, 1, 1, 1, 1, 1, 2, 0, 0]`. -/
noncomputable def rowOf_c0_211111200 : Row :=
  .ofLabel 439839324024 (rightComb RowsC0.G7.L211111200.box RowsC0.G7.L211111200.q
    (powSign [2, 1, 1, 1, 1, 1, 2, 0, 0]) 6 RowsC0.G7.L211111200.masters) 2

theorem row_c0_211111200 : rowOf_c0_211111200.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet, Finset.insert_subset_iff])
    RowsC0.G7.L211111200.row

/-- The row of the label `[2, 1, 1, 1, 1, 1, 2, 1, 0]`. -/
noncomputable def rowOf_c0_211111210 : Row :=
  .ofLabel 440107759480 (rightComb RowsC0.G8.L211111210.box RowsC0.G8.L211111210.q
    (powSign [2, 1, 1, 1, 1, 1, 2, 1, 0]) 6 RowsC0.G8.L211111210.masters) 2

theorem row_c0_211111210 : rowOf_c0_211111210.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet, Finset.insert_subset_iff])
    RowsC0.G8.L211111210.row

/-- The row of the label `[2, 1, 1, 1, 1, 2, 1, 0, 0]`. -/
noncomputable def rowOf_c0_211112100 : Row :=
  .ofLabel 439823595384 (rightComb RowsC0.G7.L211112100.box RowsC0.G7.L211112100.q
    (powSign [2, 1, 1, 1, 1, 2, 1, 0, 0]) 6 RowsC0.G7.L211112100.masters) 2

theorem row_c0_211112100 : rowOf_c0_211112100.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet, Finset.insert_subset_iff])
    RowsC0.G7.L211112100.row

/-- The row of the label `[2, 1, 1, 1, 1, 2, 1, 1, 0]`. -/
noncomputable def rowOf_c0_211112110 : Row :=
  .ofLabel 440092030840 (rightComb RowsC0.G8.L211112110.box RowsC0.G8.L211112110.q
    (powSign [2, 1, 1, 1, 1, 2, 1, 1, 0]) 6 RowsC0.G8.L211112110.masters) 2

theorem row_c0_211112110 : rowOf_c0_211112110.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet, Finset.insert_subset_iff])
    RowsC0.G8.L211112110.row

/-- The row of the label `[2, 1, 1, 1, 2, 1, 1, 0, 0]`. -/
noncomputable def rowOf_c0_211121100 : Row :=
  .ofLabel 439822612344 (rightComb RowsC0.G7.L211121100.box RowsC0.G7.L211121100.q
    (powSign [2, 1, 1, 1, 2, 1, 1, 0, 0]) 6 RowsC0.G7.L211121100.masters) 2

theorem row_c0_211121100 : rowOf_c0_211121100.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet, Finset.insert_subset_iff])
    RowsC0.G7.L211121100.row

/-- The row of the label `[2, 1, 1, 2, 1, 1, 1, 0, 0]`. -/
noncomputable def rowOf_c0_211211100 : Row :=
  .ofLabel 439822550904 (rightComb RowsC0.G7.L211211100.box RowsC0.G7.L211211100.q
    (powSign [2, 1, 1, 2, 1, 1, 1, 0, 0]) 6 RowsC0.G7.L211211100.masters) 2

theorem row_c0_211211100 : rowOf_c0_211211100.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet, Finset.insert_subset_iff])
    RowsC0.G7.L211211100.row

/-- The row of the label `[3, 1, 0, 0, 1, 1, 0, 2, 0]`. -/
noncomputable def rowOf_c0_310011020 : Row :=
  .ofLabel 440342636153 (rightComb RowsC0.G1.L310011020.box RowsC0.G1.L310011020.q
    (powSign [3, 1, 0, 0, 1, 1, 0, 2, 0]) 6 RowsC0.G1.L310011020.masters) 3

theorem row_c0_310011020 : rowOf_c0_310011020.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet])
    RowsC0.G1.L310011020.row

/-- The row of the label `[3, 1, 0, 0, 1, 1, 0, 3, 0]`. -/
noncomputable def rowOf_c0_310011030 : Row :=
  .ofLabel 440611071609 (rightComb RowsC0.G1.L310011030.box RowsC0.G1.L310011030.q
    (powSign [3, 1, 0, 0, 1, 1, 0, 3, 0]) 6 RowsC0.G1.L310011030.masters) 3

theorem row_c0_310011030 : rowOf_c0_310011030.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet])
    RowsC0.G1.L310011030.row

/-- The row of the label `[3, 1, 1, 1, 0, 1, 1, 1, 0]`. -/
noncomputable def rowOf_c0_311101110 : Row :=
  .ofLabel 440090916729 (rightComb RowsC0.G5.L311101110.box RowsC0.G5.L311101110.q
    (powSign [3, 1, 1, 1, 0, 1, 1, 1, 0]) 6 RowsC0.G5.L311101110.masters) 2

theorem row_c0_311101110 : rowOf_c0_311101110.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet, Finset.insert_subset_iff])
    RowsC0.G5.L311101110.row

/-- The row of the label `[3, 1, 1, 1, 0, 1, 2, 1, 0]`. -/
noncomputable def rowOf_c0_311101210 : Row :=
  .ofLabel 440107693945 (rightComb RowsC0.G5.L311101210.box RowsC0.G5.L311101210.q
    (powSign [3, 1, 1, 1, 0, 1, 2, 1, 0]) 6 RowsC0.G5.L311101210.masters) 2

theorem row_c0_311101210 : rowOf_c0_311101210.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet, Finset.insert_subset_iff])
    RowsC0.G5.L311101210.row

/-- The row of the label `[3, 1, 1, 1, 1, 1, 1, 0, 0]`. -/
noncomputable def rowOf_c0_311111100 : Row :=
  .ofLabel 439822546809 (rightComb RowsC0.G7.L311111100.box RowsC0.G7.L311111100.q
    (powSign [3, 1, 1, 1, 1, 1, 1, 0, 0]) 6 RowsC0.G7.L311111100.masters) 2

theorem row_c0_311111100 : rowOf_c0_311111100.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet, Finset.insert_subset_iff])
    RowsC0.G7.L311111100.row

/-- The row of the label `[3, 1, 1, 1, 1, 1, 1, 1, 0]`. -/
noncomputable def rowOf_c0_311111110 : Row :=
  .ofLabel 440090982265 (rightComb RowsC0.G8.L311111110.box RowsC0.G8.L311111110.q
    (powSign [3, 1, 1, 1, 1, 1, 1, 1, 0]) 6 RowsC0.G8.L311111110.masters) 2

theorem row_c0_311111110 : rowOf_c0_311111110.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet, Finset.insert_subset_iff])
    RowsC0.G8.L311111110.row

/-- The rows of this pair. -/
noncomputable def rowsC0 : List Row := [
  rowOf_c0_011102110,
  rowOf_c0_011102210,
  rowOf_c0_011103110,
  rowOf_c0_011111200,
  rowOf_c0_011112100,
  rowOf_c0_110011120,
  rowOf_c0_110011210,
  rowOf_c0_110111020,
  rowOf_c0_111011200,
  rowOf_c0_111012100,
  rowOf_c0_111021100,
  rowOf_c0_111101210,
  rowOf_c0_111102010,
  rowOf_c0_111102110,
  rowOf_c0_111111200,
  rowOf_c0_111111210,
  rowOf_c0_111112100,
  rowOf_c0_111112110,
  rowOf_c0_111121100,
  rowOf_c0_111211100,
  rowOf_c0_210011020,
  rowOf_c0_210011030,
  rowOf_c0_210011120,
  rowOf_c0_210011210,
  rowOf_c0_210021110,
  rowOf_c0_210111020,
  rowOf_c0_211011200,
  rowOf_c0_211012100,
  rowOf_c0_211021100,
  rowOf_c0_211101210,
  rowOf_c0_211102010,
  rowOf_c0_211102110,
  rowOf_c0_211111200,
  rowOf_c0_211111210,
  rowOf_c0_211112100,
  rowOf_c0_211112110,
  rowOf_c0_211121100,
  rowOf_c0_211211100,
  rowOf_c0_310011020,
  rowOf_c0_310011030,
  rowOf_c0_311101110,
  rowOf_c0_311101210,
  rowOf_c0_311111100,
  rowOf_c0_311111110]

theorem rowsC0_holds : ∀ r ∈ rowsC0, r.Holds prob badSet :=
  List.forall_iff_forall_mem.1 ⟨
    row_c0_011102110,
    row_c0_011102210,
    row_c0_011103110,
    row_c0_011111200,
    row_c0_011112100,
    row_c0_110011120,
    row_c0_110011210,
    row_c0_110111020,
    row_c0_111011200,
    row_c0_111012100,
    row_c0_111021100,
    row_c0_111101210,
    row_c0_111102010,
    row_c0_111102110,
    row_c0_111111200,
    row_c0_111111210,
    row_c0_111112100,
    row_c0_111112110,
    row_c0_111121100,
    row_c0_111211100,
    row_c0_210011020,
    row_c0_210011030,
    row_c0_210011120,
    row_c0_210011210,
    row_c0_210021110,
    row_c0_210111020,
    row_c0_211011200,
    row_c0_211012100,
    row_c0_211021100,
    row_c0_211101210,
    row_c0_211102010,
    row_c0_211102110,
    row_c0_211111200,
    row_c0_211111210,
    row_c0_211112100,
    row_c0_211112110,
    row_c0_211121100,
    row_c0_211211100,
    row_c0_310011020,
    row_c0_310011030,
    row_c0_311101110,
    row_c0_311101210,
    row_c0_311111100,
    row_c0_311111110⟩

end QED.FourLoop.SetThree.Num
