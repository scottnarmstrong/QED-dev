/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.TraceLabels.HostData
public import QED.FourLoop.GroupV.TraceLabels.FactorLines
public import QED.FourLoop.GroupV.FactorRuns.Runs13

/-!
# Values of the lines of factors from their runs, part 13

For each run of the part: its line, and the theorem that the last register is the value of the line,
up to the monomial of the photons and lines and a number. Written by a program.
-/

@[expose] public section

open QED.DimReg.GaussCert
open QED.FourLoop.LineTrace (lineNos massTerms chargeTerms)
open QED.FourLoop.LineTrace.PackedSound
open QED.FourLoop.GroupV.TraceLabels
open QED.FourLoop.GroupV.Word hiding Point

namespace QED.FourLoop.GroupV.FactorRuns

/-- The line `123*32o1` on the host 1. -/
def line243_0 : List (Word.Point 4) := [.photon 1, .photon 2, .photon 3, .external, .photon 3, .photon 2, .unit, .photon 1]
/-- **The value of this line in the factor `pauli [1, 2, 3, 3, 2, 1] place 3 j 0 k 1`**, from its run. -/
theorem value243_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host1.num (line243_0.map toLinePoint) ++ run243_0.par_0.ls)) : HostLabels) *
        labelValue d run243_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 1) (hostDots 1) d (.vertex true [1, 2, 3, 3, 2, 1] 3
        0 1) line243_0 :=
  pauli_line (M := Host1.products) (P := run243_0.par_0) (T := run243_0.table)
      (ps := run243_0.parts) (i := 1) (j := 2) (e := 4) (FY := run243_0.FY) (FX := run243_0.FX)
      (qs := run243_0.labels) (Host1.matches_num d) (hostPhotons_spec 1).1 (by decide +kernel) rfl
      run243_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run243_0.reg_zero
      run243_0.tested (by decide +kernel) run243_0.entry_1 run243_0.entry_2 run243_0.entry_4
      run243_0.clean_1 run243_0.clean_2 run243_0.labels_tested run243_0.labels_ok [1, 2, 3, 3, 2, 1]
      3 0 1

/-- The line `123*3o21` on the host 1. -/
def line243_1 : List (Word.Point 4) := [.photon 1, .photon 2, .photon 3, .external, .photon 3, .unit, .photon 2, .photon 1]
/-- **The value of this line in the factor `pauli [1, 2, 3, 3, 2, 1] place 3 j 0 k 1`**, from its run. -/
theorem value243_1 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host1.num (line243_1.map toLinePoint) ++ run243_1.par_0.ls)) : HostLabels) *
        labelValue d run243_1.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 1) (hostDots 1) d (.vertex true [1, 2, 3, 3, 2, 1] 3
        0 1) line243_1 :=
  pauli_line (M := Host1.products) (P := run243_1.par_0) (T := run243_1.table)
      (ps := run243_1.parts) (i := 1) (j := 2) (e := 4) (FY := run243_1.FY) (FX := run243_1.FX)
      (qs := run243_1.labels) (Host1.matches_num d) (hostPhotons_spec 1).1 (by decide +kernel) rfl
      run243_1.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run243_1.reg_zero
      run243_1.tested (by decide +kernel) run243_1.entry_1 run243_1.entry_2 run243_1.entry_4
      run243_1.clean_1 run243_1.clean_2 run243_1.labels_tested run243_1.labels_ok [1, 2, 3, 3, 2, 1]
      3 0 1

/-- The line `123*o321` on the host 1. -/
def line243_2 : List (Word.Point 4) := [.photon 1, .photon 2, .photon 3, .external, .unit, .photon 3, .photon 2, .photon 1]
/-- **The value of this line in the factor `pauli [1, 2, 3, 3, 2, 1] place 3 j 0 k 1`**, from its run. -/
theorem value243_2 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host1.num (line243_2.map toLinePoint) ++ run243_2.par_0.ls)) : HostLabels) *
        labelValue d run243_2.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 1) (hostDots 1) d (.vertex true [1, 2, 3, 3, 2, 1] 3
        0 1) line243_2 :=
  pauli_line (M := Host1.products) (P := run243_2.par_0) (T := run243_2.table)
      (ps := run243_2.parts) (i := 1) (j := 2) (e := 4) (FY := run243_2.FY) (FX := run243_2.FX)
      (qs := run243_2.labels) (Host1.matches_num d) (hostPhotons_spec 1).1 (by decide +kernel) rfl
      run243_2.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run243_2.reg_zero
      run243_2.tested (by decide +kernel) run243_2.entry_1 run243_2.entry_2 run243_2.entry_4
      run243_2.clean_1 run243_2.clean_2 run243_2.labels_tested run243_2.labels_ok [1, 2, 3, 3, 2, 1]
      3 0 1

/-- The line `123o*321` on the host 1. -/
def line244_0 : List (Word.Point 4) := [.photon 1, .photon 2, .photon 3, .unit, .external, .photon 3, .photon 2, .photon 1]
/-- **The value of this line in the factor `pauli [1, 2, 3, 3, 2, 1] place 3 j 1 k 0`**, from its run. -/
theorem value244_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host1.num (line244_0.map toLinePoint) ++ run244_0.par_0.ls)) : HostLabels) *
        labelValue d run244_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 1) (hostDots 1) d (.vertex true [1, 2, 3, 3, 2, 1] 3
        1 0) line244_0 :=
  pauli_line (M := Host1.products) (P := run244_0.par_0) (T := run244_0.table)
      (ps := run244_0.parts) (i := 1) (j := 2) (e := 4) (FY := run244_0.FY) (FX := run244_0.FX)
      (qs := run244_0.labels) (Host1.matches_num d) (hostPhotons_spec 1).1 (by decide +kernel) rfl
      run244_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run244_0.reg_zero
      run244_0.tested (by decide +kernel) run244_0.entry_1 run244_0.entry_2 run244_0.entry_4
      run244_0.clean_1 run244_0.clean_2 run244_0.labels_tested run244_0.labels_ok [1, 2, 3, 3, 2, 1]
      3 1 0

/-- The line `12o3*321` on the host 1. -/
def line244_1 : List (Word.Point 4) := [.photon 1, .photon 2, .unit, .photon 3, .external, .photon 3, .photon 2, .photon 1]
/-- **The value of this line in the factor `pauli [1, 2, 3, 3, 2, 1] place 3 j 1 k 0`**, from its run. -/
theorem value244_1 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host1.num (line244_1.map toLinePoint) ++ run244_1.par_0.ls)) : HostLabels) *
        labelValue d run244_1.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 1) (hostDots 1) d (.vertex true [1, 2, 3, 3, 2, 1] 3
        1 0) line244_1 :=
  pauli_line (M := Host1.products) (P := run244_1.par_0) (T := run244_1.table)
      (ps := run244_1.parts) (i := 1) (j := 2) (e := 4) (FY := run244_1.FY) (FX := run244_1.FX)
      (qs := run244_1.labels) (Host1.matches_num d) (hostPhotons_spec 1).1 (by decide +kernel) rfl
      run244_1.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run244_1.reg_zero
      run244_1.tested (by decide +kernel) run244_1.entry_1 run244_1.entry_2 run244_1.entry_4
      run244_1.clean_1 run244_1.clean_2 run244_1.labels_tested run244_1.labels_ok [1, 2, 3, 3, 2, 1]
      3 1 0

/-- The line `1o23*321` on the host 1. -/
def line244_2 : List (Word.Point 4) := [.photon 1, .unit, .photon 2, .photon 3, .external, .photon 3, .photon 2, .photon 1]
/-- **The value of this line in the factor `pauli [1, 2, 3, 3, 2, 1] place 3 j 1 k 0`**, from its run. -/
theorem value244_2 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host1.num (line244_2.map toLinePoint) ++ run244_2.par_0.ls)) : HostLabels) *
        labelValue d run244_2.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 1) (hostDots 1) d (.vertex true [1, 2, 3, 3, 2, 1] 3
        1 0) line244_2 :=
  pauli_line (M := Host1.products) (P := run244_2.par_0) (T := run244_2.table)
      (ps := run244_2.parts) (i := 1) (j := 2) (e := 4) (FY := run244_2.FY) (FX := run244_2.FX)
      (qs := run244_2.labels) (Host1.matches_num d) (hostPhotons_spec 1).1 (by decide +kernel) rfl
      run244_2.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run244_2.reg_zero
      run244_2.tested (by decide +kernel) run244_2.entry_1 run244_2.entry_2 run244_2.entry_4
      run244_2.clean_1 run244_2.clean_2 run244_2.labels_tested run244_2.labels_ok [1, 2, 3, 3, 2, 1]
      3 1 0

/-- The line `1233*21` on the host 1. -/
def line245_0 : List (Word.Point 4) := [.photon 1, .photon 2, .photon 3, .photon 3, .external, .photon 2, .photon 1]
/-- **The value of this line in the factor `pauli [1, 2, 3, 3, 2, 1] place 4 j 0 k 0`**, from its run. -/
theorem value245_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host1.num (line245_0.map toLinePoint) ++ run245_0.par_0.ls)) : HostLabels) *
        labelValue d run245_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 1) (hostDots 1) d (.vertex true [1, 2, 3, 3, 2, 1] 4
        0 0) line245_0 :=
  pauli_line (M := Host1.products) (P := run245_0.par_0) (T := run245_0.table)
      (ps := run245_0.parts) (i := 1) (j := 2) (e := 4) (FY := run245_0.FY) (FX := run245_0.FX)
      (qs := run245_0.labels) (Host1.matches_num d) (hostPhotons_spec 1).1 (by decide +kernel) rfl
      run245_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run245_0.reg_zero
      run245_0.tested (by decide +kernel) run245_0.entry_1 run245_0.entry_2 run245_0.entry_4
      run245_0.clean_1 run245_0.clean_2 run245_0.labels_tested run245_0.labels_ok [1, 2, 3, 3, 2, 1]
      4 0 0

/-- The line `1233*2o1` on the host 1. -/
def line246_0 : List (Word.Point 4) := [.photon 1, .photon 2, .photon 3, .photon 3, .external, .photon 2, .unit, .photon 1]
/-- **The value of this line in the factor `pauli [1, 2, 3, 3, 2, 1] place 4 j 0 k 1`**, from its run. -/
theorem value246_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host1.num (line246_0.map toLinePoint) ++ run246_0.par_0.ls)) : HostLabels) *
        labelValue d run246_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 1) (hostDots 1) d (.vertex true [1, 2, 3, 3, 2, 1] 4
        0 1) line246_0 :=
  pauli_line (M := Host1.products) (P := run246_0.par_0) (T := run246_0.table)
      (ps := run246_0.parts) (i := 1) (j := 2) (e := 4) (FY := run246_0.FY) (FX := run246_0.FX)
      (qs := run246_0.labels) (Host1.matches_num d) (hostPhotons_spec 1).1 (by decide +kernel) rfl
      run246_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run246_0.reg_zero
      run246_0.tested (by decide +kernel) run246_0.entry_1 run246_0.entry_2 run246_0.entry_4
      run246_0.clean_1 run246_0.clean_2 run246_0.labels_tested run246_0.labels_ok [1, 2, 3, 3, 2, 1]
      4 0 1

/-- The line `1233*o21` on the host 1. -/
def line246_1 : List (Word.Point 4) := [.photon 1, .photon 2, .photon 3, .photon 3, .external, .unit, .photon 2, .photon 1]
/-- **The value of this line in the factor `pauli [1, 2, 3, 3, 2, 1] place 4 j 0 k 1`**, from its run. -/
theorem value246_1 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host1.num (line246_1.map toLinePoint) ++ run246_1.par_0.ls)) : HostLabels) *
        labelValue d run246_1.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 1) (hostDots 1) d (.vertex true [1, 2, 3, 3, 2, 1] 4
        0 1) line246_1 :=
  pauli_line (M := Host1.products) (P := run246_1.par_0) (T := run246_1.table)
      (ps := run246_1.parts) (i := 1) (j := 2) (e := 4) (FY := run246_1.FY) (FX := run246_1.FX)
      (qs := run246_1.labels) (Host1.matches_num d) (hostPhotons_spec 1).1 (by decide +kernel) rfl
      run246_1.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run246_1.reg_zero
      run246_1.tested (by decide +kernel) run246_1.entry_1 run246_1.entry_2 run246_1.entry_4
      run246_1.clean_1 run246_1.clean_2 run246_1.labels_tested run246_1.labels_ok [1, 2, 3, 3, 2, 1]
      4 0 1

/-- The line `1233o*21` on the host 1. -/
def line247_0 : List (Word.Point 4) := [.photon 1, .photon 2, .photon 3, .photon 3, .unit, .external, .photon 2, .photon 1]
/-- **The value of this line in the factor `pauli [1, 2, 3, 3, 2, 1] place 4 j 1 k 0`**, from its run. -/
theorem value247_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host1.num (line247_0.map toLinePoint) ++ run247_0.par_0.ls)) : HostLabels) *
        labelValue d run247_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 1) (hostDots 1) d (.vertex true [1, 2, 3, 3, 2, 1] 4
        1 0) line247_0 :=
  pauli_line (M := Host1.products) (P := run247_0.par_0) (T := run247_0.table)
      (ps := run247_0.parts) (i := 1) (j := 2) (e := 4) (FY := run247_0.FY) (FX := run247_0.FX)
      (qs := run247_0.labels) (Host1.matches_num d) (hostPhotons_spec 1).1 (by decide +kernel) rfl
      run247_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run247_0.reg_zero
      run247_0.tested (by decide +kernel) run247_0.entry_1 run247_0.entry_2 run247_0.entry_4
      run247_0.clean_1 run247_0.clean_2 run247_0.labels_tested run247_0.labels_ok [1, 2, 3, 3, 2, 1]
      4 1 0

/-- The line `123o3*21` on the host 1. -/
def line247_1 : List (Word.Point 4) := [.photon 1, .photon 2, .photon 3, .unit, .photon 3, .external, .photon 2, .photon 1]
/-- **The value of this line in the factor `pauli [1, 2, 3, 3, 2, 1] place 4 j 1 k 0`**, from its run. -/
theorem value247_1 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host1.num (line247_1.map toLinePoint) ++ run247_1.par_0.ls)) : HostLabels) *
        labelValue d run247_1.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 1) (hostDots 1) d (.vertex true [1, 2, 3, 3, 2, 1] 4
        1 0) line247_1 :=
  pauli_line (M := Host1.products) (P := run247_1.par_0) (T := run247_1.table)
      (ps := run247_1.parts) (i := 1) (j := 2) (e := 4) (FY := run247_1.FY) (FX := run247_1.FX)
      (qs := run247_1.labels) (Host1.matches_num d) (hostPhotons_spec 1).1 (by decide +kernel) rfl
      run247_1.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run247_1.reg_zero
      run247_1.tested (by decide +kernel) run247_1.entry_1 run247_1.entry_2 run247_1.entry_4
      run247_1.clean_1 run247_1.clean_2 run247_1.labels_tested run247_1.labels_ok [1, 2, 3, 3, 2, 1]
      4 1 0

/-- The line `12o33*21` on the host 1. -/
def line247_2 : List (Word.Point 4) := [.photon 1, .photon 2, .unit, .photon 3, .photon 3, .external, .photon 2, .photon 1]
/-- **The value of this line in the factor `pauli [1, 2, 3, 3, 2, 1] place 4 j 1 k 0`**, from its run. -/
theorem value247_2 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host1.num (line247_2.map toLinePoint) ++ run247_2.par_0.ls)) : HostLabels) *
        labelValue d run247_2.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 1) (hostDots 1) d (.vertex true [1, 2, 3, 3, 2, 1] 4
        1 0) line247_2 :=
  pauli_line (M := Host1.products) (P := run247_2.par_0) (T := run247_2.table)
      (ps := run247_2.parts) (i := 1) (j := 2) (e := 4) (FY := run247_2.FY) (FX := run247_2.FX)
      (qs := run247_2.labels) (Host1.matches_num d) (hostPhotons_spec 1).1 (by decide +kernel) rfl
      run247_2.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run247_2.reg_zero
      run247_2.tested (by decide +kernel) run247_2.entry_1 run247_2.entry_2 run247_2.entry_4
      run247_2.clean_1 run247_2.clean_2 run247_2.labels_tested run247_2.labels_ok [1, 2, 3, 3, 2, 1]
      4 1 0

/-- The line `1o233*21` on the host 1. -/
def line247_3 : List (Word.Point 4) := [.photon 1, .unit, .photon 2, .photon 3, .photon 3, .external, .photon 2, .photon 1]
/-- **The value of this line in the factor `pauli [1, 2, 3, 3, 2, 1] place 4 j 1 k 0`**, from its run. -/
theorem value247_3 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host1.num (line247_3.map toLinePoint) ++ run247_3.par_0.ls)) : HostLabels) *
        labelValue d run247_3.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 1) (hostDots 1) d (.vertex true [1, 2, 3, 3, 2, 1] 4
        1 0) line247_3 :=
  pauli_line (M := Host1.products) (P := run247_3.par_0) (T := run247_3.table)
      (ps := run247_3.parts) (i := 1) (j := 2) (e := 4) (FY := run247_3.FY) (FX := run247_3.FX)
      (qs := run247_3.labels) (Host1.matches_num d) (hostPhotons_spec 1).1 (by decide +kernel) rfl
      run247_3.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run247_3.reg_zero
      run247_3.tested (by decide +kernel) run247_3.entry_1 run247_3.entry_2 run247_3.entry_4
      run247_3.clean_1 run247_3.clean_2 run247_3.labels_tested run247_3.labels_ok [1, 2, 3, 3, 2, 1]
      4 1 0

/-- The line `12332*1` on the host 1. -/
def line248_0 : List (Word.Point 4) := [.photon 1, .photon 2, .photon 3, .photon 3, .photon 2, .external, .photon 1]
/-- **The value of this line in the factor `pauli [1, 2, 3, 3, 2, 1] place 5 j 0 k 0`**, from its run. -/
theorem value248_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host1.num (line248_0.map toLinePoint) ++ run248_0.par_0.ls)) : HostLabels) *
        labelValue d run248_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 1) (hostDots 1) d (.vertex true [1, 2, 3, 3, 2, 1] 5
        0 0) line248_0 :=
  pauli_line (M := Host1.products) (P := run248_0.par_0) (T := run248_0.table)
      (ps := run248_0.parts) (i := 1) (j := 2) (e := 4) (FY := run248_0.FY) (FX := run248_0.FX)
      (qs := run248_0.labels) (Host1.matches_num d) (hostPhotons_spec 1).1 (by decide +kernel) rfl
      run248_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run248_0.reg_zero
      run248_0.tested (by decide +kernel) run248_0.entry_1 run248_0.entry_2 run248_0.entry_4
      run248_0.clean_1 run248_0.clean_2 run248_0.labels_tested run248_0.labels_ok [1, 2, 3, 3, 2, 1]
      5 0 0

end QED.FourLoop.GroupV.FactorRuns
