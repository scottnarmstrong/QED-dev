/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.TraceLabels.HostData
public import QED.FourLoop.GroupV.TraceLabels.FactorLines
public import QED.FourLoop.GroupV.FactorRuns.Runs11

/-!
# Values of the lines of factors from their runs, part 11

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

/-- The line `123o*123` on the host 1. -/
def line229_0 : List (Word.Point 4) := [.photon 1, .photon 2, .photon 3, .unit, .external, .photon 1, .photon 2, .photon 3]
/-- **The value of this line in the factor `pauli [1, 2, 3, 1, 2, 3] place 3 j 1 k 0`**, from its run. -/
theorem value229_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host1.num (line229_0.map toLinePoint) ++ run229_0.par_0.ls)) : HostLabels) *
        labelValue d run229_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 1) (hostDots 1) d (.vertex true [1, 2, 3, 1, 2, 3] 3
        1 0) line229_0 :=
  pauli_line (M := Host1.products) (P := run229_0.par_0) (T := run229_0.table)
      (ps := run229_0.parts) (i := 1) (j := 2) (e := 4) (FY := run229_0.FY) (FX := run229_0.FX)
      (qs := run229_0.labels) (Host1.matches_num d) (hostPhotons_spec 1).1 (by decide +kernel) rfl
      run229_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run229_0.reg_zero
      run229_0.tested (by decide +kernel) run229_0.entry_1 run229_0.entry_2 run229_0.entry_4
      run229_0.clean_1 run229_0.clean_2 run229_0.labels_tested run229_0.labels_ok [1, 2, 3, 1, 2, 3]
      3 1 0

/-- The line `12o3*123` on the host 1. -/
def line229_1 : List (Word.Point 4) := [.photon 1, .photon 2, .unit, .photon 3, .external, .photon 1, .photon 2, .photon 3]
/-- **The value of this line in the factor `pauli [1, 2, 3, 1, 2, 3] place 3 j 1 k 0`**, from its run. -/
theorem value229_1 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host1.num (line229_1.map toLinePoint) ++ run229_1.par_0.ls)) : HostLabels) *
        labelValue d run229_1.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 1) (hostDots 1) d (.vertex true [1, 2, 3, 1, 2, 3] 3
        1 0) line229_1 :=
  pauli_line (M := Host1.products) (P := run229_1.par_0) (T := run229_1.table)
      (ps := run229_1.parts) (i := 1) (j := 2) (e := 4) (FY := run229_1.FY) (FX := run229_1.FX)
      (qs := run229_1.labels) (Host1.matches_num d) (hostPhotons_spec 1).1 (by decide +kernel) rfl
      run229_1.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run229_1.reg_zero
      run229_1.tested (by decide +kernel) run229_1.entry_1 run229_1.entry_2 run229_1.entry_4
      run229_1.clean_1 run229_1.clean_2 run229_1.labels_tested run229_1.labels_ok [1, 2, 3, 1, 2, 3]
      3 1 0

/-- The line `1o23*123` on the host 1. -/
def line229_2 : List (Word.Point 4) := [.photon 1, .unit, .photon 2, .photon 3, .external, .photon 1, .photon 2, .photon 3]
/-- **The value of this line in the factor `pauli [1, 2, 3, 1, 2, 3] place 3 j 1 k 0`**, from its run. -/
theorem value229_2 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host1.num (line229_2.map toLinePoint) ++ run229_2.par_0.ls)) : HostLabels) *
        labelValue d run229_2.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 1) (hostDots 1) d (.vertex true [1, 2, 3, 1, 2, 3] 3
        1 0) line229_2 :=
  pauli_line (M := Host1.products) (P := run229_2.par_0) (T := run229_2.table)
      (ps := run229_2.parts) (i := 1) (j := 2) (e := 4) (FY := run229_2.FY) (FX := run229_2.FX)
      (qs := run229_2.labels) (Host1.matches_num d) (hostPhotons_spec 1).1 (by decide +kernel) rfl
      run229_2.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run229_2.reg_zero
      run229_2.tested (by decide +kernel) run229_2.entry_1 run229_2.entry_2 run229_2.entry_4
      run229_2.clean_1 run229_2.clean_2 run229_2.labels_tested run229_2.labels_ok [1, 2, 3, 1, 2, 3]
      3 1 0

/-- The line `1231*23` on the host 1. -/
def line230_0 : List (Word.Point 4) := [.photon 1, .photon 2, .photon 3, .photon 1, .external, .photon 2, .photon 3]
/-- **The value of this line in the factor `pauli [1, 2, 3, 1, 2, 3] place 4 j 0 k 0`**, from its run. -/
theorem value230_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host1.num (line230_0.map toLinePoint) ++ run230_0.par_0.ls)) : HostLabels) *
        labelValue d run230_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 1) (hostDots 1) d (.vertex true [1, 2, 3, 1, 2, 3] 4
        0 0) line230_0 :=
  pauli_line (M := Host1.products) (P := run230_0.par_0) (T := run230_0.table)
      (ps := run230_0.parts) (i := 1) (j := 2) (e := 4) (FY := run230_0.FY) (FX := run230_0.FX)
      (qs := run230_0.labels) (Host1.matches_num d) (hostPhotons_spec 1).1 (by decide +kernel) rfl
      run230_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run230_0.reg_zero
      run230_0.tested (by decide +kernel) run230_0.entry_1 run230_0.entry_2 run230_0.entry_4
      run230_0.clean_1 run230_0.clean_2 run230_0.labels_tested run230_0.labels_ok [1, 2, 3, 1, 2, 3]
      4 0 0

/-- The line `1231*2o3` on the host 1. -/
def line231_0 : List (Word.Point 4) := [.photon 1, .photon 2, .photon 3, .photon 1, .external, .photon 2, .unit, .photon 3]
/-- **The value of this line in the factor `pauli [1, 2, 3, 1, 2, 3] place 4 j 0 k 1`**, from its run. -/
theorem value231_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host1.num (line231_0.map toLinePoint) ++ run231_0.par_0.ls)) : HostLabels) *
        labelValue d run231_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 1) (hostDots 1) d (.vertex true [1, 2, 3, 1, 2, 3] 4
        0 1) line231_0 :=
  pauli_line (M := Host1.products) (P := run231_0.par_0) (T := run231_0.table)
      (ps := run231_0.parts) (i := 1) (j := 2) (e := 4) (FY := run231_0.FY) (FX := run231_0.FX)
      (qs := run231_0.labels) (Host1.matches_num d) (hostPhotons_spec 1).1 (by decide +kernel) rfl
      run231_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run231_0.reg_zero
      run231_0.tested (by decide +kernel) run231_0.entry_1 run231_0.entry_2 run231_0.entry_4
      run231_0.clean_1 run231_0.clean_2 run231_0.labels_tested run231_0.labels_ok [1, 2, 3, 1, 2, 3]
      4 0 1

/-- The line `1231*o23` on the host 1. -/
def line231_1 : List (Word.Point 4) := [.photon 1, .photon 2, .photon 3, .photon 1, .external, .unit, .photon 2, .photon 3]
/-- **The value of this line in the factor `pauli [1, 2, 3, 1, 2, 3] place 4 j 0 k 1`**, from its run. -/
theorem value231_1 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host1.num (line231_1.map toLinePoint) ++ run231_1.par_0.ls)) : HostLabels) *
        labelValue d run231_1.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 1) (hostDots 1) d (.vertex true [1, 2, 3, 1, 2, 3] 4
        0 1) line231_1 :=
  pauli_line (M := Host1.products) (P := run231_1.par_0) (T := run231_1.table)
      (ps := run231_1.parts) (i := 1) (j := 2) (e := 4) (FY := run231_1.FY) (FX := run231_1.FX)
      (qs := run231_1.labels) (Host1.matches_num d) (hostPhotons_spec 1).1 (by decide +kernel) rfl
      run231_1.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run231_1.reg_zero
      run231_1.tested (by decide +kernel) run231_1.entry_1 run231_1.entry_2 run231_1.entry_4
      run231_1.clean_1 run231_1.clean_2 run231_1.labels_tested run231_1.labels_ok [1, 2, 3, 1, 2, 3]
      4 0 1

/-- The line `1231o*23` on the host 1. -/
def line232_0 : List (Word.Point 4) := [.photon 1, .photon 2, .photon 3, .photon 1, .unit, .external, .photon 2, .photon 3]
/-- **The value of this line in the factor `pauli [1, 2, 3, 1, 2, 3] place 4 j 1 k 0`**, from its run. -/
theorem value232_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host1.num (line232_0.map toLinePoint) ++ run232_0.par_0.ls)) : HostLabels) *
        labelValue d run232_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 1) (hostDots 1) d (.vertex true [1, 2, 3, 1, 2, 3] 4
        1 0) line232_0 :=
  pauli_line (M := Host1.products) (P := run232_0.par_0) (T := run232_0.table)
      (ps := run232_0.parts) (i := 1) (j := 2) (e := 4) (FY := run232_0.FY) (FX := run232_0.FX)
      (qs := run232_0.labels) (Host1.matches_num d) (hostPhotons_spec 1).1 (by decide +kernel) rfl
      run232_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run232_0.reg_zero
      run232_0.tested (by decide +kernel) run232_0.entry_1 run232_0.entry_2 run232_0.entry_4
      run232_0.clean_1 run232_0.clean_2 run232_0.labels_tested run232_0.labels_ok [1, 2, 3, 1, 2, 3]
      4 1 0

/-- The line `123o1*23` on the host 1. -/
def line232_1 : List (Word.Point 4) := [.photon 1, .photon 2, .photon 3, .unit, .photon 1, .external, .photon 2, .photon 3]
/-- **The value of this line in the factor `pauli [1, 2, 3, 1, 2, 3] place 4 j 1 k 0`**, from its run. -/
theorem value232_1 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host1.num (line232_1.map toLinePoint) ++ run232_1.par_0.ls)) : HostLabels) *
        labelValue d run232_1.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 1) (hostDots 1) d (.vertex true [1, 2, 3, 1, 2, 3] 4
        1 0) line232_1 :=
  pauli_line (M := Host1.products) (P := run232_1.par_0) (T := run232_1.table)
      (ps := run232_1.parts) (i := 1) (j := 2) (e := 4) (FY := run232_1.FY) (FX := run232_1.FX)
      (qs := run232_1.labels) (Host1.matches_num d) (hostPhotons_spec 1).1 (by decide +kernel) rfl
      run232_1.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run232_1.reg_zero
      run232_1.tested (by decide +kernel) run232_1.entry_1 run232_1.entry_2 run232_1.entry_4
      run232_1.clean_1 run232_1.clean_2 run232_1.labels_tested run232_1.labels_ok [1, 2, 3, 1, 2, 3]
      4 1 0

/-- The line `12o31*23` on the host 1. -/
def line232_2 : List (Word.Point 4) := [.photon 1, .photon 2, .unit, .photon 3, .photon 1, .external, .photon 2, .photon 3]
/-- **The value of this line in the factor `pauli [1, 2, 3, 1, 2, 3] place 4 j 1 k 0`**, from its run. -/
theorem value232_2 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host1.num (line232_2.map toLinePoint) ++ run232_2.par_0.ls)) : HostLabels) *
        labelValue d run232_2.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 1) (hostDots 1) d (.vertex true [1, 2, 3, 1, 2, 3] 4
        1 0) line232_2 :=
  pauli_line (M := Host1.products) (P := run232_2.par_0) (T := run232_2.table)
      (ps := run232_2.parts) (i := 1) (j := 2) (e := 4) (FY := run232_2.FY) (FX := run232_2.FX)
      (qs := run232_2.labels) (Host1.matches_num d) (hostPhotons_spec 1).1 (by decide +kernel) rfl
      run232_2.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run232_2.reg_zero
      run232_2.tested (by decide +kernel) run232_2.entry_1 run232_2.entry_2 run232_2.entry_4
      run232_2.clean_1 run232_2.clean_2 run232_2.labels_tested run232_2.labels_ok [1, 2, 3, 1, 2, 3]
      4 1 0

/-- The line `1o231*23` on the host 1. -/
def line232_3 : List (Word.Point 4) := [.photon 1, .unit, .photon 2, .photon 3, .photon 1, .external, .photon 2, .photon 3]
/-- **The value of this line in the factor `pauli [1, 2, 3, 1, 2, 3] place 4 j 1 k 0`**, from its run. -/
theorem value232_3 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host1.num (line232_3.map toLinePoint) ++ run232_3.par_0.ls)) : HostLabels) *
        labelValue d run232_3.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 1) (hostDots 1) d (.vertex true [1, 2, 3, 1, 2, 3] 4
        1 0) line232_3 :=
  pauli_line (M := Host1.products) (P := run232_3.par_0) (T := run232_3.table)
      (ps := run232_3.parts) (i := 1) (j := 2) (e := 4) (FY := run232_3.FY) (FX := run232_3.FX)
      (qs := run232_3.labels) (Host1.matches_num d) (hostPhotons_spec 1).1 (by decide +kernel) rfl
      run232_3.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run232_3.reg_zero
      run232_3.tested (by decide +kernel) run232_3.entry_1 run232_3.entry_2 run232_3.entry_4
      run232_3.clean_1 run232_3.clean_2 run232_3.labels_tested run232_3.labels_ok [1, 2, 3, 1, 2, 3]
      4 1 0

/-- The line `12312*3` on the host 1. -/
def line233_0 : List (Word.Point 4) := [.photon 1, .photon 2, .photon 3, .photon 1, .photon 2, .external, .photon 3]
/-- **The value of this line in the factor `pauli [1, 2, 3, 1, 2, 3] place 5 j 0 k 0`**, from its run. -/
theorem value233_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host1.num (line233_0.map toLinePoint) ++ run233_0.par_0.ls)) : HostLabels) *
        labelValue d run233_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 1) (hostDots 1) d (.vertex true [1, 2, 3, 1, 2, 3] 5
        0 0) line233_0 :=
  pauli_line (M := Host1.products) (P := run233_0.par_0) (T := run233_0.table)
      (ps := run233_0.parts) (i := 1) (j := 2) (e := 4) (FY := run233_0.FY) (FX := run233_0.FX)
      (qs := run233_0.labels) (Host1.matches_num d) (hostPhotons_spec 1).1 (by decide +kernel) rfl
      run233_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run233_0.reg_zero
      run233_0.tested (by decide +kernel) run233_0.entry_1 run233_0.entry_2 run233_0.entry_4
      run233_0.clean_1 run233_0.clean_2 run233_0.labels_tested run233_0.labels_ok [1, 2, 3, 1, 2, 3]
      5 0 0

/-- The line `12312o*3` on the host 1. -/
def line235_0 : List (Word.Point 4) := [.photon 1, .photon 2, .photon 3, .photon 1, .photon 2, .unit, .external, .photon 3]
/-- **The value of this line in the factor `pauli [1, 2, 3, 1, 2, 3] place 5 j 1 k 0`**, from its run. -/
theorem value235_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host1.num (line235_0.map toLinePoint) ++ run235_0.par_0.ls)) : HostLabels) *
        labelValue d run235_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 1) (hostDots 1) d (.vertex true [1, 2, 3, 1, 2, 3] 5
        1 0) line235_0 :=
  pauli_line (M := Host1.products) (P := run235_0.par_0) (T := run235_0.table)
      (ps := run235_0.parts) (i := 1) (j := 2) (e := 4) (FY := run235_0.FY) (FX := run235_0.FX)
      (qs := run235_0.labels) (Host1.matches_num d) (hostPhotons_spec 1).1 (by decide +kernel) rfl
      run235_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run235_0.reg_zero
      run235_0.tested (by decide +kernel) run235_0.entry_1 run235_0.entry_2 run235_0.entry_4
      run235_0.clean_1 run235_0.clean_2 run235_0.labels_tested run235_0.labels_ok [1, 2, 3, 1, 2, 3]
      5 1 0

/-- The line `1231o2*3` on the host 1. -/
def line235_1 : List (Word.Point 4) := [.photon 1, .photon 2, .photon 3, .photon 1, .unit, .photon 2, .external, .photon 3]
/-- **The value of this line in the factor `pauli [1, 2, 3, 1, 2, 3] place 5 j 1 k 0`**, from its run. -/
theorem value235_1 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host1.num (line235_1.map toLinePoint) ++ run235_1.par_0.ls)) : HostLabels) *
        labelValue d run235_1.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 1) (hostDots 1) d (.vertex true [1, 2, 3, 1, 2, 3] 5
        1 0) line235_1 :=
  pauli_line (M := Host1.products) (P := run235_1.par_0) (T := run235_1.table)
      (ps := run235_1.parts) (i := 1) (j := 2) (e := 4) (FY := run235_1.FY) (FX := run235_1.FX)
      (qs := run235_1.labels) (Host1.matches_num d) (hostPhotons_spec 1).1 (by decide +kernel) rfl
      run235_1.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run235_1.reg_zero
      run235_1.tested (by decide +kernel) run235_1.entry_1 run235_1.entry_2 run235_1.entry_4
      run235_1.clean_1 run235_1.clean_2 run235_1.labels_tested run235_1.labels_ok [1, 2, 3, 1, 2, 3]
      5 1 0

/-- The line `123o12*3` on the host 1. -/
def line235_2 : List (Word.Point 4) := [.photon 1, .photon 2, .photon 3, .unit, .photon 1, .photon 2, .external, .photon 3]
/-- **The value of this line in the factor `pauli [1, 2, 3, 1, 2, 3] place 5 j 1 k 0`**, from its run. -/
theorem value235_2 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host1.num (line235_2.map toLinePoint) ++ run235_2.par_0.ls)) : HostLabels) *
        labelValue d run235_2.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 1) (hostDots 1) d (.vertex true [1, 2, 3, 1, 2, 3] 5
        1 0) line235_2 :=
  pauli_line (M := Host1.products) (P := run235_2.par_0) (T := run235_2.table)
      (ps := run235_2.parts) (i := 1) (j := 2) (e := 4) (FY := run235_2.FY) (FX := run235_2.FX)
      (qs := run235_2.labels) (Host1.matches_num d) (hostPhotons_spec 1).1 (by decide +kernel) rfl
      run235_2.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run235_2.reg_zero
      run235_2.tested (by decide +kernel) run235_2.entry_1 run235_2.entry_2 run235_2.entry_4
      run235_2.clean_1 run235_2.clean_2 run235_2.labels_tested run235_2.labels_ok [1, 2, 3, 1, 2, 3]
      5 1 0

/-- The line `12o312*3` on the host 1. -/
def line235_3 : List (Word.Point 4) := [.photon 1, .photon 2, .unit, .photon 3, .photon 1, .photon 2, .external, .photon 3]
/-- **The value of this line in the factor `pauli [1, 2, 3, 1, 2, 3] place 5 j 1 k 0`**, from its run. -/
theorem value235_3 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host1.num (line235_3.map toLinePoint) ++ run235_3.par_0.ls)) : HostLabels) *
        labelValue d run235_3.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 1) (hostDots 1) d (.vertex true [1, 2, 3, 1, 2, 3] 5
        1 0) line235_3 :=
  pauli_line (M := Host1.products) (P := run235_3.par_0) (T := run235_3.table)
      (ps := run235_3.parts) (i := 1) (j := 2) (e := 4) (FY := run235_3.FY) (FX := run235_3.FX)
      (qs := run235_3.labels) (Host1.matches_num d) (hostPhotons_spec 1).1 (by decide +kernel) rfl
      run235_3.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run235_3.reg_zero
      run235_3.tested (by decide +kernel) run235_3.entry_1 run235_3.entry_2 run235_3.entry_4
      run235_3.clean_1 run235_3.clean_2 run235_3.labels_tested run235_3.labels_ok [1, 2, 3, 1, 2, 3]
      5 1 0

/-- The line `1o2312*3` on the host 1. -/
def line235_4 : List (Word.Point 4) := [.photon 1, .unit, .photon 2, .photon 3, .photon 1, .photon 2, .external, .photon 3]
/-- **The value of this line in the factor `pauli [1, 2, 3, 1, 2, 3] place 5 j 1 k 0`**, from its run. -/
theorem value235_4 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host1.num (line235_4.map toLinePoint) ++ run235_4.par_0.ls)) : HostLabels) *
        labelValue d run235_4.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 1) (hostDots 1) d (.vertex true [1, 2, 3, 1, 2, 3] 5
        1 0) line235_4 :=
  pauli_line (M := Host1.products) (P := run235_4.par_0) (T := run235_4.table)
      (ps := run235_4.parts) (i := 1) (j := 2) (e := 4) (FY := run235_4.FY) (FX := run235_4.FX)
      (qs := run235_4.labels) (Host1.matches_num d) (hostPhotons_spec 1).1 (by decide +kernel) rfl
      run235_4.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run235_4.reg_zero
      run235_4.tested (by decide +kernel) run235_4.entry_1 run235_4.entry_2 run235_4.entry_4
      run235_4.clean_1 run235_4.clean_2 run235_4.labels_tested run235_4.labels_ok [1, 2, 3, 1, 2, 3]
      5 1 0

end QED.FourLoop.GroupV.FactorRuns
