/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.TraceLabels.HostData
public import QED.FourLoop.GroupV.TraceLabels.FactorLines
public import QED.FourLoop.GroupV.FactorRuns.Runs03

/-!
# Values of the lines of factors from their runs, part 03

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

/-- The line `01021o*2` on the host 0. -/
def line104_0 : List (Word.Point 4) := [.photon 0, .photon 1, .photon 0, .photon 2, .photon 1, .unit, .external, .photon 2]
/-- **The value of this line in the factor `pauli [0, 1, 0, 2, 1, 2] place 5 j 1 k 0`**, from its run. -/
theorem value104_0 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2]
        (lineNos Host0.num (line104_0.map toLinePoint) ++ run104_0.par_0.ls)) : HostLabels) *
        labelValue d run104_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [0, 1, 0, 2, 1, 2] 5
        1 0) line104_0 :=
  pauli_line (M := Host0.products) (P := run104_0.par_0) (T := run104_0.table)
      (ps := run104_0.parts) (i := 1) (j := 2) (e := 4) (FY := run104_0.FY) (FX := run104_0.FX)
      (qs := run104_0.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run104_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run104_0.reg_zero
      run104_0.tested (by decide +kernel) run104_0.entry_1 run104_0.entry_2 run104_0.entry_4
      run104_0.clean_1 run104_0.clean_2 run104_0.labels_tested run104_0.labels_ok [0, 1, 0, 2, 1, 2]
      5 1 0

/-- The line `0102o1*2` on the host 0. -/
def line104_1 : List (Word.Point 4) := [.photon 0, .photon 1, .photon 0, .photon 2, .unit, .photon 1, .external, .photon 2]
/-- **The value of this line in the factor `pauli [0, 1, 0, 2, 1, 2] place 5 j 1 k 0`**, from its run. -/
theorem value104_1 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2]
        (lineNos Host0.num (line104_1.map toLinePoint) ++ run104_1.par_0.ls)) : HostLabels) *
        labelValue d run104_1.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [0, 1, 0, 2, 1, 2] 5
        1 0) line104_1 :=
  pauli_line (M := Host0.products) (P := run104_1.par_0) (T := run104_1.table)
      (ps := run104_1.parts) (i := 1) (j := 2) (e := 4) (FY := run104_1.FY) (FX := run104_1.FX)
      (qs := run104_1.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run104_1.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run104_1.reg_zero
      run104_1.tested (by decide +kernel) run104_1.entry_1 run104_1.entry_2 run104_1.entry_4
      run104_1.clean_1 run104_1.clean_2 run104_1.labels_tested run104_1.labels_ok [0, 1, 0, 2, 1, 2]
      5 1 0

/-- The line `010o21*2` on the host 0. -/
def line104_2 : List (Word.Point 4) := [.photon 0, .photon 1, .photon 0, .unit, .photon 2, .photon 1, .external, .photon 2]
/-- **The value of this line in the factor `pauli [0, 1, 0, 2, 1, 2] place 5 j 1 k 0`**, from its run. -/
theorem value104_2 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2]
        (lineNos Host0.num (line104_2.map toLinePoint) ++ run104_2.par_0.ls)) : HostLabels) *
        labelValue d run104_2.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [0, 1, 0, 2, 1, 2] 5
        1 0) line104_2 :=
  pauli_line (M := Host0.products) (P := run104_2.par_0) (T := run104_2.table)
      (ps := run104_2.parts) (i := 1) (j := 2) (e := 4) (FY := run104_2.FY) (FX := run104_2.FX)
      (qs := run104_2.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run104_2.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run104_2.reg_zero
      run104_2.tested (by decide +kernel) run104_2.entry_1 run104_2.entry_2 run104_2.entry_4
      run104_2.clean_1 run104_2.clean_2 run104_2.labels_tested run104_2.labels_ok [0, 1, 0, 2, 1, 2]
      5 1 0

/-- The line `01o021*2` on the host 0. -/
def line104_3 : List (Word.Point 4) := [.photon 0, .photon 1, .unit, .photon 0, .photon 2, .photon 1, .external, .photon 2]
/-- **The value of this line in the factor `pauli [0, 1, 0, 2, 1, 2] place 5 j 1 k 0`**, from its run. -/
theorem value104_3 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2]
        (lineNos Host0.num (line104_3.map toLinePoint) ++ run104_3.par_0.ls)) : HostLabels) *
        labelValue d run104_3.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [0, 1, 0, 2, 1, 2] 5
        1 0) line104_3 :=
  pauli_line (M := Host0.products) (P := run104_3.par_0) (T := run104_3.table)
      (ps := run104_3.parts) (i := 1) (j := 2) (e := 4) (FY := run104_3.FY) (FX := run104_3.FX)
      (qs := run104_3.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run104_3.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run104_3.reg_zero
      run104_3.tested (by decide +kernel) run104_3.entry_1 run104_3.entry_2 run104_3.entry_4
      run104_3.clean_1 run104_3.clean_2 run104_3.labels_tested run104_3.labels_ok [0, 1, 0, 2, 1, 2]
      5 1 0

/-- The line `0o1021*2` on the host 0. -/
def line104_4 : List (Word.Point 4) := [.photon 0, .unit, .photon 1, .photon 0, .photon 2, .photon 1, .external, .photon 2]
/-- **The value of this line in the factor `pauli [0, 1, 0, 2, 1, 2] place 5 j 1 k 0`**, from its run. -/
theorem value104_4 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2]
        (lineNos Host0.num (line104_4.map toLinePoint) ++ run104_4.par_0.ls)) : HostLabels) *
        labelValue d run104_4.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [0, 1, 0, 2, 1, 2] 5
        1 0) line104_4 :=
  pauli_line (M := Host0.products) (P := run104_4.par_0) (T := run104_4.table)
      (ps := run104_4.parts) (i := 1) (j := 2) (e := 4) (FY := run104_4.FY) (FX := run104_4.FX)
      (qs := run104_4.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run104_4.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run104_4.reg_zero
      run104_4.tested (by decide +kernel) run104_4.entry_1 run104_4.entry_2 run104_4.entry_4
      run104_4.clean_1 run104_4.clean_2 run104_4.labels_tested run104_4.labels_ok [0, 1, 0, 2, 1, 2]
      5 1 0

/-- The line `0*1022o1` on the host 0. -/
def line105_0 : List (Word.Point 4) := [.photon 0, .external, .photon 1, .photon 0, .photon 2, .photon 2, .unit, .photon 1]
/-- **The value of this line in the factor `pauli [0, 1, 0, 2, 2, 1] place 1 j 0 k 1`**, from its run. -/
theorem value105_0 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2]
        (lineNos Host0.num (line105_0.map toLinePoint) ++ run105_0.par_0.ls)) : HostLabels) *
        labelValue d run105_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [0, 1, 0, 2, 2, 1] 1
        0 1) line105_0 :=
  pauli_line (M := Host0.products) (P := run105_0.par_0) (T := run105_0.table)
      (ps := run105_0.parts) (i := 1) (j := 2) (e := 4) (FY := run105_0.FY) (FX := run105_0.FX)
      (qs := run105_0.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run105_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run105_0.reg_zero
      run105_0.tested (by decide +kernel) run105_0.entry_1 run105_0.entry_2 run105_0.entry_4
      run105_0.clean_1 run105_0.clean_2 run105_0.labels_tested run105_0.labels_ok [0, 1, 0, 2, 2, 1]
      1 0 1

/-- The line `0*102o21` on the host 0. -/
def line105_1 : List (Word.Point 4) := [.photon 0, .external, .photon 1, .photon 0, .photon 2, .unit, .photon 2, .photon 1]
/-- **The value of this line in the factor `pauli [0, 1, 0, 2, 2, 1] place 1 j 0 k 1`**, from its run. -/
theorem value105_1 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2]
        (lineNos Host0.num (line105_1.map toLinePoint) ++ run105_1.par_0.ls)) : HostLabels) *
        labelValue d run105_1.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [0, 1, 0, 2, 2, 1] 1
        0 1) line105_1 :=
  pauli_line (M := Host0.products) (P := run105_1.par_0) (T := run105_1.table)
      (ps := run105_1.parts) (i := 1) (j := 2) (e := 4) (FY := run105_1.FY) (FX := run105_1.FX)
      (qs := run105_1.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run105_1.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run105_1.reg_zero
      run105_1.tested (by decide +kernel) run105_1.entry_1 run105_1.entry_2 run105_1.entry_4
      run105_1.clean_1 run105_1.clean_2 run105_1.labels_tested run105_1.labels_ok [0, 1, 0, 2, 2, 1]
      1 0 1

/-- The line `0*10o221` on the host 0. -/
def line105_2 : List (Word.Point 4) := [.photon 0, .external, .photon 1, .photon 0, .unit, .photon 2, .photon 2, .photon 1]
/-- **The value of this line in the factor `pauli [0, 1, 0, 2, 2, 1] place 1 j 0 k 1`**, from its run. -/
theorem value105_2 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2]
        (lineNos Host0.num (line105_2.map toLinePoint) ++ run105_2.par_0.ls)) : HostLabels) *
        labelValue d run105_2.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [0, 1, 0, 2, 2, 1] 1
        0 1) line105_2 :=
  pauli_line (M := Host0.products) (P := run105_2.par_0) (T := run105_2.table)
      (ps := run105_2.parts) (i := 1) (j := 2) (e := 4) (FY := run105_2.FY) (FX := run105_2.FX)
      (qs := run105_2.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run105_2.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run105_2.reg_zero
      run105_2.tested (by decide +kernel) run105_2.entry_1 run105_2.entry_2 run105_2.entry_4
      run105_2.clean_1 run105_2.clean_2 run105_2.labels_tested run105_2.labels_ok [0, 1, 0, 2, 2, 1]
      1 0 1

/-- The line `0*1o0221` on the host 0. -/
def line105_3 : List (Word.Point 4) := [.photon 0, .external, .photon 1, .unit, .photon 0, .photon 2, .photon 2, .photon 1]
/-- **The value of this line in the factor `pauli [0, 1, 0, 2, 2, 1] place 1 j 0 k 1`**, from its run. -/
theorem value105_3 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2]
        (lineNos Host0.num (line105_3.map toLinePoint) ++ run105_3.par_0.ls)) : HostLabels) *
        labelValue d run105_3.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [0, 1, 0, 2, 2, 1] 1
        0 1) line105_3 :=
  pauli_line (M := Host0.products) (P := run105_3.par_0) (T := run105_3.table)
      (ps := run105_3.parts) (i := 1) (j := 2) (e := 4) (FY := run105_3.FY) (FX := run105_3.FX)
      (qs := run105_3.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run105_3.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run105_3.reg_zero
      run105_3.tested (by decide +kernel) run105_3.entry_1 run105_3.entry_2 run105_3.entry_4
      run105_3.clean_1 run105_3.clean_2 run105_3.labels_tested run105_3.labels_ok [0, 1, 0, 2, 2, 1]
      1 0 1

/-- The line `0*o10221` on the host 0. -/
def line105_4 : List (Word.Point 4) := [.photon 0, .external, .unit, .photon 1, .photon 0, .photon 2, .photon 2, .photon 1]
/-- **The value of this line in the factor `pauli [0, 1, 0, 2, 2, 1] place 1 j 0 k 1`**, from its run. -/
theorem value105_4 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2]
        (lineNos Host0.num (line105_4.map toLinePoint) ++ run105_4.par_0.ls)) : HostLabels) *
        labelValue d run105_4.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [0, 1, 0, 2, 2, 1] 1
        0 1) line105_4 :=
  pauli_line (M := Host0.products) (P := run105_4.par_0) (T := run105_4.table)
      (ps := run105_4.parts) (i := 1) (j := 2) (e := 4) (FY := run105_4.FY) (FX := run105_4.FX)
      (qs := run105_4.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run105_4.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run105_4.reg_zero
      run105_4.tested (by decide +kernel) run105_4.entry_1 run105_4.entry_2 run105_4.entry_4
      run105_4.clean_1 run105_4.clean_2 run105_4.labels_tested run105_4.labels_ok [0, 1, 0, 2, 2, 1]
      1 0 1

/-- The line `01*022o1` on the host 0. -/
def line107_0 : List (Word.Point 4) := [.photon 0, .photon 1, .external, .photon 0, .photon 2, .photon 2, .unit, .photon 1]
/-- **The value of this line in the factor `pauli [0, 1, 0, 2, 2, 1] place 2 j 0 k 1`**, from its run. -/
theorem value107_0 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2]
        (lineNos Host0.num (line107_0.map toLinePoint) ++ run107_0.par_0.ls)) : HostLabels) *
        labelValue d run107_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [0, 1, 0, 2, 2, 1] 2
        0 1) line107_0 :=
  pauli_line (M := Host0.products) (P := run107_0.par_0) (T := run107_0.table)
      (ps := run107_0.parts) (i := 1) (j := 2) (e := 4) (FY := run107_0.FY) (FX := run107_0.FX)
      (qs := run107_0.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run107_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run107_0.reg_zero
      run107_0.tested (by decide +kernel) run107_0.entry_1 run107_0.entry_2 run107_0.entry_4
      run107_0.clean_1 run107_0.clean_2 run107_0.labels_tested run107_0.labels_ok [0, 1, 0, 2, 2, 1]
      2 0 1

/-- The line `01*02o21` on the host 0. -/
def line107_1 : List (Word.Point 4) := [.photon 0, .photon 1, .external, .photon 0, .photon 2, .unit, .photon 2, .photon 1]
/-- **The value of this line in the factor `pauli [0, 1, 0, 2, 2, 1] place 2 j 0 k 1`**, from its run. -/
theorem value107_1 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2]
        (lineNos Host0.num (line107_1.map toLinePoint) ++ run107_1.par_0.ls)) : HostLabels) *
        labelValue d run107_1.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [0, 1, 0, 2, 2, 1] 2
        0 1) line107_1 :=
  pauli_line (M := Host0.products) (P := run107_1.par_0) (T := run107_1.table)
      (ps := run107_1.parts) (i := 1) (j := 2) (e := 4) (FY := run107_1.FY) (FX := run107_1.FX)
      (qs := run107_1.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run107_1.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run107_1.reg_zero
      run107_1.tested (by decide +kernel) run107_1.entry_1 run107_1.entry_2 run107_1.entry_4
      run107_1.clean_1 run107_1.clean_2 run107_1.labels_tested run107_1.labels_ok [0, 1, 0, 2, 2, 1]
      2 0 1

/-- The line `01*0o221` on the host 0. -/
def line107_2 : List (Word.Point 4) := [.photon 0, .photon 1, .external, .photon 0, .unit, .photon 2, .photon 2, .photon 1]
/-- **The value of this line in the factor `pauli [0, 1, 0, 2, 2, 1] place 2 j 0 k 1`**, from its run. -/
theorem value107_2 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2]
        (lineNos Host0.num (line107_2.map toLinePoint) ++ run107_2.par_0.ls)) : HostLabels) *
        labelValue d run107_2.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [0, 1, 0, 2, 2, 1] 2
        0 1) line107_2 :=
  pauli_line (M := Host0.products) (P := run107_2.par_0) (T := run107_2.table)
      (ps := run107_2.parts) (i := 1) (j := 2) (e := 4) (FY := run107_2.FY) (FX := run107_2.FX)
      (qs := run107_2.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run107_2.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run107_2.reg_zero
      run107_2.tested (by decide +kernel) run107_2.entry_1 run107_2.entry_2 run107_2.entry_4
      run107_2.clean_1 run107_2.clean_2 run107_2.labels_tested run107_2.labels_ok [0, 1, 0, 2, 2, 1]
      2 0 1

/-- The line `01*o0221` on the host 0. -/
def line107_3 : List (Word.Point 4) := [.photon 0, .photon 1, .external, .unit, .photon 0, .photon 2, .photon 2, .photon 1]
/-- **The value of this line in the factor `pauli [0, 1, 0, 2, 2, 1] place 2 j 0 k 1`**, from its run. -/
theorem value107_3 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2]
        (lineNos Host0.num (line107_3.map toLinePoint) ++ run107_3.par_0.ls)) : HostLabels) *
        labelValue d run107_3.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [0, 1, 0, 2, 2, 1] 2
        0 1) line107_3 :=
  pauli_line (M := Host0.products) (P := run107_3.par_0) (T := run107_3.table)
      (ps := run107_3.parts) (i := 1) (j := 2) (e := 4) (FY := run107_3.FY) (FX := run107_3.FX)
      (qs := run107_3.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run107_3.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run107_3.reg_zero
      run107_3.tested (by decide +kernel) run107_3.entry_1 run107_3.entry_2 run107_3.entry_4
      run107_3.clean_1 run107_3.clean_2 run107_3.labels_tested run107_3.labels_ok [0, 1, 0, 2, 2, 1]
      2 0 1

/-- The line `01o*0221` on the host 0. -/
def line108_0 : List (Word.Point 4) := [.photon 0, .photon 1, .unit, .external, .photon 0, .photon 2, .photon 2, .photon 1]
/-- **The value of this line in the factor `pauli [0, 1, 0, 2, 2, 1] place 2 j 1 k 0`**, from its run. -/
theorem value108_0 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2]
        (lineNos Host0.num (line108_0.map toLinePoint) ++ run108_0.par_0.ls)) : HostLabels) *
        labelValue d run108_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [0, 1, 0, 2, 2, 1] 2
        1 0) line108_0 :=
  pauli_line (M := Host0.products) (P := run108_0.par_0) (T := run108_0.table)
      (ps := run108_0.parts) (i := 1) (j := 2) (e := 4) (FY := run108_0.FY) (FX := run108_0.FX)
      (qs := run108_0.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run108_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run108_0.reg_zero
      run108_0.tested (by decide +kernel) run108_0.entry_1 run108_0.entry_2 run108_0.entry_4
      run108_0.clean_1 run108_0.clean_2 run108_0.labels_tested run108_0.labels_ok [0, 1, 0, 2, 2, 1]
      2 1 0

/-- The line `0o1*0221` on the host 0. -/
def line108_1 : List (Word.Point 4) := [.photon 0, .unit, .photon 1, .external, .photon 0, .photon 2, .photon 2, .photon 1]
/-- **The value of this line in the factor `pauli [0, 1, 0, 2, 2, 1] place 2 j 1 k 0`**, from its run. -/
theorem value108_1 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2]
        (lineNos Host0.num (line108_1.map toLinePoint) ++ run108_1.par_0.ls)) : HostLabels) *
        labelValue d run108_1.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [0, 1, 0, 2, 2, 1] 2
        1 0) line108_1 :=
  pauli_line (M := Host0.products) (P := run108_1.par_0) (T := run108_1.table)
      (ps := run108_1.parts) (i := 1) (j := 2) (e := 4) (FY := run108_1.FY) (FX := run108_1.FX)
      (qs := run108_1.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run108_1.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run108_1.reg_zero
      run108_1.tested (by decide +kernel) run108_1.entry_1 run108_1.entry_2 run108_1.entry_4
      run108_1.clean_1 run108_1.clean_2 run108_1.labels_tested run108_1.labels_ok [0, 1, 0, 2, 2, 1]
      2 1 0

end QED.FourLoop.GroupV.FactorRuns
