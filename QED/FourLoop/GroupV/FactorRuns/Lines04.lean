/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.TraceLabels.HostData
public import QED.FourLoop.GroupV.TraceLabels.FactorLines
public import QED.FourLoop.GroupV.FactorRuns.Runs04

/-!
# Values of the lines of factors from their runs, part 04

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

/-- The line `0102*2o1` on the host 0. -/
def line111_0 : List (Word.Point 4) := [.photon 0, .photon 1, .photon 0, .photon 2, .external, .photon 2, .unit, .photon 1]
/-- **The value of this line in the factor `pauli [0, 1, 0, 2, 2, 1] place 4 j 0 k 1`**, from its run. -/
theorem value111_0 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2]
        (lineNos Host0.num (line111_0.map toLinePoint) ++ run111_0.par_0.ls)) : HostLabels) *
        labelValue d run111_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [0, 1, 0, 2, 2, 1] 4
        0 1) line111_0 :=
  pauli_line (M := Host0.products) (P := run111_0.par_0) (T := run111_0.table)
      (ps := run111_0.parts) (i := 1) (j := 2) (e := 4) (FY := run111_0.FY) (FX := run111_0.FX)
      (qs := run111_0.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run111_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run111_0.reg_zero
      run111_0.tested (by decide +kernel) run111_0.entry_1 run111_0.entry_2 run111_0.entry_4
      run111_0.clean_1 run111_0.clean_2 run111_0.labels_tested run111_0.labels_ok [0, 1, 0, 2, 2, 1]
      4 0 1

/-- The line `0102*o21` on the host 0. -/
def line111_1 : List (Word.Point 4) := [.photon 0, .photon 1, .photon 0, .photon 2, .external, .unit, .photon 2, .photon 1]
/-- **The value of this line in the factor `pauli [0, 1, 0, 2, 2, 1] place 4 j 0 k 1`**, from its run. -/
theorem value111_1 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2]
        (lineNos Host0.num (line111_1.map toLinePoint) ++ run111_1.par_0.ls)) : HostLabels) *
        labelValue d run111_1.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [0, 1, 0, 2, 2, 1] 4
        0 1) line111_1 :=
  pauli_line (M := Host0.products) (P := run111_1.par_0) (T := run111_1.table)
      (ps := run111_1.parts) (i := 1) (j := 2) (e := 4) (FY := run111_1.FY) (FX := run111_1.FX)
      (qs := run111_1.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run111_1.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run111_1.reg_zero
      run111_1.tested (by decide +kernel) run111_1.entry_1 run111_1.entry_2 run111_1.entry_4
      run111_1.clean_1 run111_1.clean_2 run111_1.labels_tested run111_1.labels_ok [0, 1, 0, 2, 2, 1]
      4 0 1

/-- The line `0102o*21` on the host 0. -/
def line112_0 : List (Word.Point 4) := [.photon 0, .photon 1, .photon 0, .photon 2, .unit, .external, .photon 2, .photon 1]
/-- **The value of this line in the factor `pauli [0, 1, 0, 2, 2, 1] place 4 j 1 k 0`**, from its run. -/
theorem value112_0 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2]
        (lineNos Host0.num (line112_0.map toLinePoint) ++ run112_0.par_0.ls)) : HostLabels) *
        labelValue d run112_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [0, 1, 0, 2, 2, 1] 4
        1 0) line112_0 :=
  pauli_line (M := Host0.products) (P := run112_0.par_0) (T := run112_0.table)
      (ps := run112_0.parts) (i := 1) (j := 2) (e := 4) (FY := run112_0.FY) (FX := run112_0.FX)
      (qs := run112_0.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run112_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run112_0.reg_zero
      run112_0.tested (by decide +kernel) run112_0.entry_1 run112_0.entry_2 run112_0.entry_4
      run112_0.clean_1 run112_0.clean_2 run112_0.labels_tested run112_0.labels_ok [0, 1, 0, 2, 2, 1]
      4 1 0

/-- The line `010o2*21` on the host 0. -/
def line112_1 : List (Word.Point 4) := [.photon 0, .photon 1, .photon 0, .unit, .photon 2, .external, .photon 2, .photon 1]
/-- **The value of this line in the factor `pauli [0, 1, 0, 2, 2, 1] place 4 j 1 k 0`**, from its run. -/
theorem value112_1 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2]
        (lineNos Host0.num (line112_1.map toLinePoint) ++ run112_1.par_0.ls)) : HostLabels) *
        labelValue d run112_1.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [0, 1, 0, 2, 2, 1] 4
        1 0) line112_1 :=
  pauli_line (M := Host0.products) (P := run112_1.par_0) (T := run112_1.table)
      (ps := run112_1.parts) (i := 1) (j := 2) (e := 4) (FY := run112_1.FY) (FX := run112_1.FX)
      (qs := run112_1.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run112_1.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run112_1.reg_zero
      run112_1.tested (by decide +kernel) run112_1.entry_1 run112_1.entry_2 run112_1.entry_4
      run112_1.clean_1 run112_1.clean_2 run112_1.labels_tested run112_1.labels_ok [0, 1, 0, 2, 2, 1]
      4 1 0

/-- The line `01o02*21` on the host 0. -/
def line112_2 : List (Word.Point 4) := [.photon 0, .photon 1, .unit, .photon 0, .photon 2, .external, .photon 2, .photon 1]
/-- **The value of this line in the factor `pauli [0, 1, 0, 2, 2, 1] place 4 j 1 k 0`**, from its run. -/
theorem value112_2 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2]
        (lineNos Host0.num (line112_2.map toLinePoint) ++ run112_2.par_0.ls)) : HostLabels) *
        labelValue d run112_2.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [0, 1, 0, 2, 2, 1] 4
        1 0) line112_2 :=
  pauli_line (M := Host0.products) (P := run112_2.par_0) (T := run112_2.table)
      (ps := run112_2.parts) (i := 1) (j := 2) (e := 4) (FY := run112_2.FY) (FX := run112_2.FX)
      (qs := run112_2.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run112_2.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run112_2.reg_zero
      run112_2.tested (by decide +kernel) run112_2.entry_1 run112_2.entry_2 run112_2.entry_4
      run112_2.clean_1 run112_2.clean_2 run112_2.labels_tested run112_2.labels_ok [0, 1, 0, 2, 2, 1]
      4 1 0

/-- The line `0o102*21` on the host 0. -/
def line112_3 : List (Word.Point 4) := [.photon 0, .unit, .photon 1, .photon 0, .photon 2, .external, .photon 2, .photon 1]
/-- **The value of this line in the factor `pauli [0, 1, 0, 2, 2, 1] place 4 j 1 k 0`**, from its run. -/
theorem value112_3 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2]
        (lineNos Host0.num (line112_3.map toLinePoint) ++ run112_3.par_0.ls)) : HostLabels) *
        labelValue d run112_3.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [0, 1, 0, 2, 2, 1] 4
        1 0) line112_3 :=
  pauli_line (M := Host0.products) (P := run112_3.par_0) (T := run112_3.table)
      (ps := run112_3.parts) (i := 1) (j := 2) (e := 4) (FY := run112_3.FY) (FX := run112_3.FX)
      (qs := run112_3.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run112_3.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run112_3.reg_zero
      run112_3.tested (by decide +kernel) run112_3.entry_1 run112_3.entry_2 run112_3.entry_4
      run112_3.clean_1 run112_3.clean_2 run112_3.labels_tested run112_3.labels_ok [0, 1, 0, 2, 2, 1]
      4 1 0

/-- The line `01022o*1` on the host 0. -/
def line114_0 : List (Word.Point 4) := [.photon 0, .photon 1, .photon 0, .photon 2, .photon 2, .unit, .external, .photon 1]
/-- **The value of this line in the factor `pauli [0, 1, 0, 2, 2, 1] place 5 j 1 k 0`**, from its run. -/
theorem value114_0 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2]
        (lineNos Host0.num (line114_0.map toLinePoint) ++ run114_0.par_0.ls)) : HostLabels) *
        labelValue d run114_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [0, 1, 0, 2, 2, 1] 5
        1 0) line114_0 :=
  pauli_line (M := Host0.products) (P := run114_0.par_0) (T := run114_0.table)
      (ps := run114_0.parts) (i := 1) (j := 2) (e := 4) (FY := run114_0.FY) (FX := run114_0.FX)
      (qs := run114_0.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run114_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run114_0.reg_zero
      run114_0.tested (by decide +kernel) run114_0.entry_1 run114_0.entry_2 run114_0.entry_4
      run114_0.clean_1 run114_0.clean_2 run114_0.labels_tested run114_0.labels_ok [0, 1, 0, 2, 2, 1]
      5 1 0

/-- The line `0102o2*1` on the host 0. -/
def line114_1 : List (Word.Point 4) := [.photon 0, .photon 1, .photon 0, .photon 2, .unit, .photon 2, .external, .photon 1]
/-- **The value of this line in the factor `pauli [0, 1, 0, 2, 2, 1] place 5 j 1 k 0`**, from its run. -/
theorem value114_1 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2]
        (lineNos Host0.num (line114_1.map toLinePoint) ++ run114_1.par_0.ls)) : HostLabels) *
        labelValue d run114_1.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [0, 1, 0, 2, 2, 1] 5
        1 0) line114_1 :=
  pauli_line (M := Host0.products) (P := run114_1.par_0) (T := run114_1.table)
      (ps := run114_1.parts) (i := 1) (j := 2) (e := 4) (FY := run114_1.FY) (FX := run114_1.FX)
      (qs := run114_1.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run114_1.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run114_1.reg_zero
      run114_1.tested (by decide +kernel) run114_1.entry_1 run114_1.entry_2 run114_1.entry_4
      run114_1.clean_1 run114_1.clean_2 run114_1.labels_tested run114_1.labels_ok [0, 1, 0, 2, 2, 1]
      5 1 0

/-- The line `010o22*1` on the host 0. -/
def line114_2 : List (Word.Point 4) := [.photon 0, .photon 1, .photon 0, .unit, .photon 2, .photon 2, .external, .photon 1]
/-- **The value of this line in the factor `pauli [0, 1, 0, 2, 2, 1] place 5 j 1 k 0`**, from its run. -/
theorem value114_2 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2]
        (lineNos Host0.num (line114_2.map toLinePoint) ++ run114_2.par_0.ls)) : HostLabels) *
        labelValue d run114_2.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [0, 1, 0, 2, 2, 1] 5
        1 0) line114_2 :=
  pauli_line (M := Host0.products) (P := run114_2.par_0) (T := run114_2.table)
      (ps := run114_2.parts) (i := 1) (j := 2) (e := 4) (FY := run114_2.FY) (FX := run114_2.FX)
      (qs := run114_2.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run114_2.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run114_2.reg_zero
      run114_2.tested (by decide +kernel) run114_2.entry_1 run114_2.entry_2 run114_2.entry_4
      run114_2.clean_1 run114_2.clean_2 run114_2.labels_tested run114_2.labels_ok [0, 1, 0, 2, 2, 1]
      5 1 0

/-- The line `01o022*1` on the host 0. -/
def line114_3 : List (Word.Point 4) := [.photon 0, .photon 1, .unit, .photon 0, .photon 2, .photon 2, .external, .photon 1]
/-- **The value of this line in the factor `pauli [0, 1, 0, 2, 2, 1] place 5 j 1 k 0`**, from its run. -/
theorem value114_3 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2]
        (lineNos Host0.num (line114_3.map toLinePoint) ++ run114_3.par_0.ls)) : HostLabels) *
        labelValue d run114_3.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [0, 1, 0, 2, 2, 1] 5
        1 0) line114_3 :=
  pauli_line (M := Host0.products) (P := run114_3.par_0) (T := run114_3.table)
      (ps := run114_3.parts) (i := 1) (j := 2) (e := 4) (FY := run114_3.FY) (FX := run114_3.FX)
      (qs := run114_3.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run114_3.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run114_3.reg_zero
      run114_3.tested (by decide +kernel) run114_3.entry_1 run114_3.entry_2 run114_3.entry_4
      run114_3.clean_1 run114_3.clean_2 run114_3.labels_tested run114_3.labels_ok [0, 1, 0, 2, 2, 1]
      5 1 0

/-- The line `0o1022*1` on the host 0. -/
def line114_4 : List (Word.Point 4) := [.photon 0, .unit, .photon 1, .photon 0, .photon 2, .photon 2, .external, .photon 1]
/-- **The value of this line in the factor `pauli [0, 1, 0, 2, 2, 1] place 5 j 1 k 0`**, from its run. -/
theorem value114_4 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2]
        (lineNos Host0.num (line114_4.map toLinePoint) ++ run114_4.par_0.ls)) : HostLabels) *
        labelValue d run114_4.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [0, 1, 0, 2, 2, 1] 5
        1 0) line114_4 :=
  pauli_line (M := Host0.products) (P := run114_4.par_0) (T := run114_4.table)
      (ps := run114_4.parts) (i := 1) (j := 2) (e := 4) (FY := run114_4.FY) (FX := run114_4.FX)
      (qs := run114_4.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run114_4.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run114_4.reg_zero
      run114_4.tested (by decide +kernel) run114_4.entry_1 run114_4.entry_2 run114_4.entry_4
      run114_4.clean_1 run114_4.clean_2 run114_4.labels_tested run114_4.labels_ok [0, 1, 0, 2, 2, 1]
      5 1 0

/-- The line `0*11o0` on the host 0. -/
def line115_0 : List (Word.Point 4) := [.photon 0, .external, .photon 1, .photon 1, .unit, .photon 0]
/-- **The value of this line in the factor `pauli [0, 1, 1, 0] place 1 j 0 k 1`**, from its run. -/
theorem value115_0 (d : ℝ) :
    (monomial (baseExponents [0, 1]
        (lineNos Host0.num (line115_0.map toLinePoint) ++ run115_0.par_0.ls)) : HostLabels) *
        labelValue d run115_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [0, 1, 1, 0] 1 0 1)
        line115_0 :=
  pauli_line (M := Host0.products) (P := run115_0.par_0) (T := run115_0.table)
      (ps := run115_0.parts) (i := 1) (j := 2) (e := 4) (FY := run115_0.FY) (FX := run115_0.FX)
      (qs := run115_0.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run115_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run115_0.reg_zero
      run115_0.tested (by decide +kernel) run115_0.entry_1 run115_0.entry_2 run115_0.entry_4
      run115_0.clean_1 run115_0.clean_2 run115_0.labels_tested run115_0.labels_ok [0, 1, 1, 0] 1 0 1

/-- The line `0*1o10` on the host 0. -/
def line115_1 : List (Word.Point 4) := [.photon 0, .external, .photon 1, .unit, .photon 1, .photon 0]
/-- **The value of this line in the factor `pauli [0, 1, 1, 0] place 1 j 0 k 1`**, from its run. -/
theorem value115_1 (d : ℝ) :
    (monomial (baseExponents [0, 1]
        (lineNos Host0.num (line115_1.map toLinePoint) ++ run115_1.par_0.ls)) : HostLabels) *
        labelValue d run115_1.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [0, 1, 1, 0] 1 0 1)
        line115_1 :=
  pauli_line (M := Host0.products) (P := run115_1.par_0) (T := run115_1.table)
      (ps := run115_1.parts) (i := 1) (j := 2) (e := 4) (FY := run115_1.FY) (FX := run115_1.FX)
      (qs := run115_1.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run115_1.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run115_1.reg_zero
      run115_1.tested (by decide +kernel) run115_1.entry_1 run115_1.entry_2 run115_1.entry_4
      run115_1.clean_1 run115_1.clean_2 run115_1.labels_tested run115_1.labels_ok [0, 1, 1, 0] 1 0 1

/-- The line `0*o110` on the host 0. -/
def line115_2 : List (Word.Point 4) := [.photon 0, .external, .unit, .photon 1, .photon 1, .photon 0]
/-- **The value of this line in the factor `pauli [0, 1, 1, 0] place 1 j 0 k 1`**, from its run. -/
theorem value115_2 (d : ℝ) :
    (monomial (baseExponents [0, 1]
        (lineNos Host0.num (line115_2.map toLinePoint) ++ run115_2.par_0.ls)) : HostLabels) *
        labelValue d run115_2.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [0, 1, 1, 0] 1 0 1)
        line115_2 :=
  pauli_line (M := Host0.products) (P := run115_2.par_0) (T := run115_2.table)
      (ps := run115_2.parts) (i := 1) (j := 2) (e := 4) (FY := run115_2.FY) (FX := run115_2.FX)
      (qs := run115_2.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run115_2.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run115_2.reg_zero
      run115_2.tested (by decide +kernel) run115_2.entry_1 run115_2.entry_2 run115_2.entry_4
      run115_2.clean_1 run115_2.clean_2 run115_2.labels_tested run115_2.labels_ok [0, 1, 1, 0] 1 0 1

/-- The line `0*11oo0` on the host 0. -/
def line116_0 : List (Word.Point 4) := [.photon 0, .external, .photon 1, .photon 1, .unit, .unit, .photon 0]
/-- **The value of this line in the factor `pauli [0, 1, 1, 0] place 1 j 0 k 2`**, from its run. -/
theorem value116_0 (d : ℝ) :
    (monomial (baseExponents [0, 1]
        (lineNos Host0.num (line116_0.map toLinePoint) ++ run116_0.par_0.ls)) : HostLabels) *
        labelValue d run116_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [0, 1, 1, 0] 1 0 2)
        line116_0 :=
  pauli_line (M := Host0.products) (P := run116_0.par_0) (T := run116_0.table)
      (ps := run116_0.parts) (i := 1) (j := 2) (e := 4) (FY := run116_0.FY) (FX := run116_0.FX)
      (qs := run116_0.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run116_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run116_0.reg_zero
      run116_0.tested (by decide +kernel) run116_0.entry_1 run116_0.entry_2 run116_0.entry_4
      run116_0.clean_1 run116_0.clean_2 run116_0.labels_tested run116_0.labels_ok [0, 1, 1, 0] 1 0 2

/-- The line `0*1o1o0` on the host 0. -/
def line116_1 : List (Word.Point 4) := [.photon 0, .external, .photon 1, .unit, .photon 1, .unit, .photon 0]
/-- **The value of this line in the factor `pauli [0, 1, 1, 0] place 1 j 0 k 2`**, from its run. -/
theorem value116_1 (d : ℝ) :
    (monomial (baseExponents [0, 1]
        (lineNos Host0.num (line116_1.map toLinePoint) ++ run116_1.par_0.ls)) : HostLabels) *
        labelValue d run116_1.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [0, 1, 1, 0] 1 0 2)
        line116_1 :=
  pauli_line (M := Host0.products) (P := run116_1.par_0) (T := run116_1.table)
      (ps := run116_1.parts) (i := 1) (j := 2) (e := 4) (FY := run116_1.FY) (FX := run116_1.FX)
      (qs := run116_1.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run116_1.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run116_1.reg_zero
      run116_1.tested (by decide +kernel) run116_1.entry_1 run116_1.entry_2 run116_1.entry_4
      run116_1.clean_1 run116_1.clean_2 run116_1.labels_tested run116_1.labels_ok [0, 1, 1, 0] 1 0 2

/-- The line `0*1oo10` on the host 0. -/
def line116_2 : List (Word.Point 4) := [.photon 0, .external, .photon 1, .unit, .unit, .photon 1, .photon 0]
/-- **The value of this line in the factor `pauli [0, 1, 1, 0] place 1 j 0 k 2`**, from its run. -/
theorem value116_2 (d : ℝ) :
    (monomial (baseExponents [0, 1]
        (lineNos Host0.num (line116_2.map toLinePoint) ++ run116_2.par_0.ls)) : HostLabels) *
        labelValue d run116_2.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [0, 1, 1, 0] 1 0 2)
        line116_2 :=
  pauli_line (M := Host0.products) (P := run116_2.par_0) (T := run116_2.table)
      (ps := run116_2.parts) (i := 1) (j := 2) (e := 4) (FY := run116_2.FY) (FX := run116_2.FX)
      (qs := run116_2.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run116_2.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run116_2.reg_zero
      run116_2.tested (by decide +kernel) run116_2.entry_1 run116_2.entry_2 run116_2.entry_4
      run116_2.clean_1 run116_2.clean_2 run116_2.labels_tested run116_2.labels_ok [0, 1, 1, 0] 1 0 2

/-- The line `0*o11o0` on the host 0. -/
def line116_3 : List (Word.Point 4) := [.photon 0, .external, .unit, .photon 1, .photon 1, .unit, .photon 0]
/-- **The value of this line in the factor `pauli [0, 1, 1, 0] place 1 j 0 k 2`**, from its run. -/
theorem value116_3 (d : ℝ) :
    (monomial (baseExponents [0, 1]
        (lineNos Host0.num (line116_3.map toLinePoint) ++ run116_3.par_0.ls)) : HostLabels) *
        labelValue d run116_3.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [0, 1, 1, 0] 1 0 2)
        line116_3 :=
  pauli_line (M := Host0.products) (P := run116_3.par_0) (T := run116_3.table)
      (ps := run116_3.parts) (i := 1) (j := 2) (e := 4) (FY := run116_3.FY) (FX := run116_3.FX)
      (qs := run116_3.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run116_3.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run116_3.reg_zero
      run116_3.tested (by decide +kernel) run116_3.entry_1 run116_3.entry_2 run116_3.entry_4
      run116_3.clean_1 run116_3.clean_2 run116_3.labels_tested run116_3.labels_ok [0, 1, 1, 0] 1 0 2

/-- The line `0*o1o10` on the host 0. -/
def line116_4 : List (Word.Point 4) := [.photon 0, .external, .unit, .photon 1, .unit, .photon 1, .photon 0]
/-- **The value of this line in the factor `pauli [0, 1, 1, 0] place 1 j 0 k 2`**, from its run. -/
theorem value116_4 (d : ℝ) :
    (monomial (baseExponents [0, 1]
        (lineNos Host0.num (line116_4.map toLinePoint) ++ run116_4.par_0.ls)) : HostLabels) *
        labelValue d run116_4.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [0, 1, 1, 0] 1 0 2)
        line116_4 :=
  pauli_line (M := Host0.products) (P := run116_4.par_0) (T := run116_4.table)
      (ps := run116_4.parts) (i := 1) (j := 2) (e := 4) (FY := run116_4.FY) (FX := run116_4.FX)
      (qs := run116_4.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run116_4.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run116_4.reg_zero
      run116_4.tested (by decide +kernel) run116_4.entry_1 run116_4.entry_2 run116_4.entry_4
      run116_4.clean_1 run116_4.clean_2 run116_4.labels_tested run116_4.labels_ok [0, 1, 1, 0] 1 0 2

/-- The line `0*oo110` on the host 0. -/
def line116_5 : List (Word.Point 4) := [.photon 0, .external, .unit, .unit, .photon 1, .photon 1, .photon 0]
/-- **The value of this line in the factor `pauli [0, 1, 1, 0] place 1 j 0 k 2`**, from its run. -/
theorem value116_5 (d : ℝ) :
    (monomial (baseExponents [0, 1]
        (lineNos Host0.num (line116_5.map toLinePoint) ++ run116_5.par_0.ls)) : HostLabels) *
        labelValue d run116_5.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [0, 1, 1, 0] 1 0 2)
        line116_5 :=
  pauli_line (M := Host0.products) (P := run116_5.par_0) (T := run116_5.table)
      (ps := run116_5.parts) (i := 1) (j := 2) (e := 4) (FY := run116_5.FY) (FX := run116_5.FX)
      (qs := run116_5.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run116_5.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run116_5.reg_zero
      run116_5.tested (by decide +kernel) run116_5.entry_1 run116_5.entry_2 run116_5.entry_4
      run116_5.clean_1 run116_5.clean_2 run116_5.labels_tested run116_5.labels_ok [0, 1, 1, 0] 1 0 2

/-- The line `01*1o0` on the host 0. -/
def line120_0 : List (Word.Point 4) := [.photon 0, .photon 1, .external, .photon 1, .unit, .photon 0]
/-- **The value of this line in the factor `pauli [0, 1, 1, 0] place 2 j 0 k 1`**, from its run. -/
theorem value120_0 (d : ℝ) :
    (monomial (baseExponents [0, 1]
        (lineNos Host0.num (line120_0.map toLinePoint) ++ run120_0.par_0.ls)) : HostLabels) *
        labelValue d run120_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [0, 1, 1, 0] 2 0 1)
        line120_0 :=
  pauli_line (M := Host0.products) (P := run120_0.par_0) (T := run120_0.table)
      (ps := run120_0.parts) (i := 1) (j := 2) (e := 4) (FY := run120_0.FY) (FX := run120_0.FX)
      (qs := run120_0.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run120_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run120_0.reg_zero
      run120_0.tested (by decide +kernel) run120_0.entry_1 run120_0.entry_2 run120_0.entry_4
      run120_0.clean_1 run120_0.clean_2 run120_0.labels_tested run120_0.labels_ok [0, 1, 1, 0] 2 0 1

/-- The line `01*o10` on the host 0. -/
def line120_1 : List (Word.Point 4) := [.photon 0, .photon 1, .external, .unit, .photon 1, .photon 0]
/-- **The value of this line in the factor `pauli [0, 1, 1, 0] place 2 j 0 k 1`**, from its run. -/
theorem value120_1 (d : ℝ) :
    (monomial (baseExponents [0, 1]
        (lineNos Host0.num (line120_1.map toLinePoint) ++ run120_1.par_0.ls)) : HostLabels) *
        labelValue d run120_1.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [0, 1, 1, 0] 2 0 1)
        line120_1 :=
  pauli_line (M := Host0.products) (P := run120_1.par_0) (T := run120_1.table)
      (ps := run120_1.parts) (i := 1) (j := 2) (e := 4) (FY := run120_1.FY) (FX := run120_1.FX)
      (qs := run120_1.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run120_1.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run120_1.reg_zero
      run120_1.tested (by decide +kernel) run120_1.entry_1 run120_1.entry_2 run120_1.entry_4
      run120_1.clean_1 run120_1.clean_2 run120_1.labels_tested run120_1.labels_ok [0, 1, 1, 0] 2 0 1

/-- The line `01*1oo0` on the host 0. -/
def line121_0 : List (Word.Point 4) := [.photon 0, .photon 1, .external, .photon 1, .unit, .unit, .photon 0]
/-- **The value of this line in the factor `pauli [0, 1, 1, 0] place 2 j 0 k 2`**, from its run. -/
theorem value121_0 (d : ℝ) :
    (monomial (baseExponents [0, 1]
        (lineNos Host0.num (line121_0.map toLinePoint) ++ run121_0.par_0.ls)) : HostLabels) *
        labelValue d run121_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [0, 1, 1, 0] 2 0 2)
        line121_0 :=
  pauli_line (M := Host0.products) (P := run121_0.par_0) (T := run121_0.table)
      (ps := run121_0.parts) (i := 1) (j := 2) (e := 4) (FY := run121_0.FY) (FX := run121_0.FX)
      (qs := run121_0.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run121_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run121_0.reg_zero
      run121_0.tested (by decide +kernel) run121_0.entry_1 run121_0.entry_2 run121_0.entry_4
      run121_0.clean_1 run121_0.clean_2 run121_0.labels_tested run121_0.labels_ok [0, 1, 1, 0] 2 0 2

/-- The line `01*o1o0` on the host 0. -/
def line121_1 : List (Word.Point 4) := [.photon 0, .photon 1, .external, .unit, .photon 1, .unit, .photon 0]
/-- **The value of this line in the factor `pauli [0, 1, 1, 0] place 2 j 0 k 2`**, from its run. -/
theorem value121_1 (d : ℝ) :
    (monomial (baseExponents [0, 1]
        (lineNos Host0.num (line121_1.map toLinePoint) ++ run121_1.par_0.ls)) : HostLabels) *
        labelValue d run121_1.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [0, 1, 1, 0] 2 0 2)
        line121_1 :=
  pauli_line (M := Host0.products) (P := run121_1.par_0) (T := run121_1.table)
      (ps := run121_1.parts) (i := 1) (j := 2) (e := 4) (FY := run121_1.FY) (FX := run121_1.FX)
      (qs := run121_1.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run121_1.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run121_1.reg_zero
      run121_1.tested (by decide +kernel) run121_1.entry_1 run121_1.entry_2 run121_1.entry_4
      run121_1.clean_1 run121_1.clean_2 run121_1.labels_tested run121_1.labels_ok [0, 1, 1, 0] 2 0 2

/-- The line `01*oo10` on the host 0. -/
def line121_2 : List (Word.Point 4) := [.photon 0, .photon 1, .external, .unit, .unit, .photon 1, .photon 0]
/-- **The value of this line in the factor `pauli [0, 1, 1, 0] place 2 j 0 k 2`**, from its run. -/
theorem value121_2 (d : ℝ) :
    (monomial (baseExponents [0, 1]
        (lineNos Host0.num (line121_2.map toLinePoint) ++ run121_2.par_0.ls)) : HostLabels) *
        labelValue d run121_2.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [0, 1, 1, 0] 2 0 2)
        line121_2 :=
  pauli_line (M := Host0.products) (P := run121_2.par_0) (T := run121_2.table)
      (ps := run121_2.parts) (i := 1) (j := 2) (e := 4) (FY := run121_2.FY) (FX := run121_2.FX)
      (qs := run121_2.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run121_2.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run121_2.reg_zero
      run121_2.tested (by decide +kernel) run121_2.entry_1 run121_2.entry_2 run121_2.entry_4
      run121_2.clean_1 run121_2.clean_2 run121_2.labels_tested run121_2.labels_ok [0, 1, 1, 0] 2 0 2

/-- The line `01o*10` on the host 0. -/
def line122_0 : List (Word.Point 4) := [.photon 0, .photon 1, .unit, .external, .photon 1, .photon 0]
/-- **The value of this line in the factor `pauli [0, 1, 1, 0] place 2 j 1 k 0`**, from its run. -/
theorem value122_0 (d : ℝ) :
    (monomial (baseExponents [0, 1]
        (lineNos Host0.num (line122_0.map toLinePoint) ++ run122_0.par_0.ls)) : HostLabels) *
        labelValue d run122_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [0, 1, 1, 0] 2 1 0)
        line122_0 :=
  pauli_line (M := Host0.products) (P := run122_0.par_0) (T := run122_0.table)
      (ps := run122_0.parts) (i := 1) (j := 2) (e := 4) (FY := run122_0.FY) (FX := run122_0.FX)
      (qs := run122_0.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run122_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run122_0.reg_zero
      run122_0.tested (by decide +kernel) run122_0.entry_1 run122_0.entry_2 run122_0.entry_4
      run122_0.clean_1 run122_0.clean_2 run122_0.labels_tested run122_0.labels_ok [0, 1, 1, 0] 2 1 0

/-- The line `0o1*10` on the host 0. -/
def line122_1 : List (Word.Point 4) := [.photon 0, .unit, .photon 1, .external, .photon 1, .photon 0]
/-- **The value of this line in the factor `pauli [0, 1, 1, 0] place 2 j 1 k 0`**, from its run. -/
theorem value122_1 (d : ℝ) :
    (monomial (baseExponents [0, 1]
        (lineNos Host0.num (line122_1.map toLinePoint) ++ run122_1.par_0.ls)) : HostLabels) *
        labelValue d run122_1.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [0, 1, 1, 0] 2 1 0)
        line122_1 :=
  pauli_line (M := Host0.products) (P := run122_1.par_0) (T := run122_1.table)
      (ps := run122_1.parts) (i := 1) (j := 2) (e := 4) (FY := run122_1.FY) (FX := run122_1.FX)
      (qs := run122_1.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run122_1.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run122_1.reg_zero
      run122_1.tested (by decide +kernel) run122_1.entry_1 run122_1.entry_2 run122_1.entry_4
      run122_1.clean_1 run122_1.clean_2 run122_1.labels_tested run122_1.labels_ok [0, 1, 1, 0] 2 1 0

/-- The line `01o*1o0` on the host 0. -/
def line123_0 : List (Word.Point 4) := [.photon 0, .photon 1, .unit, .external, .photon 1, .unit, .photon 0]
/-- **The value of this line in the factor `pauli [0, 1, 1, 0] place 2 j 1 k 1`**, from its run. -/
theorem value123_0 (d : ℝ) :
    (monomial (baseExponents [0, 1]
        (lineNos Host0.num (line123_0.map toLinePoint) ++ run123_0.par_0.ls)) : HostLabels) *
        labelValue d run123_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [0, 1, 1, 0] 2 1 1)
        line123_0 :=
  pauli_line (M := Host0.products) (P := run123_0.par_0) (T := run123_0.table)
      (ps := run123_0.parts) (i := 1) (j := 2) (e := 4) (FY := run123_0.FY) (FX := run123_0.FX)
      (qs := run123_0.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run123_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run123_0.reg_zero
      run123_0.tested (by decide +kernel) run123_0.entry_1 run123_0.entry_2 run123_0.entry_4
      run123_0.clean_1 run123_0.clean_2 run123_0.labels_tested run123_0.labels_ok [0, 1, 1, 0] 2 1 1

/-- The line `01o*o10` on the host 0. -/
def line123_1 : List (Word.Point 4) := [.photon 0, .photon 1, .unit, .external, .unit, .photon 1, .photon 0]
/-- **The value of this line in the factor `pauli [0, 1, 1, 0] place 2 j 1 k 1`**, from its run. -/
theorem value123_1 (d : ℝ) :
    (monomial (baseExponents [0, 1]
        (lineNos Host0.num (line123_1.map toLinePoint) ++ run123_1.par_0.ls)) : HostLabels) *
        labelValue d run123_1.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [0, 1, 1, 0] 2 1 1)
        line123_1 :=
  pauli_line (M := Host0.products) (P := run123_1.par_0) (T := run123_1.table)
      (ps := run123_1.parts) (i := 1) (j := 2) (e := 4) (FY := run123_1.FY) (FX := run123_1.FX)
      (qs := run123_1.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run123_1.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run123_1.reg_zero
      run123_1.tested (by decide +kernel) run123_1.entry_1 run123_1.entry_2 run123_1.entry_4
      run123_1.clean_1 run123_1.clean_2 run123_1.labels_tested run123_1.labels_ok [0, 1, 1, 0] 2 1 1

/-- The line `0o1*1o0` on the host 0. -/
def line123_2 : List (Word.Point 4) := [.photon 0, .unit, .photon 1, .external, .photon 1, .unit, .photon 0]
/-- **The value of this line in the factor `pauli [0, 1, 1, 0] place 2 j 1 k 1`**, from its run. -/
theorem value123_2 (d : ℝ) :
    (monomial (baseExponents [0, 1]
        (lineNos Host0.num (line123_2.map toLinePoint) ++ run123_2.par_0.ls)) : HostLabels) *
        labelValue d run123_2.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [0, 1, 1, 0] 2 1 1)
        line123_2 :=
  pauli_line (M := Host0.products) (P := run123_2.par_0) (T := run123_2.table)
      (ps := run123_2.parts) (i := 1) (j := 2) (e := 4) (FY := run123_2.FY) (FX := run123_2.FX)
      (qs := run123_2.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run123_2.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run123_2.reg_zero
      run123_2.tested (by decide +kernel) run123_2.entry_1 run123_2.entry_2 run123_2.entry_4
      run123_2.clean_1 run123_2.clean_2 run123_2.labels_tested run123_2.labels_ok [0, 1, 1, 0] 2 1 1

/-- The line `0o1*o10` on the host 0. -/
def line123_3 : List (Word.Point 4) := [.photon 0, .unit, .photon 1, .external, .unit, .photon 1, .photon 0]
/-- **The value of this line in the factor `pauli [0, 1, 1, 0] place 2 j 1 k 1`**, from its run. -/
theorem value123_3 (d : ℝ) :
    (monomial (baseExponents [0, 1]
        (lineNos Host0.num (line123_3.map toLinePoint) ++ run123_3.par_0.ls)) : HostLabels) *
        labelValue d run123_3.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [0, 1, 1, 0] 2 1 1)
        line123_3 :=
  pauli_line (M := Host0.products) (P := run123_3.par_0) (T := run123_3.table)
      (ps := run123_3.parts) (i := 1) (j := 2) (e := 4) (FY := run123_3.FY) (FX := run123_3.FX)
      (qs := run123_3.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run123_3.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run123_3.reg_zero
      run123_3.tested (by decide +kernel) run123_3.entry_1 run123_3.entry_2 run123_3.entry_4
      run123_3.clean_1 run123_3.clean_2 run123_3.labels_tested run123_3.labels_ok [0, 1, 1, 0] 2 1 1

/-- The line `01oo*10` on the host 0. -/
def line124_0 : List (Word.Point 4) := [.photon 0, .photon 1, .unit, .unit, .external, .photon 1, .photon 0]
/-- **The value of this line in the factor `pauli [0, 1, 1, 0] place 2 j 2 k 0`**, from its run. -/
theorem value124_0 (d : ℝ) :
    (monomial (baseExponents [0, 1]
        (lineNos Host0.num (line124_0.map toLinePoint) ++ run124_0.par_0.ls)) : HostLabels) *
        labelValue d run124_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [0, 1, 1, 0] 2 2 0)
        line124_0 :=
  pauli_line (M := Host0.products) (P := run124_0.par_0) (T := run124_0.table)
      (ps := run124_0.parts) (i := 1) (j := 2) (e := 4) (FY := run124_0.FY) (FX := run124_0.FX)
      (qs := run124_0.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run124_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run124_0.reg_zero
      run124_0.tested (by decide +kernel) run124_0.entry_1 run124_0.entry_2 run124_0.entry_4
      run124_0.clean_1 run124_0.clean_2 run124_0.labels_tested run124_0.labels_ok [0, 1, 1, 0] 2 2 0

/-- The line `0o1o*10` on the host 0. -/
def line124_1 : List (Word.Point 4) := [.photon 0, .unit, .photon 1, .unit, .external, .photon 1, .photon 0]
/-- **The value of this line in the factor `pauli [0, 1, 1, 0] place 2 j 2 k 0`**, from its run. -/
theorem value124_1 (d : ℝ) :
    (monomial (baseExponents [0, 1]
        (lineNos Host0.num (line124_1.map toLinePoint) ++ run124_1.par_0.ls)) : HostLabels) *
        labelValue d run124_1.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [0, 1, 1, 0] 2 2 0)
        line124_1 :=
  pauli_line (M := Host0.products) (P := run124_1.par_0) (T := run124_1.table)
      (ps := run124_1.parts) (i := 1) (j := 2) (e := 4) (FY := run124_1.FY) (FX := run124_1.FX)
      (qs := run124_1.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run124_1.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run124_1.reg_zero
      run124_1.tested (by decide +kernel) run124_1.entry_1 run124_1.entry_2 run124_1.entry_4
      run124_1.clean_1 run124_1.clean_2 run124_1.labels_tested run124_1.labels_ok [0, 1, 1, 0] 2 2 0

/-- The line `0oo1*10` on the host 0. -/
def line124_2 : List (Word.Point 4) := [.photon 0, .unit, .unit, .photon 1, .external, .photon 1, .photon 0]
/-- **The value of this line in the factor `pauli [0, 1, 1, 0] place 2 j 2 k 0`**, from its run. -/
theorem value124_2 (d : ℝ) :
    (monomial (baseExponents [0, 1]
        (lineNos Host0.num (line124_2.map toLinePoint) ++ run124_2.par_0.ls)) : HostLabels) *
        labelValue d run124_2.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [0, 1, 1, 0] 2 2 0)
        line124_2 :=
  pauli_line (M := Host0.products) (P := run124_2.par_0) (T := run124_2.table)
      (ps := run124_2.parts) (i := 1) (j := 2) (e := 4) (FY := run124_2.FY) (FX := run124_2.FX)
      (qs := run124_2.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run124_2.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run124_2.reg_zero
      run124_2.tested (by decide +kernel) run124_2.entry_1 run124_2.entry_2 run124_2.entry_4
      run124_2.clean_1 run124_2.clean_2 run124_2.labels_tested run124_2.labels_ok [0, 1, 1, 0] 2 2 0

/-- The line `011o*0` on the host 0. -/
def line127_0 : List (Word.Point 4) := [.photon 0, .photon 1, .photon 1, .unit, .external, .photon 0]
/-- **The value of this line in the factor `pauli [0, 1, 1, 0] place 3 j 1 k 0`**, from its run. -/
theorem value127_0 (d : ℝ) :
    (monomial (baseExponents [0, 1]
        (lineNos Host0.num (line127_0.map toLinePoint) ++ run127_0.par_0.ls)) : HostLabels) *
        labelValue d run127_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [0, 1, 1, 0] 3 1 0)
        line127_0 :=
  pauli_line (M := Host0.products) (P := run127_0.par_0) (T := run127_0.table)
      (ps := run127_0.parts) (i := 1) (j := 2) (e := 4) (FY := run127_0.FY) (FX := run127_0.FX)
      (qs := run127_0.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run127_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run127_0.reg_zero
      run127_0.tested (by decide +kernel) run127_0.entry_1 run127_0.entry_2 run127_0.entry_4
      run127_0.clean_1 run127_0.clean_2 run127_0.labels_tested run127_0.labels_ok [0, 1, 1, 0] 3 1 0

/-- The line `01o1*0` on the host 0. -/
def line127_1 : List (Word.Point 4) := [.photon 0, .photon 1, .unit, .photon 1, .external, .photon 0]
/-- **The value of this line in the factor `pauli [0, 1, 1, 0] place 3 j 1 k 0`**, from its run. -/
theorem value127_1 (d : ℝ) :
    (monomial (baseExponents [0, 1]
        (lineNos Host0.num (line127_1.map toLinePoint) ++ run127_1.par_0.ls)) : HostLabels) *
        labelValue d run127_1.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [0, 1, 1, 0] 3 1 0)
        line127_1 :=
  pauli_line (M := Host0.products) (P := run127_1.par_0) (T := run127_1.table)
      (ps := run127_1.parts) (i := 1) (j := 2) (e := 4) (FY := run127_1.FY) (FX := run127_1.FX)
      (qs := run127_1.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run127_1.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run127_1.reg_zero
      run127_1.tested (by decide +kernel) run127_1.entry_1 run127_1.entry_2 run127_1.entry_4
      run127_1.clean_1 run127_1.clean_2 run127_1.labels_tested run127_1.labels_ok [0, 1, 1, 0] 3 1 0

/-- The line `0o11*0` on the host 0. -/
def line127_2 : List (Word.Point 4) := [.photon 0, .unit, .photon 1, .photon 1, .external, .photon 0]
/-- **The value of this line in the factor `pauli [0, 1, 1, 0] place 3 j 1 k 0`**, from its run. -/
theorem value127_2 (d : ℝ) :
    (monomial (baseExponents [0, 1]
        (lineNos Host0.num (line127_2.map toLinePoint) ++ run127_2.par_0.ls)) : HostLabels) *
        labelValue d run127_2.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [0, 1, 1, 0] 3 1 0)
        line127_2 :=
  pauli_line (M := Host0.products) (P := run127_2.par_0) (T := run127_2.table)
      (ps := run127_2.parts) (i := 1) (j := 2) (e := 4) (FY := run127_2.FY) (FX := run127_2.FX)
      (qs := run127_2.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run127_2.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run127_2.reg_zero
      run127_2.tested (by decide +kernel) run127_2.entry_1 run127_2.entry_2 run127_2.entry_4
      run127_2.clean_1 run127_2.clean_2 run127_2.labels_tested run127_2.labels_ok [0, 1, 1, 0] 3 1 0

/-- The line `011oo*0` on the host 0. -/
def line129_0 : List (Word.Point 4) := [.photon 0, .photon 1, .photon 1, .unit, .unit, .external, .photon 0]
/-- **The value of this line in the factor `pauli [0, 1, 1, 0] place 3 j 2 k 0`**, from its run. -/
theorem value129_0 (d : ℝ) :
    (monomial (baseExponents [0, 1]
        (lineNos Host0.num (line129_0.map toLinePoint) ++ run129_0.par_0.ls)) : HostLabels) *
        labelValue d run129_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [0, 1, 1, 0] 3 2 0)
        line129_0 :=
  pauli_line (M := Host0.products) (P := run129_0.par_0) (T := run129_0.table)
      (ps := run129_0.parts) (i := 1) (j := 2) (e := 4) (FY := run129_0.FY) (FX := run129_0.FX)
      (qs := run129_0.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run129_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run129_0.reg_zero
      run129_0.tested (by decide +kernel) run129_0.entry_1 run129_0.entry_2 run129_0.entry_4
      run129_0.clean_1 run129_0.clean_2 run129_0.labels_tested run129_0.labels_ok [0, 1, 1, 0] 3 2 0

/-- The line `01o1o*0` on the host 0. -/
def line129_1 : List (Word.Point 4) := [.photon 0, .photon 1, .unit, .photon 1, .unit, .external, .photon 0]
/-- **The value of this line in the factor `pauli [0, 1, 1, 0] place 3 j 2 k 0`**, from its run. -/
theorem value129_1 (d : ℝ) :
    (monomial (baseExponents [0, 1]
        (lineNos Host0.num (line129_1.map toLinePoint) ++ run129_1.par_0.ls)) : HostLabels) *
        labelValue d run129_1.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [0, 1, 1, 0] 3 2 0)
        line129_1 :=
  pauli_line (M := Host0.products) (P := run129_1.par_0) (T := run129_1.table)
      (ps := run129_1.parts) (i := 1) (j := 2) (e := 4) (FY := run129_1.FY) (FX := run129_1.FX)
      (qs := run129_1.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run129_1.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run129_1.reg_zero
      run129_1.tested (by decide +kernel) run129_1.entry_1 run129_1.entry_2 run129_1.entry_4
      run129_1.clean_1 run129_1.clean_2 run129_1.labels_tested run129_1.labels_ok [0, 1, 1, 0] 3 2 0

/-- The line `01oo1*0` on the host 0. -/
def line129_2 : List (Word.Point 4) := [.photon 0, .photon 1, .unit, .unit, .photon 1, .external, .photon 0]
/-- **The value of this line in the factor `pauli [0, 1, 1, 0] place 3 j 2 k 0`**, from its run. -/
theorem value129_2 (d : ℝ) :
    (monomial (baseExponents [0, 1]
        (lineNos Host0.num (line129_2.map toLinePoint) ++ run129_2.par_0.ls)) : HostLabels) *
        labelValue d run129_2.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [0, 1, 1, 0] 3 2 0)
        line129_2 :=
  pauli_line (M := Host0.products) (P := run129_2.par_0) (T := run129_2.table)
      (ps := run129_2.parts) (i := 1) (j := 2) (e := 4) (FY := run129_2.FY) (FX := run129_2.FX)
      (qs := run129_2.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run129_2.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run129_2.reg_zero
      run129_2.tested (by decide +kernel) run129_2.entry_1 run129_2.entry_2 run129_2.entry_4
      run129_2.clean_1 run129_2.clean_2 run129_2.labels_tested run129_2.labels_ok [0, 1, 1, 0] 3 2 0

/-- The line `0o11o*0` on the host 0. -/
def line129_3 : List (Word.Point 4) := [.photon 0, .unit, .photon 1, .photon 1, .unit, .external, .photon 0]
/-- **The value of this line in the factor `pauli [0, 1, 1, 0] place 3 j 2 k 0`**, from its run. -/
theorem value129_3 (d : ℝ) :
    (monomial (baseExponents [0, 1]
        (lineNos Host0.num (line129_3.map toLinePoint) ++ run129_3.par_0.ls)) : HostLabels) *
        labelValue d run129_3.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [0, 1, 1, 0] 3 2 0)
        line129_3 :=
  pauli_line (M := Host0.products) (P := run129_3.par_0) (T := run129_3.table)
      (ps := run129_3.parts) (i := 1) (j := 2) (e := 4) (FY := run129_3.FY) (FX := run129_3.FX)
      (qs := run129_3.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run129_3.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run129_3.reg_zero
      run129_3.tested (by decide +kernel) run129_3.entry_1 run129_3.entry_2 run129_3.entry_4
      run129_3.clean_1 run129_3.clean_2 run129_3.labels_tested run129_3.labels_ok [0, 1, 1, 0] 3 2 0

/-- The line `0o1o1*0` on the host 0. -/
def line129_4 : List (Word.Point 4) := [.photon 0, .unit, .photon 1, .unit, .photon 1, .external, .photon 0]
/-- **The value of this line in the factor `pauli [0, 1, 1, 0] place 3 j 2 k 0`**, from its run. -/
theorem value129_4 (d : ℝ) :
    (monomial (baseExponents [0, 1]
        (lineNos Host0.num (line129_4.map toLinePoint) ++ run129_4.par_0.ls)) : HostLabels) *
        labelValue d run129_4.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [0, 1, 1, 0] 3 2 0)
        line129_4 :=
  pauli_line (M := Host0.products) (P := run129_4.par_0) (T := run129_4.table)
      (ps := run129_4.parts) (i := 1) (j := 2) (e := 4) (FY := run129_4.FY) (FX := run129_4.FX)
      (qs := run129_4.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run129_4.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run129_4.reg_zero
      run129_4.tested (by decide +kernel) run129_4.entry_1 run129_4.entry_2 run129_4.entry_4
      run129_4.clean_1 run129_4.clean_2 run129_4.labels_tested run129_4.labels_ok [0, 1, 1, 0] 3 2 0

/-- The line `0oo11*0` on the host 0. -/
def line129_5 : List (Word.Point 4) := [.photon 0, .unit, .unit, .photon 1, .photon 1, .external, .photon 0]
/-- **The value of this line in the factor `pauli [0, 1, 1, 0] place 3 j 2 k 0`**, from its run. -/
theorem value129_5 (d : ℝ) :
    (monomial (baseExponents [0, 1]
        (lineNos Host0.num (line129_5.map toLinePoint) ++ run129_5.par_0.ls)) : HostLabels) *
        labelValue d run129_5.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [0, 1, 1, 0] 3 2 0)
        line129_5 :=
  pauli_line (M := Host0.products) (P := run129_5.par_0) (T := run129_5.table)
      (ps := run129_5.parts) (i := 1) (j := 2) (e := 4) (FY := run129_5.FY) (FX := run129_5.FX)
      (qs := run129_5.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run129_5.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run129_5.reg_zero
      run129_5.tested (by decide +kernel) run129_5.entry_1 run129_5.entry_2 run129_5.entry_4
      run129_5.clean_1 run129_5.clean_2 run129_5.labels_tested run129_5.labels_ok [0, 1, 1, 0] 3 2 0

end QED.FourLoop.GroupV.FactorRuns
