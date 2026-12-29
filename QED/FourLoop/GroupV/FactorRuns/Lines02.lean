/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.TraceLabels.HostData
public import QED.FourLoop.GroupV.TraceLabels.FactorLines
public import QED.FourLoop.GroupV.FactorRuns.Runs02

/-!
# Values of the lines of factors from their runs, part 02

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

/-- The line `01*021o2` on the host 0. -/
def line97_0 : List (Word.Point 4) := [.photon 0, .photon 1, .external, .photon 0, .photon 2, .photon 1, .unit, .photon 2]
/-- **The value of this line in the factor `pauli [0, 1, 0, 2, 1, 2] place 2 j 0 k 1`**, from its run. -/
theorem value97_0 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2]
        (lineNos Host0.num (line97_0.map toLinePoint) ++ run97_0.par_0.ls)) : HostLabels) *
        labelValue d run97_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [0, 1, 0, 2, 1, 2] 2
        0 1) line97_0 :=
  pauli_line (M := Host0.products) (P := run97_0.par_0) (T := run97_0.table) (ps := run97_0.parts)
      (i := 1) (j := 2) (e := 4) (FY := run97_0.FY) (FX := run97_0.FX) (qs := run97_0.labels)
      (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl run97_0.gram_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel) run97_0.reg_zero run97_0.tested
      (by decide +kernel) run97_0.entry_1 run97_0.entry_2 run97_0.entry_4 run97_0.clean_1
      run97_0.clean_2 run97_0.labels_tested run97_0.labels_ok [0, 1, 0, 2, 1, 2] 2 0 1

/-- The line `01*02o12` on the host 0. -/
def line97_1 : List (Word.Point 4) := [.photon 0, .photon 1, .external, .photon 0, .photon 2, .unit, .photon 1, .photon 2]
/-- **The value of this line in the factor `pauli [0, 1, 0, 2, 1, 2] place 2 j 0 k 1`**, from its run. -/
theorem value97_1 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2]
        (lineNos Host0.num (line97_1.map toLinePoint) ++ run97_1.par_0.ls)) : HostLabels) *
        labelValue d run97_1.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [0, 1, 0, 2, 1, 2] 2
        0 1) line97_1 :=
  pauli_line (M := Host0.products) (P := run97_1.par_0) (T := run97_1.table) (ps := run97_1.parts)
      (i := 1) (j := 2) (e := 4) (FY := run97_1.FY) (FX := run97_1.FX) (qs := run97_1.labels)
      (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl run97_1.gram_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel) run97_1.reg_zero run97_1.tested
      (by decide +kernel) run97_1.entry_1 run97_1.entry_2 run97_1.entry_4 run97_1.clean_1
      run97_1.clean_2 run97_1.labels_tested run97_1.labels_ok [0, 1, 0, 2, 1, 2] 2 0 1

/-- The line `01*0o212` on the host 0. -/
def line97_2 : List (Word.Point 4) := [.photon 0, .photon 1, .external, .photon 0, .unit, .photon 2, .photon 1, .photon 2]
/-- **The value of this line in the factor `pauli [0, 1, 0, 2, 1, 2] place 2 j 0 k 1`**, from its run. -/
theorem value97_2 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2]
        (lineNos Host0.num (line97_2.map toLinePoint) ++ run97_2.par_0.ls)) : HostLabels) *
        labelValue d run97_2.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [0, 1, 0, 2, 1, 2] 2
        0 1) line97_2 :=
  pauli_line (M := Host0.products) (P := run97_2.par_0) (T := run97_2.table) (ps := run97_2.parts)
      (i := 1) (j := 2) (e := 4) (FY := run97_2.FY) (FX := run97_2.FX) (qs := run97_2.labels)
      (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl run97_2.gram_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel) run97_2.reg_zero run97_2.tested
      (by decide +kernel) run97_2.entry_1 run97_2.entry_2 run97_2.entry_4 run97_2.clean_1
      run97_2.clean_2 run97_2.labels_tested run97_2.labels_ok [0, 1, 0, 2, 1, 2] 2 0 1

/-- The line `01*o0212` on the host 0. -/
def line97_3 : List (Word.Point 4) := [.photon 0, .photon 1, .external, .unit, .photon 0, .photon 2, .photon 1, .photon 2]
/-- **The value of this line in the factor `pauli [0, 1, 0, 2, 1, 2] place 2 j 0 k 1`**, from its run. -/
theorem value97_3 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2]
        (lineNos Host0.num (line97_3.map toLinePoint) ++ run97_3.par_0.ls)) : HostLabels) *
        labelValue d run97_3.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [0, 1, 0, 2, 1, 2] 2
        0 1) line97_3 :=
  pauli_line (M := Host0.products) (P := run97_3.par_0) (T := run97_3.table) (ps := run97_3.parts)
      (i := 1) (j := 2) (e := 4) (FY := run97_3.FY) (FX := run97_3.FX) (qs := run97_3.labels)
      (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl run97_3.gram_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel) run97_3.reg_zero run97_3.tested
      (by decide +kernel) run97_3.entry_1 run97_3.entry_2 run97_3.entry_4 run97_3.clean_1
      run97_3.clean_2 run97_3.labels_tested run97_3.labels_ok [0, 1, 0, 2, 1, 2] 2 0 1

/-- The line `01o*0212` on the host 0. -/
def line98_0 : List (Word.Point 4) := [.photon 0, .photon 1, .unit, .external, .photon 0, .photon 2, .photon 1, .photon 2]
/-- **The value of this line in the factor `pauli [0, 1, 0, 2, 1, 2] place 2 j 1 k 0`**, from its run. -/
theorem value98_0 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2]
        (lineNos Host0.num (line98_0.map toLinePoint) ++ run98_0.par_0.ls)) : HostLabels) *
        labelValue d run98_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [0, 1, 0, 2, 1, 2] 2
        1 0) line98_0 :=
  pauli_line (M := Host0.products) (P := run98_0.par_0) (T := run98_0.table) (ps := run98_0.parts)
      (i := 1) (j := 2) (e := 4) (FY := run98_0.FY) (FX := run98_0.FX) (qs := run98_0.labels)
      (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl run98_0.gram_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel) run98_0.reg_zero run98_0.tested
      (by decide +kernel) run98_0.entry_1 run98_0.entry_2 run98_0.entry_4 run98_0.clean_1
      run98_0.clean_2 run98_0.labels_tested run98_0.labels_ok [0, 1, 0, 2, 1, 2] 2 1 0

/-- The line `0o1*0212` on the host 0. -/
def line98_1 : List (Word.Point 4) := [.photon 0, .unit, .photon 1, .external, .photon 0, .photon 2, .photon 1, .photon 2]
/-- **The value of this line in the factor `pauli [0, 1, 0, 2, 1, 2] place 2 j 1 k 0`**, from its run. -/
theorem value98_1 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2]
        (lineNos Host0.num (line98_1.map toLinePoint) ++ run98_1.par_0.ls)) : HostLabels) *
        labelValue d run98_1.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [0, 1, 0, 2, 1, 2] 2
        1 0) line98_1 :=
  pauli_line (M := Host0.products) (P := run98_1.par_0) (T := run98_1.table) (ps := run98_1.parts)
      (i := 1) (j := 2) (e := 4) (FY := run98_1.FY) (FX := run98_1.FX) (qs := run98_1.labels)
      (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl run98_1.gram_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel) run98_1.reg_zero run98_1.tested
      (by decide +kernel) run98_1.entry_1 run98_1.entry_2 run98_1.entry_4 run98_1.clean_1
      run98_1.clean_2 run98_1.labels_tested run98_1.labels_ok [0, 1, 0, 2, 1, 2] 2 1 0

/-- The line `0102*1o2` on the host 0. -/
def line101_0 : List (Word.Point 4) := [.photon 0, .photon 1, .photon 0, .photon 2, .external, .photon 1, .unit, .photon 2]
/-- **The value of this line in the factor `pauli [0, 1, 0, 2, 1, 2] place 4 j 0 k 1`**, from its run. -/
theorem value101_0 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2]
        (lineNos Host0.num (line101_0.map toLinePoint) ++ run101_0.par_0.ls)) : HostLabels) *
        labelValue d run101_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [0, 1, 0, 2, 1, 2] 4
        0 1) line101_0 :=
  pauli_line (M := Host0.products) (P := run101_0.par_0) (T := run101_0.table)
      (ps := run101_0.parts) (i := 1) (j := 2) (e := 4) (FY := run101_0.FY) (FX := run101_0.FX)
      (qs := run101_0.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run101_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run101_0.reg_zero
      run101_0.tested (by decide +kernel) run101_0.entry_1 run101_0.entry_2 run101_0.entry_4
      run101_0.clean_1 run101_0.clean_2 run101_0.labels_tested run101_0.labels_ok [0, 1, 0, 2, 1, 2]
      4 0 1

/-- The line `0102*o12` on the host 0. -/
def line101_1 : List (Word.Point 4) := [.photon 0, .photon 1, .photon 0, .photon 2, .external, .unit, .photon 1, .photon 2]
/-- **The value of this line in the factor `pauli [0, 1, 0, 2, 1, 2] place 4 j 0 k 1`**, from its run. -/
theorem value101_1 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2]
        (lineNos Host0.num (line101_1.map toLinePoint) ++ run101_1.par_0.ls)) : HostLabels) *
        labelValue d run101_1.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [0, 1, 0, 2, 1, 2] 4
        0 1) line101_1 :=
  pauli_line (M := Host0.products) (P := run101_1.par_0) (T := run101_1.table)
      (ps := run101_1.parts) (i := 1) (j := 2) (e := 4) (FY := run101_1.FY) (FX := run101_1.FX)
      (qs := run101_1.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run101_1.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run101_1.reg_zero
      run101_1.tested (by decide +kernel) run101_1.entry_1 run101_1.entry_2 run101_1.entry_4
      run101_1.clean_1 run101_1.clean_2 run101_1.labels_tested run101_1.labels_ok [0, 1, 0, 2, 1, 2]
      4 0 1

/-- The line `0102o*12` on the host 0. -/
def line102_0 : List (Word.Point 4) := [.photon 0, .photon 1, .photon 0, .photon 2, .unit, .external, .photon 1, .photon 2]
/-- **The value of this line in the factor `pauli [0, 1, 0, 2, 1, 2] place 4 j 1 k 0`**, from its run. -/
theorem value102_0 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2]
        (lineNos Host0.num (line102_0.map toLinePoint) ++ run102_0.par_0.ls)) : HostLabels) *
        labelValue d run102_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [0, 1, 0, 2, 1, 2] 4
        1 0) line102_0 :=
  pauli_line (M := Host0.products) (P := run102_0.par_0) (T := run102_0.table)
      (ps := run102_0.parts) (i := 1) (j := 2) (e := 4) (FY := run102_0.FY) (FX := run102_0.FX)
      (qs := run102_0.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run102_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run102_0.reg_zero
      run102_0.tested (by decide +kernel) run102_0.entry_1 run102_0.entry_2 run102_0.entry_4
      run102_0.clean_1 run102_0.clean_2 run102_0.labels_tested run102_0.labels_ok [0, 1, 0, 2, 1, 2]
      4 1 0

/-- The line `010o2*12` on the host 0. -/
def line102_1 : List (Word.Point 4) := [.photon 0, .photon 1, .photon 0, .unit, .photon 2, .external, .photon 1, .photon 2]
/-- **The value of this line in the factor `pauli [0, 1, 0, 2, 1, 2] place 4 j 1 k 0`**, from its run. -/
theorem value102_1 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2]
        (lineNos Host0.num (line102_1.map toLinePoint) ++ run102_1.par_0.ls)) : HostLabels) *
        labelValue d run102_1.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [0, 1, 0, 2, 1, 2] 4
        1 0) line102_1 :=
  pauli_line (M := Host0.products) (P := run102_1.par_0) (T := run102_1.table)
      (ps := run102_1.parts) (i := 1) (j := 2) (e := 4) (FY := run102_1.FY) (FX := run102_1.FX)
      (qs := run102_1.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run102_1.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run102_1.reg_zero
      run102_1.tested (by decide +kernel) run102_1.entry_1 run102_1.entry_2 run102_1.entry_4
      run102_1.clean_1 run102_1.clean_2 run102_1.labels_tested run102_1.labels_ok [0, 1, 0, 2, 1, 2]
      4 1 0

/-- The line `01o02*12` on the host 0. -/
def line102_2 : List (Word.Point 4) := [.photon 0, .photon 1, .unit, .photon 0, .photon 2, .external, .photon 1, .photon 2]
/-- **The value of this line in the factor `pauli [0, 1, 0, 2, 1, 2] place 4 j 1 k 0`**, from its run. -/
theorem value102_2 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2]
        (lineNos Host0.num (line102_2.map toLinePoint) ++ run102_2.par_0.ls)) : HostLabels) *
        labelValue d run102_2.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [0, 1, 0, 2, 1, 2] 4
        1 0) line102_2 :=
  pauli_line (M := Host0.products) (P := run102_2.par_0) (T := run102_2.table)
      (ps := run102_2.parts) (i := 1) (j := 2) (e := 4) (FY := run102_2.FY) (FX := run102_2.FX)
      (qs := run102_2.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run102_2.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run102_2.reg_zero
      run102_2.tested (by decide +kernel) run102_2.entry_1 run102_2.entry_2 run102_2.entry_4
      run102_2.clean_1 run102_2.clean_2 run102_2.labels_tested run102_2.labels_ok [0, 1, 0, 2, 1, 2]
      4 1 0

/-- The line `0o102*12` on the host 0. -/
def line102_3 : List (Word.Point 4) := [.photon 0, .unit, .photon 1, .photon 0, .photon 2, .external, .photon 1, .photon 2]
/-- **The value of this line in the factor `pauli [0, 1, 0, 2, 1, 2] place 4 j 1 k 0`**, from its run. -/
theorem value102_3 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2]
        (lineNos Host0.num (line102_3.map toLinePoint) ++ run102_3.par_0.ls)) : HostLabels) *
        labelValue d run102_3.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [0, 1, 0, 2, 1, 2] 4
        1 0) line102_3 :=
  pauli_line (M := Host0.products) (P := run102_3.par_0) (T := run102_3.table)
      (ps := run102_3.parts) (i := 1) (j := 2) (e := 4) (FY := run102_3.FY) (FX := run102_3.FX)
      (qs := run102_3.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run102_3.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run102_3.reg_zero
      run102_3.tested (by decide +kernel) run102_3.entry_1 run102_3.entry_2 run102_3.entry_4
      run102_3.clean_1 run102_3.clean_2 run102_3.labels_tested run102_3.labels_ok [0, 1, 0, 2, 1, 2]
      4 1 0

end QED.FourLoop.GroupV.FactorRuns
