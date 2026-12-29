/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.TraceLabels.HostData
public import QED.FourLoop.GroupV.TraceLabels.FactorLines
public import QED.FourLoop.GroupV.FactorRuns.Runs12

/-!
# Values of the lines of factors from their runs, part 12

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

/-- The line `1*23321` on the host 1. -/
def line236_0 : List (Word.Point 4) := [.photon 1, .external, .photon 2, .photon 3, .photon 3, .photon 2, .photon 1]
/-- **The value of this line in the factor `pauli [1, 2, 3, 3, 2, 1] place 1 j 0 k 0`**, from its run. -/
theorem value236_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host1.num (line236_0.map toLinePoint) ++ run236_0.par_0.ls)) : HostLabels) *
        labelValue d run236_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 1) (hostDots 1) d (.vertex true [1, 2, 3, 3, 2, 1] 1
        0 0) line236_0 :=
  pauli_line (M := Host1.products) (P := run236_0.par_0) (T := run236_0.table)
      (ps := run236_0.parts) (i := 1) (j := 2) (e := 4) (FY := run236_0.FY) (FX := run236_0.FX)
      (qs := run236_0.labels) (Host1.matches_num d) (hostPhotons_spec 1).1 (by decide +kernel) rfl
      run236_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run236_0.reg_zero
      run236_0.tested (by decide +kernel) run236_0.entry_1 run236_0.entry_2 run236_0.entry_4
      run236_0.clean_1 run236_0.clean_2 run236_0.labels_tested run236_0.labels_ok [1, 2, 3, 3, 2, 1]
      1 0 0

/-- The line `1*2332o1` on the host 1. -/
def line237_0 : List (Word.Point 4) := [.photon 1, .external, .photon 2, .photon 3, .photon 3, .photon 2, .unit, .photon 1]
/-- **The value of this line in the factor `pauli [1, 2, 3, 3, 2, 1] place 1 j 0 k 1`**, from its run. -/
theorem value237_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host1.num (line237_0.map toLinePoint) ++ run237_0.par_0.ls)) : HostLabels) *
        labelValue d run237_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 1) (hostDots 1) d (.vertex true [1, 2, 3, 3, 2, 1] 1
        0 1) line237_0 :=
  pauli_line (M := Host1.products) (P := run237_0.par_0) (T := run237_0.table)
      (ps := run237_0.parts) (i := 1) (j := 2) (e := 4) (FY := run237_0.FY) (FX := run237_0.FX)
      (qs := run237_0.labels) (Host1.matches_num d) (hostPhotons_spec 1).1 (by decide +kernel) rfl
      run237_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run237_0.reg_zero
      run237_0.tested (by decide +kernel) run237_0.entry_1 run237_0.entry_2 run237_0.entry_4
      run237_0.clean_1 run237_0.clean_2 run237_0.labels_tested run237_0.labels_ok [1, 2, 3, 3, 2, 1]
      1 0 1

/-- The line `1*233o21` on the host 1. -/
def line237_1 : List (Word.Point 4) := [.photon 1, .external, .photon 2, .photon 3, .photon 3, .unit, .photon 2, .photon 1]
/-- **The value of this line in the factor `pauli [1, 2, 3, 3, 2, 1] place 1 j 0 k 1`**, from its run. -/
theorem value237_1 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host1.num (line237_1.map toLinePoint) ++ run237_1.par_0.ls)) : HostLabels) *
        labelValue d run237_1.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 1) (hostDots 1) d (.vertex true [1, 2, 3, 3, 2, 1] 1
        0 1) line237_1 :=
  pauli_line (M := Host1.products) (P := run237_1.par_0) (T := run237_1.table)
      (ps := run237_1.parts) (i := 1) (j := 2) (e := 4) (FY := run237_1.FY) (FX := run237_1.FX)
      (qs := run237_1.labels) (Host1.matches_num d) (hostPhotons_spec 1).1 (by decide +kernel) rfl
      run237_1.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run237_1.reg_zero
      run237_1.tested (by decide +kernel) run237_1.entry_1 run237_1.entry_2 run237_1.entry_4
      run237_1.clean_1 run237_1.clean_2 run237_1.labels_tested run237_1.labels_ok [1, 2, 3, 3, 2, 1]
      1 0 1

/-- The line `1*23o321` on the host 1. -/
def line237_2 : List (Word.Point 4) := [.photon 1, .external, .photon 2, .photon 3, .unit, .photon 3, .photon 2, .photon 1]
/-- **The value of this line in the factor `pauli [1, 2, 3, 3, 2, 1] place 1 j 0 k 1`**, from its run. -/
theorem value237_2 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host1.num (line237_2.map toLinePoint) ++ run237_2.par_0.ls)) : HostLabels) *
        labelValue d run237_2.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 1) (hostDots 1) d (.vertex true [1, 2, 3, 3, 2, 1] 1
        0 1) line237_2 :=
  pauli_line (M := Host1.products) (P := run237_2.par_0) (T := run237_2.table)
      (ps := run237_2.parts) (i := 1) (j := 2) (e := 4) (FY := run237_2.FY) (FX := run237_2.FX)
      (qs := run237_2.labels) (Host1.matches_num d) (hostPhotons_spec 1).1 (by decide +kernel) rfl
      run237_2.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run237_2.reg_zero
      run237_2.tested (by decide +kernel) run237_2.entry_1 run237_2.entry_2 run237_2.entry_4
      run237_2.clean_1 run237_2.clean_2 run237_2.labels_tested run237_2.labels_ok [1, 2, 3, 3, 2, 1]
      1 0 1

/-- The line `1*2o3321` on the host 1. -/
def line237_3 : List (Word.Point 4) := [.photon 1, .external, .photon 2, .unit, .photon 3, .photon 3, .photon 2, .photon 1]
/-- **The value of this line in the factor `pauli [1, 2, 3, 3, 2, 1] place 1 j 0 k 1`**, from its run. -/
theorem value237_3 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host1.num (line237_3.map toLinePoint) ++ run237_3.par_0.ls)) : HostLabels) *
        labelValue d run237_3.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 1) (hostDots 1) d (.vertex true [1, 2, 3, 3, 2, 1] 1
        0 1) line237_3 :=
  pauli_line (M := Host1.products) (P := run237_3.par_0) (T := run237_3.table)
      (ps := run237_3.parts) (i := 1) (j := 2) (e := 4) (FY := run237_3.FY) (FX := run237_3.FX)
      (qs := run237_3.labels) (Host1.matches_num d) (hostPhotons_spec 1).1 (by decide +kernel) rfl
      run237_3.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run237_3.reg_zero
      run237_3.tested (by decide +kernel) run237_3.entry_1 run237_3.entry_2 run237_3.entry_4
      run237_3.clean_1 run237_3.clean_2 run237_3.labels_tested run237_3.labels_ok [1, 2, 3, 3, 2, 1]
      1 0 1

/-- The line `1*o23321` on the host 1. -/
def line237_4 : List (Word.Point 4) := [.photon 1, .external, .unit, .photon 2, .photon 3, .photon 3, .photon 2, .photon 1]
/-- **The value of this line in the factor `pauli [1, 2, 3, 3, 2, 1] place 1 j 0 k 1`**, from its run. -/
theorem value237_4 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host1.num (line237_4.map toLinePoint) ++ run237_4.par_0.ls)) : HostLabels) *
        labelValue d run237_4.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 1) (hostDots 1) d (.vertex true [1, 2, 3, 3, 2, 1] 1
        0 1) line237_4 :=
  pauli_line (M := Host1.products) (P := run237_4.par_0) (T := run237_4.table)
      (ps := run237_4.parts) (i := 1) (j := 2) (e := 4) (FY := run237_4.FY) (FX := run237_4.FX)
      (qs := run237_4.labels) (Host1.matches_num d) (hostPhotons_spec 1).1 (by decide +kernel) rfl
      run237_4.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run237_4.reg_zero
      run237_4.tested (by decide +kernel) run237_4.entry_1 run237_4.entry_2 run237_4.entry_4
      run237_4.clean_1 run237_4.clean_2 run237_4.labels_tested run237_4.labels_ok [1, 2, 3, 3, 2, 1]
      1 0 1

/-- The line `12*3321` on the host 1. -/
def line239_0 : List (Word.Point 4) := [.photon 1, .photon 2, .external, .photon 3, .photon 3, .photon 2, .photon 1]
/-- **The value of this line in the factor `pauli [1, 2, 3, 3, 2, 1] place 2 j 0 k 0`**, from its run. -/
theorem value239_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host1.num (line239_0.map toLinePoint) ++ run239_0.par_0.ls)) : HostLabels) *
        labelValue d run239_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 1) (hostDots 1) d (.vertex true [1, 2, 3, 3, 2, 1] 2
        0 0) line239_0 :=
  pauli_line (M := Host1.products) (P := run239_0.par_0) (T := run239_0.table)
      (ps := run239_0.parts) (i := 1) (j := 2) (e := 4) (FY := run239_0.FY) (FX := run239_0.FX)
      (qs := run239_0.labels) (Host1.matches_num d) (hostPhotons_spec 1).1 (by decide +kernel) rfl
      run239_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run239_0.reg_zero
      run239_0.tested (by decide +kernel) run239_0.entry_1 run239_0.entry_2 run239_0.entry_4
      run239_0.clean_1 run239_0.clean_2 run239_0.labels_tested run239_0.labels_ok [1, 2, 3, 3, 2, 1]
      2 0 0

/-- The line `12*332o1` on the host 1. -/
def line240_0 : List (Word.Point 4) := [.photon 1, .photon 2, .external, .photon 3, .photon 3, .photon 2, .unit, .photon 1]
/-- **The value of this line in the factor `pauli [1, 2, 3, 3, 2, 1] place 2 j 0 k 1`**, from its run. -/
theorem value240_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host1.num (line240_0.map toLinePoint) ++ run240_0.par_0.ls)) : HostLabels) *
        labelValue d run240_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 1) (hostDots 1) d (.vertex true [1, 2, 3, 3, 2, 1] 2
        0 1) line240_0 :=
  pauli_line (M := Host1.products) (P := run240_0.par_0) (T := run240_0.table)
      (ps := run240_0.parts) (i := 1) (j := 2) (e := 4) (FY := run240_0.FY) (FX := run240_0.FX)
      (qs := run240_0.labels) (Host1.matches_num d) (hostPhotons_spec 1).1 (by decide +kernel) rfl
      run240_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run240_0.reg_zero
      run240_0.tested (by decide +kernel) run240_0.entry_1 run240_0.entry_2 run240_0.entry_4
      run240_0.clean_1 run240_0.clean_2 run240_0.labels_tested run240_0.labels_ok [1, 2, 3, 3, 2, 1]
      2 0 1

/-- The line `12*33o21` on the host 1. -/
def line240_1 : List (Word.Point 4) := [.photon 1, .photon 2, .external, .photon 3, .photon 3, .unit, .photon 2, .photon 1]
/-- **The value of this line in the factor `pauli [1, 2, 3, 3, 2, 1] place 2 j 0 k 1`**, from its run. -/
theorem value240_1 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host1.num (line240_1.map toLinePoint) ++ run240_1.par_0.ls)) : HostLabels) *
        labelValue d run240_1.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 1) (hostDots 1) d (.vertex true [1, 2, 3, 3, 2, 1] 2
        0 1) line240_1 :=
  pauli_line (M := Host1.products) (P := run240_1.par_0) (T := run240_1.table)
      (ps := run240_1.parts) (i := 1) (j := 2) (e := 4) (FY := run240_1.FY) (FX := run240_1.FX)
      (qs := run240_1.labels) (Host1.matches_num d) (hostPhotons_spec 1).1 (by decide +kernel) rfl
      run240_1.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run240_1.reg_zero
      run240_1.tested (by decide +kernel) run240_1.entry_1 run240_1.entry_2 run240_1.entry_4
      run240_1.clean_1 run240_1.clean_2 run240_1.labels_tested run240_1.labels_ok [1, 2, 3, 3, 2, 1]
      2 0 1

/-- The line `12*3o321` on the host 1. -/
def line240_2 : List (Word.Point 4) := [.photon 1, .photon 2, .external, .photon 3, .unit, .photon 3, .photon 2, .photon 1]
/-- **The value of this line in the factor `pauli [1, 2, 3, 3, 2, 1] place 2 j 0 k 1`**, from its run. -/
theorem value240_2 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host1.num (line240_2.map toLinePoint) ++ run240_2.par_0.ls)) : HostLabels) *
        labelValue d run240_2.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 1) (hostDots 1) d (.vertex true [1, 2, 3, 3, 2, 1] 2
        0 1) line240_2 :=
  pauli_line (M := Host1.products) (P := run240_2.par_0) (T := run240_2.table)
      (ps := run240_2.parts) (i := 1) (j := 2) (e := 4) (FY := run240_2.FY) (FX := run240_2.FX)
      (qs := run240_2.labels) (Host1.matches_num d) (hostPhotons_spec 1).1 (by decide +kernel) rfl
      run240_2.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run240_2.reg_zero
      run240_2.tested (by decide +kernel) run240_2.entry_1 run240_2.entry_2 run240_2.entry_4
      run240_2.clean_1 run240_2.clean_2 run240_2.labels_tested run240_2.labels_ok [1, 2, 3, 3, 2, 1]
      2 0 1

/-- The line `12*o3321` on the host 1. -/
def line240_3 : List (Word.Point 4) := [.photon 1, .photon 2, .external, .unit, .photon 3, .photon 3, .photon 2, .photon 1]
/-- **The value of this line in the factor `pauli [1, 2, 3, 3, 2, 1] place 2 j 0 k 1`**, from its run. -/
theorem value240_3 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host1.num (line240_3.map toLinePoint) ++ run240_3.par_0.ls)) : HostLabels) *
        labelValue d run240_3.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 1) (hostDots 1) d (.vertex true [1, 2, 3, 3, 2, 1] 2
        0 1) line240_3 :=
  pauli_line (M := Host1.products) (P := run240_3.par_0) (T := run240_3.table)
      (ps := run240_3.parts) (i := 1) (j := 2) (e := 4) (FY := run240_3.FY) (FX := run240_3.FX)
      (qs := run240_3.labels) (Host1.matches_num d) (hostPhotons_spec 1).1 (by decide +kernel) rfl
      run240_3.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run240_3.reg_zero
      run240_3.tested (by decide +kernel) run240_3.entry_1 run240_3.entry_2 run240_3.entry_4
      run240_3.clean_1 run240_3.clean_2 run240_3.labels_tested run240_3.labels_ok [1, 2, 3, 3, 2, 1]
      2 0 1

/-- The line `12o*3321` on the host 1. -/
def line241_0 : List (Word.Point 4) := [.photon 1, .photon 2, .unit, .external, .photon 3, .photon 3, .photon 2, .photon 1]
/-- **The value of this line in the factor `pauli [1, 2, 3, 3, 2, 1] place 2 j 1 k 0`**, from its run. -/
theorem value241_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host1.num (line241_0.map toLinePoint) ++ run241_0.par_0.ls)) : HostLabels) *
        labelValue d run241_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 1) (hostDots 1) d (.vertex true [1, 2, 3, 3, 2, 1] 2
        1 0) line241_0 :=
  pauli_line (M := Host1.products) (P := run241_0.par_0) (T := run241_0.table)
      (ps := run241_0.parts) (i := 1) (j := 2) (e := 4) (FY := run241_0.FY) (FX := run241_0.FX)
      (qs := run241_0.labels) (Host1.matches_num d) (hostPhotons_spec 1).1 (by decide +kernel) rfl
      run241_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run241_0.reg_zero
      run241_0.tested (by decide +kernel) run241_0.entry_1 run241_0.entry_2 run241_0.entry_4
      run241_0.clean_1 run241_0.clean_2 run241_0.labels_tested run241_0.labels_ok [1, 2, 3, 3, 2, 1]
      2 1 0

/-- The line `1o2*3321` on the host 1. -/
def line241_1 : List (Word.Point 4) := [.photon 1, .unit, .photon 2, .external, .photon 3, .photon 3, .photon 2, .photon 1]
/-- **The value of this line in the factor `pauli [1, 2, 3, 3, 2, 1] place 2 j 1 k 0`**, from its run. -/
theorem value241_1 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host1.num (line241_1.map toLinePoint) ++ run241_1.par_0.ls)) : HostLabels) *
        labelValue d run241_1.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 1) (hostDots 1) d (.vertex true [1, 2, 3, 3, 2, 1] 2
        1 0) line241_1 :=
  pauli_line (M := Host1.products) (P := run241_1.par_0) (T := run241_1.table)
      (ps := run241_1.parts) (i := 1) (j := 2) (e := 4) (FY := run241_1.FY) (FX := run241_1.FX)
      (qs := run241_1.labels) (Host1.matches_num d) (hostPhotons_spec 1).1 (by decide +kernel) rfl
      run241_1.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run241_1.reg_zero
      run241_1.tested (by decide +kernel) run241_1.entry_1 run241_1.entry_2 run241_1.entry_4
      run241_1.clean_1 run241_1.clean_2 run241_1.labels_tested run241_1.labels_ok [1, 2, 3, 3, 2, 1]
      2 1 0

/-- The line `123*321` on the host 1. -/
def line242_0 : List (Word.Point 4) := [.photon 1, .photon 2, .photon 3, .external, .photon 3, .photon 2, .photon 1]
/-- **The value of this line in the factor `pauli [1, 2, 3, 3, 2, 1] place 3 j 0 k 0`**, from its run. -/
theorem value242_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host1.num (line242_0.map toLinePoint) ++ run242_0.par_0.ls)) : HostLabels) *
        labelValue d run242_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 1) (hostDots 1) d (.vertex true [1, 2, 3, 3, 2, 1] 3
        0 0) line242_0 :=
  pauli_line (M := Host1.products) (P := run242_0.par_0) (T := run242_0.table)
      (ps := run242_0.parts) (i := 1) (j := 2) (e := 4) (FY := run242_0.FY) (FX := run242_0.FX)
      (qs := run242_0.labels) (Host1.matches_num d) (hostPhotons_spec 1).1 (by decide +kernel) rfl
      run242_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run242_0.reg_zero
      run242_0.tested (by decide +kernel) run242_0.entry_1 run242_0.entry_2 run242_0.entry_4
      run242_0.clean_1 run242_0.clean_2 run242_0.labels_tested run242_0.labels_ok [1, 2, 3, 3, 2, 1]
      3 0 0

end QED.FourLoop.GroupV.FactorRuns
