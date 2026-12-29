/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.TraceLabels.HostData
public import QED.FourLoop.GroupV.TraceLabels.FactorLines
public import QED.FourLoop.GroupV.FactorRuns.Runs10

/-!
# Values of the lines of factors from their runs, part 10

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

/-- The line `1*2312o3` on the host 1. -/
def line222_0 : List (Word.Point 4) := [.photon 1, .external, .photon 2, .photon 3, .photon 1, .photon 2, .unit, .photon 3]
/-- **The value of this line in the factor `pauli [1, 2, 3, 1, 2, 3] place 1 j 0 k 1`**, from its run. -/
theorem value222_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host1.num (line222_0.map toLinePoint) ++ run222_0.par_0.ls)) : HostLabels) *
        labelValue d run222_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 1) (hostDots 1) d (.vertex true [1, 2, 3, 1, 2, 3] 1
        0 1) line222_0 :=
  pauli_line (M := Host1.products) (P := run222_0.par_0) (T := run222_0.table)
      (ps := run222_0.parts) (i := 1) (j := 2) (e := 4) (FY := run222_0.FY) (FX := run222_0.FX)
      (qs := run222_0.labels) (Host1.matches_num d) (hostPhotons_spec 1).1 (by decide +kernel) rfl
      run222_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run222_0.reg_zero
      run222_0.tested (by decide +kernel) run222_0.entry_1 run222_0.entry_2 run222_0.entry_4
      run222_0.clean_1 run222_0.clean_2 run222_0.labels_tested run222_0.labels_ok [1, 2, 3, 1, 2, 3]
      1 0 1

/-- The line `1*231o23` on the host 1. -/
def line222_1 : List (Word.Point 4) := [.photon 1, .external, .photon 2, .photon 3, .photon 1, .unit, .photon 2, .photon 3]
/-- **The value of this line in the factor `pauli [1, 2, 3, 1, 2, 3] place 1 j 0 k 1`**, from its run. -/
theorem value222_1 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host1.num (line222_1.map toLinePoint) ++ run222_1.par_0.ls)) : HostLabels) *
        labelValue d run222_1.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 1) (hostDots 1) d (.vertex true [1, 2, 3, 1, 2, 3] 1
        0 1) line222_1 :=
  pauli_line (M := Host1.products) (P := run222_1.par_0) (T := run222_1.table)
      (ps := run222_1.parts) (i := 1) (j := 2) (e := 4) (FY := run222_1.FY) (FX := run222_1.FX)
      (qs := run222_1.labels) (Host1.matches_num d) (hostPhotons_spec 1).1 (by decide +kernel) rfl
      run222_1.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run222_1.reg_zero
      run222_1.tested (by decide +kernel) run222_1.entry_1 run222_1.entry_2 run222_1.entry_4
      run222_1.clean_1 run222_1.clean_2 run222_1.labels_tested run222_1.labels_ok [1, 2, 3, 1, 2, 3]
      1 0 1

/-- The line `1*23o123` on the host 1. -/
def line222_2 : List (Word.Point 4) := [.photon 1, .external, .photon 2, .photon 3, .unit, .photon 1, .photon 2, .photon 3]
/-- **The value of this line in the factor `pauli [1, 2, 3, 1, 2, 3] place 1 j 0 k 1`**, from its run. -/
theorem value222_2 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host1.num (line222_2.map toLinePoint) ++ run222_2.par_0.ls)) : HostLabels) *
        labelValue d run222_2.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 1) (hostDots 1) d (.vertex true [1, 2, 3, 1, 2, 3] 1
        0 1) line222_2 :=
  pauli_line (M := Host1.products) (P := run222_2.par_0) (T := run222_2.table)
      (ps := run222_2.parts) (i := 1) (j := 2) (e := 4) (FY := run222_2.FY) (FX := run222_2.FX)
      (qs := run222_2.labels) (Host1.matches_num d) (hostPhotons_spec 1).1 (by decide +kernel) rfl
      run222_2.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run222_2.reg_zero
      run222_2.tested (by decide +kernel) run222_2.entry_1 run222_2.entry_2 run222_2.entry_4
      run222_2.clean_1 run222_2.clean_2 run222_2.labels_tested run222_2.labels_ok [1, 2, 3, 1, 2, 3]
      1 0 1

/-- The line `1*2o3123` on the host 1. -/
def line222_3 : List (Word.Point 4) := [.photon 1, .external, .photon 2, .unit, .photon 3, .photon 1, .photon 2, .photon 3]
/-- **The value of this line in the factor `pauli [1, 2, 3, 1, 2, 3] place 1 j 0 k 1`**, from its run. -/
theorem value222_3 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host1.num (line222_3.map toLinePoint) ++ run222_3.par_0.ls)) : HostLabels) *
        labelValue d run222_3.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 1) (hostDots 1) d (.vertex true [1, 2, 3, 1, 2, 3] 1
        0 1) line222_3 :=
  pauli_line (M := Host1.products) (P := run222_3.par_0) (T := run222_3.table)
      (ps := run222_3.parts) (i := 1) (j := 2) (e := 4) (FY := run222_3.FY) (FX := run222_3.FX)
      (qs := run222_3.labels) (Host1.matches_num d) (hostPhotons_spec 1).1 (by decide +kernel) rfl
      run222_3.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run222_3.reg_zero
      run222_3.tested (by decide +kernel) run222_3.entry_1 run222_3.entry_2 run222_3.entry_4
      run222_3.clean_1 run222_3.clean_2 run222_3.labels_tested run222_3.labels_ok [1, 2, 3, 1, 2, 3]
      1 0 1

/-- The line `1*o23123` on the host 1. -/
def line222_4 : List (Word.Point 4) := [.photon 1, .external, .unit, .photon 2, .photon 3, .photon 1, .photon 2, .photon 3]
/-- **The value of this line in the factor `pauli [1, 2, 3, 1, 2, 3] place 1 j 0 k 1`**, from its run. -/
theorem value222_4 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host1.num (line222_4.map toLinePoint) ++ run222_4.par_0.ls)) : HostLabels) *
        labelValue d run222_4.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 1) (hostDots 1) d (.vertex true [1, 2, 3, 1, 2, 3] 1
        0 1) line222_4 :=
  pauli_line (M := Host1.products) (P := run222_4.par_0) (T := run222_4.table)
      (ps := run222_4.parts) (i := 1) (j := 2) (e := 4) (FY := run222_4.FY) (FX := run222_4.FX)
      (qs := run222_4.labels) (Host1.matches_num d) (hostPhotons_spec 1).1 (by decide +kernel) rfl
      run222_4.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run222_4.reg_zero
      run222_4.tested (by decide +kernel) run222_4.entry_1 run222_4.entry_2 run222_4.entry_4
      run222_4.clean_1 run222_4.clean_2 run222_4.labels_tested run222_4.labels_ok [1, 2, 3, 1, 2, 3]
      1 0 1

/-- The line `12*3123` on the host 1. -/
def line224_0 : List (Word.Point 4) := [.photon 1, .photon 2, .external, .photon 3, .photon 1, .photon 2, .photon 3]
/-- **The value of this line in the factor `pauli [1, 2, 3, 1, 2, 3] place 2 j 0 k 0`**, from its run. -/
theorem value224_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host1.num (line224_0.map toLinePoint) ++ run224_0.par_0.ls)) : HostLabels) *
        labelValue d run224_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 1) (hostDots 1) d (.vertex true [1, 2, 3, 1, 2, 3] 2
        0 0) line224_0 :=
  pauli_line (M := Host1.products) (P := run224_0.par_0) (T := run224_0.table)
      (ps := run224_0.parts) (i := 1) (j := 2) (e := 4) (FY := run224_0.FY) (FX := run224_0.FX)
      (qs := run224_0.labels) (Host1.matches_num d) (hostPhotons_spec 1).1 (by decide +kernel) rfl
      run224_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run224_0.reg_zero
      run224_0.tested (by decide +kernel) run224_0.entry_1 run224_0.entry_2 run224_0.entry_4
      run224_0.clean_1 run224_0.clean_2 run224_0.labels_tested run224_0.labels_ok [1, 2, 3, 1, 2, 3]
      2 0 0

/-- The line `12*312o3` on the host 1. -/
def line225_0 : List (Word.Point 4) := [.photon 1, .photon 2, .external, .photon 3, .photon 1, .photon 2, .unit, .photon 3]
/-- **The value of this line in the factor `pauli [1, 2, 3, 1, 2, 3] place 2 j 0 k 1`**, from its run. -/
theorem value225_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host1.num (line225_0.map toLinePoint) ++ run225_0.par_0.ls)) : HostLabels) *
        labelValue d run225_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 1) (hostDots 1) d (.vertex true [1, 2, 3, 1, 2, 3] 2
        0 1) line225_0 :=
  pauli_line (M := Host1.products) (P := run225_0.par_0) (T := run225_0.table)
      (ps := run225_0.parts) (i := 1) (j := 2) (e := 4) (FY := run225_0.FY) (FX := run225_0.FX)
      (qs := run225_0.labels) (Host1.matches_num d) (hostPhotons_spec 1).1 (by decide +kernel) rfl
      run225_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run225_0.reg_zero
      run225_0.tested (by decide +kernel) run225_0.entry_1 run225_0.entry_2 run225_0.entry_4
      run225_0.clean_1 run225_0.clean_2 run225_0.labels_tested run225_0.labels_ok [1, 2, 3, 1, 2, 3]
      2 0 1

/-- The line `12*31o23` on the host 1. -/
def line225_1 : List (Word.Point 4) := [.photon 1, .photon 2, .external, .photon 3, .photon 1, .unit, .photon 2, .photon 3]
/-- **The value of this line in the factor `pauli [1, 2, 3, 1, 2, 3] place 2 j 0 k 1`**, from its run. -/
theorem value225_1 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host1.num (line225_1.map toLinePoint) ++ run225_1.par_0.ls)) : HostLabels) *
        labelValue d run225_1.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 1) (hostDots 1) d (.vertex true [1, 2, 3, 1, 2, 3] 2
        0 1) line225_1 :=
  pauli_line (M := Host1.products) (P := run225_1.par_0) (T := run225_1.table)
      (ps := run225_1.parts) (i := 1) (j := 2) (e := 4) (FY := run225_1.FY) (FX := run225_1.FX)
      (qs := run225_1.labels) (Host1.matches_num d) (hostPhotons_spec 1).1 (by decide +kernel) rfl
      run225_1.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run225_1.reg_zero
      run225_1.tested (by decide +kernel) run225_1.entry_1 run225_1.entry_2 run225_1.entry_4
      run225_1.clean_1 run225_1.clean_2 run225_1.labels_tested run225_1.labels_ok [1, 2, 3, 1, 2, 3]
      2 0 1

/-- The line `12*3o123` on the host 1. -/
def line225_2 : List (Word.Point 4) := [.photon 1, .photon 2, .external, .photon 3, .unit, .photon 1, .photon 2, .photon 3]
/-- **The value of this line in the factor `pauli [1, 2, 3, 1, 2, 3] place 2 j 0 k 1`**, from its run. -/
theorem value225_2 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host1.num (line225_2.map toLinePoint) ++ run225_2.par_0.ls)) : HostLabels) *
        labelValue d run225_2.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 1) (hostDots 1) d (.vertex true [1, 2, 3, 1, 2, 3] 2
        0 1) line225_2 :=
  pauli_line (M := Host1.products) (P := run225_2.par_0) (T := run225_2.table)
      (ps := run225_2.parts) (i := 1) (j := 2) (e := 4) (FY := run225_2.FY) (FX := run225_2.FX)
      (qs := run225_2.labels) (Host1.matches_num d) (hostPhotons_spec 1).1 (by decide +kernel) rfl
      run225_2.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run225_2.reg_zero
      run225_2.tested (by decide +kernel) run225_2.entry_1 run225_2.entry_2 run225_2.entry_4
      run225_2.clean_1 run225_2.clean_2 run225_2.labels_tested run225_2.labels_ok [1, 2, 3, 1, 2, 3]
      2 0 1

/-- The line `12*o3123` on the host 1. -/
def line225_3 : List (Word.Point 4) := [.photon 1, .photon 2, .external, .unit, .photon 3, .photon 1, .photon 2, .photon 3]
/-- **The value of this line in the factor `pauli [1, 2, 3, 1, 2, 3] place 2 j 0 k 1`**, from its run. -/
theorem value225_3 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host1.num (line225_3.map toLinePoint) ++ run225_3.par_0.ls)) : HostLabels) *
        labelValue d run225_3.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 1) (hostDots 1) d (.vertex true [1, 2, 3, 1, 2, 3] 2
        0 1) line225_3 :=
  pauli_line (M := Host1.products) (P := run225_3.par_0) (T := run225_3.table)
      (ps := run225_3.parts) (i := 1) (j := 2) (e := 4) (FY := run225_3.FY) (FX := run225_3.FX)
      (qs := run225_3.labels) (Host1.matches_num d) (hostPhotons_spec 1).1 (by decide +kernel) rfl
      run225_3.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run225_3.reg_zero
      run225_3.tested (by decide +kernel) run225_3.entry_1 run225_3.entry_2 run225_3.entry_4
      run225_3.clean_1 run225_3.clean_2 run225_3.labels_tested run225_3.labels_ok [1, 2, 3, 1, 2, 3]
      2 0 1

/-- The line `12o*3123` on the host 1. -/
def line226_0 : List (Word.Point 4) := [.photon 1, .photon 2, .unit, .external, .photon 3, .photon 1, .photon 2, .photon 3]
/-- **The value of this line in the factor `pauli [1, 2, 3, 1, 2, 3] place 2 j 1 k 0`**, from its run. -/
theorem value226_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host1.num (line226_0.map toLinePoint) ++ run226_0.par_0.ls)) : HostLabels) *
        labelValue d run226_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 1) (hostDots 1) d (.vertex true [1, 2, 3, 1, 2, 3] 2
        1 0) line226_0 :=
  pauli_line (M := Host1.products) (P := run226_0.par_0) (T := run226_0.table)
      (ps := run226_0.parts) (i := 1) (j := 2) (e := 4) (FY := run226_0.FY) (FX := run226_0.FX)
      (qs := run226_0.labels) (Host1.matches_num d) (hostPhotons_spec 1).1 (by decide +kernel) rfl
      run226_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run226_0.reg_zero
      run226_0.tested (by decide +kernel) run226_0.entry_1 run226_0.entry_2 run226_0.entry_4
      run226_0.clean_1 run226_0.clean_2 run226_0.labels_tested run226_0.labels_ok [1, 2, 3, 1, 2, 3]
      2 1 0

/-- The line `1o2*3123` on the host 1. -/
def line226_1 : List (Word.Point 4) := [.photon 1, .unit, .photon 2, .external, .photon 3, .photon 1, .photon 2, .photon 3]
/-- **The value of this line in the factor `pauli [1, 2, 3, 1, 2, 3] place 2 j 1 k 0`**, from its run. -/
theorem value226_1 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host1.num (line226_1.map toLinePoint) ++ run226_1.par_0.ls)) : HostLabels) *
        labelValue d run226_1.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 1) (hostDots 1) d (.vertex true [1, 2, 3, 1, 2, 3] 2
        1 0) line226_1 :=
  pauli_line (M := Host1.products) (P := run226_1.par_0) (T := run226_1.table)
      (ps := run226_1.parts) (i := 1) (j := 2) (e := 4) (FY := run226_1.FY) (FX := run226_1.FX)
      (qs := run226_1.labels) (Host1.matches_num d) (hostPhotons_spec 1).1 (by decide +kernel) rfl
      run226_1.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run226_1.reg_zero
      run226_1.tested (by decide +kernel) run226_1.entry_1 run226_1.entry_2 run226_1.entry_4
      run226_1.clean_1 run226_1.clean_2 run226_1.labels_tested run226_1.labels_ok [1, 2, 3, 1, 2, 3]
      2 1 0

/-- The line `123*123` on the host 1. -/
def line227_0 : List (Word.Point 4) := [.photon 1, .photon 2, .photon 3, .external, .photon 1, .photon 2, .photon 3]
/-- **The value of this line in the factor `pauli [1, 2, 3, 1, 2, 3] place 3 j 0 k 0`**, from its run. -/
theorem value227_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host1.num (line227_0.map toLinePoint) ++ run227_0.par_0.ls)) : HostLabels) *
        labelValue d run227_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 1) (hostDots 1) d (.vertex true [1, 2, 3, 1, 2, 3] 3
        0 0) line227_0 :=
  pauli_line (M := Host1.products) (P := run227_0.par_0) (T := run227_0.table)
      (ps := run227_0.parts) (i := 1) (j := 2) (e := 4) (FY := run227_0.FY) (FX := run227_0.FX)
      (qs := run227_0.labels) (Host1.matches_num d) (hostPhotons_spec 1).1 (by decide +kernel) rfl
      run227_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run227_0.reg_zero
      run227_0.tested (by decide +kernel) run227_0.entry_1 run227_0.entry_2 run227_0.entry_4
      run227_0.clean_1 run227_0.clean_2 run227_0.labels_tested run227_0.labels_ok [1, 2, 3, 1, 2, 3]
      3 0 0

/-- The line `123*12o3` on the host 1. -/
def line228_0 : List (Word.Point 4) := [.photon 1, .photon 2, .photon 3, .external, .photon 1, .photon 2, .unit, .photon 3]
/-- **The value of this line in the factor `pauli [1, 2, 3, 1, 2, 3] place 3 j 0 k 1`**, from its run. -/
theorem value228_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host1.num (line228_0.map toLinePoint) ++ run228_0.par_0.ls)) : HostLabels) *
        labelValue d run228_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 1) (hostDots 1) d (.vertex true [1, 2, 3, 1, 2, 3] 3
        0 1) line228_0 :=
  pauli_line (M := Host1.products) (P := run228_0.par_0) (T := run228_0.table)
      (ps := run228_0.parts) (i := 1) (j := 2) (e := 4) (FY := run228_0.FY) (FX := run228_0.FX)
      (qs := run228_0.labels) (Host1.matches_num d) (hostPhotons_spec 1).1 (by decide +kernel) rfl
      run228_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run228_0.reg_zero
      run228_0.tested (by decide +kernel) run228_0.entry_1 run228_0.entry_2 run228_0.entry_4
      run228_0.clean_1 run228_0.clean_2 run228_0.labels_tested run228_0.labels_ok [1, 2, 3, 1, 2, 3]
      3 0 1

/-- The line `123*1o23` on the host 1. -/
def line228_1 : List (Word.Point 4) := [.photon 1, .photon 2, .photon 3, .external, .photon 1, .unit, .photon 2, .photon 3]
/-- **The value of this line in the factor `pauli [1, 2, 3, 1, 2, 3] place 3 j 0 k 1`**, from its run. -/
theorem value228_1 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host1.num (line228_1.map toLinePoint) ++ run228_1.par_0.ls)) : HostLabels) *
        labelValue d run228_1.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 1) (hostDots 1) d (.vertex true [1, 2, 3, 1, 2, 3] 3
        0 1) line228_1 :=
  pauli_line (M := Host1.products) (P := run228_1.par_0) (T := run228_1.table)
      (ps := run228_1.parts) (i := 1) (j := 2) (e := 4) (FY := run228_1.FY) (FX := run228_1.FX)
      (qs := run228_1.labels) (Host1.matches_num d) (hostPhotons_spec 1).1 (by decide +kernel) rfl
      run228_1.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run228_1.reg_zero
      run228_1.tested (by decide +kernel) run228_1.entry_1 run228_1.entry_2 run228_1.entry_4
      run228_1.clean_1 run228_1.clean_2 run228_1.labels_tested run228_1.labels_ok [1, 2, 3, 1, 2, 3]
      3 0 1

/-- The line `123*o123` on the host 1. -/
def line228_2 : List (Word.Point 4) := [.photon 1, .photon 2, .photon 3, .external, .unit, .photon 1, .photon 2, .photon 3]
/-- **The value of this line in the factor `pauli [1, 2, 3, 1, 2, 3] place 3 j 0 k 1`**, from its run. -/
theorem value228_2 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host1.num (line228_2.map toLinePoint) ++ run228_2.par_0.ls)) : HostLabels) *
        labelValue d run228_2.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 1) (hostDots 1) d (.vertex true [1, 2, 3, 1, 2, 3] 3
        0 1) line228_2 :=
  pauli_line (M := Host1.products) (P := run228_2.par_0) (T := run228_2.table)
      (ps := run228_2.parts) (i := 1) (j := 2) (e := 4) (FY := run228_2.FY) (FX := run228_2.FX)
      (qs := run228_2.labels) (Host1.matches_num d) (hostPhotons_spec 1).1 (by decide +kernel) rfl
      run228_2.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run228_2.reg_zero
      run228_2.tested (by decide +kernel) run228_2.entry_1 run228_2.entry_2 run228_2.entry_4
      run228_2.clean_1 run228_2.clean_2 run228_2.labels_tested run228_2.labels_ok [1, 2, 3, 1, 2, 3]
      3 0 1

end QED.FourLoop.GroupV.FactorRuns
