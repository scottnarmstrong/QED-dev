/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.TraceLabels.HostData
public import QED.FourLoop.GroupV.TraceLabels.FactorLines
public import QED.FourLoop.GroupV.FactorRuns.Runs20

/-!
# Values of the lines of factors from their runs, part 20

For each run of the part: its line, and the theorem that the last register is the value of the line,
up to the monomial of the photons and lines and a number. Written by a program.
-/

set_option Elab.async false

@[expose] public section

open QED.DimReg.GaussCert
open QED.FourLoop.LineTrace (lineNos massTerms chargeTerms)
open QED.FourLoop.LineTrace.PackedSound
open QED.FourLoop.GroupV.TraceLabels
open QED.FourLoop.GroupV.Word hiding Point

namespace QED.FourLoop.GroupV.FactorRuns

/-- The line `213o*132` on the host 2. -/
def line318_0 : List (Word.Point 4) := [.photon 2, .photon 1, .photon 3, .unit, .external, .photon 1, .photon 3, .photon 2]
/-- **The value of this line in the factor `pauli [2, 1, 3, 1, 3, 2] place 3 j 1 k 0`**, from its run. -/
theorem value318_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line318_0.map toLinePoint) ++ run318_0.par_0.ls)) : HostLabels) *
        labelValue d run318_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex true [2, 1, 3, 1, 3, 2] 3
        1 0) line318_0 :=
  pauli_line (M := Host2.products) (P := run318_0.par_0) (T := run318_0.table)
      (ps := run318_0.parts) (i := 1) (j := 2) (e := 4) (FY := run318_0.FY) (FX := run318_0.FX)
      (qs := run318_0.labels) (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) rfl
      run318_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run318_0.reg_zero
      run318_0.tested (by decide +kernel) run318_0.entry_1 run318_0.entry_2 run318_0.entry_4
      run318_0.clean_1 run318_0.clean_2 run318_0.labels_tested run318_0.labels_ok [2, 1, 3, 1, 3, 2]
      3 1 0

/-- The line `21o3*132` on the host 2. -/
def line318_1 : List (Word.Point 4) := [.photon 2, .photon 1, .unit, .photon 3, .external, .photon 1, .photon 3, .photon 2]
/-- **The value of this line in the factor `pauli [2, 1, 3, 1, 3, 2] place 3 j 1 k 0`**, from its run. -/
theorem value318_1 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line318_1.map toLinePoint) ++ run318_1.par_0.ls)) : HostLabels) *
        labelValue d run318_1.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex true [2, 1, 3, 1, 3, 2] 3
        1 0) line318_1 :=
  pauli_line (M := Host2.products) (P := run318_1.par_0) (T := run318_1.table)
      (ps := run318_1.parts) (i := 1) (j := 2) (e := 4) (FY := run318_1.FY) (FX := run318_1.FX)
      (qs := run318_1.labels) (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) rfl
      run318_1.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run318_1.reg_zero
      run318_1.tested (by decide +kernel) run318_1.entry_1 run318_1.entry_2 run318_1.entry_4
      run318_1.clean_1 run318_1.clean_2 run318_1.labels_tested run318_1.labels_ok [2, 1, 3, 1, 3, 2]
      3 1 0

/-- The line `2o13*132` on the host 2. -/
def line318_2 : List (Word.Point 4) := [.photon 2, .unit, .photon 1, .photon 3, .external, .photon 1, .photon 3, .photon 2]
/-- **The value of this line in the factor `pauli [2, 1, 3, 1, 3, 2] place 3 j 1 k 0`**, from its run. -/
theorem value318_2 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line318_2.map toLinePoint) ++ run318_2.par_0.ls)) : HostLabels) *
        labelValue d run318_2.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex true [2, 1, 3, 1, 3, 2] 3
        1 0) line318_2 :=
  pauli_line (M := Host2.products) (P := run318_2.par_0) (T := run318_2.table)
      (ps := run318_2.parts) (i := 1) (j := 2) (e := 4) (FY := run318_2.FY) (FX := run318_2.FX)
      (qs := run318_2.labels) (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) rfl
      run318_2.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run318_2.reg_zero
      run318_2.tested (by decide +kernel) run318_2.entry_1 run318_2.entry_2 run318_2.entry_4
      run318_2.clean_1 run318_2.clean_2 run318_2.labels_tested run318_2.labels_ok [2, 1, 3, 1, 3, 2]
      3 1 0

/-- The line `2131*32` on the host 2. -/
def line319_0 : List (Word.Point 4) := [.photon 2, .photon 1, .photon 3, .photon 1, .external, .photon 3, .photon 2]
/-- **The value of this line in the factor `pauli [2, 1, 3, 1, 3, 2] place 4 j 0 k 0`**, from its run. -/
theorem value319_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line319_0.map toLinePoint) ++ run319_0.par_0.ls)) : HostLabels) *
        labelValue d run319_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex true [2, 1, 3, 1, 3, 2] 4
        0 0) line319_0 :=
  pauli_line (M := Host2.products) (P := run319_0.par_0) (T := run319_0.table)
      (ps := run319_0.parts) (i := 1) (j := 2) (e := 4) (FY := run319_0.FY) (FX := run319_0.FX)
      (qs := run319_0.labels) (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) rfl
      run319_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run319_0.reg_zero
      run319_0.tested (by decide +kernel) run319_0.entry_1 run319_0.entry_2 run319_0.entry_4
      run319_0.clean_1 run319_0.clean_2 run319_0.labels_tested run319_0.labels_ok [2, 1, 3, 1, 3, 2]
      4 0 0

/-- The line `2131*3o2` on the host 2. -/
def line320_0 : List (Word.Point 4) := [.photon 2, .photon 1, .photon 3, .photon 1, .external, .photon 3, .unit, .photon 2]
/-- **The value of this line in the factor `pauli [2, 1, 3, 1, 3, 2] place 4 j 0 k 1`**, from its run. -/
theorem value320_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line320_0.map toLinePoint) ++ run320_0.par_0.ls)) : HostLabels) *
        labelValue d run320_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex true [2, 1, 3, 1, 3, 2] 4
        0 1) line320_0 :=
  pauli_line (M := Host2.products) (P := run320_0.par_0) (T := run320_0.table)
      (ps := run320_0.parts) (i := 1) (j := 2) (e := 4) (FY := run320_0.FY) (FX := run320_0.FX)
      (qs := run320_0.labels) (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) rfl
      run320_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run320_0.reg_zero
      run320_0.tested (by decide +kernel) run320_0.entry_1 run320_0.entry_2 run320_0.entry_4
      run320_0.clean_1 run320_0.clean_2 run320_0.labels_tested run320_0.labels_ok [2, 1, 3, 1, 3, 2]
      4 0 1

/-- The line `2131*o32` on the host 2. -/
def line320_1 : List (Word.Point 4) := [.photon 2, .photon 1, .photon 3, .photon 1, .external, .unit, .photon 3, .photon 2]
/-- **The value of this line in the factor `pauli [2, 1, 3, 1, 3, 2] place 4 j 0 k 1`**, from its run. -/
theorem value320_1 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line320_1.map toLinePoint) ++ run320_1.par_0.ls)) : HostLabels) *
        labelValue d run320_1.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex true [2, 1, 3, 1, 3, 2] 4
        0 1) line320_1 :=
  pauli_line (M := Host2.products) (P := run320_1.par_0) (T := run320_1.table)
      (ps := run320_1.parts) (i := 1) (j := 2) (e := 4) (FY := run320_1.FY) (FX := run320_1.FX)
      (qs := run320_1.labels) (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) rfl
      run320_1.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run320_1.reg_zero
      run320_1.tested (by decide +kernel) run320_1.entry_1 run320_1.entry_2 run320_1.entry_4
      run320_1.clean_1 run320_1.clean_2 run320_1.labels_tested run320_1.labels_ok [2, 1, 3, 1, 3, 2]
      4 0 1

/-- The line `2131o*32` on the host 2. -/
def line321_0 : List (Word.Point 4) := [.photon 2, .photon 1, .photon 3, .photon 1, .unit, .external, .photon 3, .photon 2]
/-- **The value of this line in the factor `pauli [2, 1, 3, 1, 3, 2] place 4 j 1 k 0`**, from its run. -/
theorem value321_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line321_0.map toLinePoint) ++ run321_0.par_0.ls)) : HostLabels) *
        labelValue d run321_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex true [2, 1, 3, 1, 3, 2] 4
        1 0) line321_0 :=
  pauli_line (M := Host2.products) (P := run321_0.par_0) (T := run321_0.table)
      (ps := run321_0.parts) (i := 1) (j := 2) (e := 4) (FY := run321_0.FY) (FX := run321_0.FX)
      (qs := run321_0.labels) (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) rfl
      run321_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run321_0.reg_zero
      run321_0.tested (by decide +kernel) run321_0.entry_1 run321_0.entry_2 run321_0.entry_4
      run321_0.clean_1 run321_0.clean_2 run321_0.labels_tested run321_0.labels_ok [2, 1, 3, 1, 3, 2]
      4 1 0

/-- The line `213o1*32` on the host 2. -/
def line321_1 : List (Word.Point 4) := [.photon 2, .photon 1, .photon 3, .unit, .photon 1, .external, .photon 3, .photon 2]
/-- **The value of this line in the factor `pauli [2, 1, 3, 1, 3, 2] place 4 j 1 k 0`**, from its run. -/
theorem value321_1 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line321_1.map toLinePoint) ++ run321_1.par_0.ls)) : HostLabels) *
        labelValue d run321_1.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex true [2, 1, 3, 1, 3, 2] 4
        1 0) line321_1 :=
  pauli_line (M := Host2.products) (P := run321_1.par_0) (T := run321_1.table)
      (ps := run321_1.parts) (i := 1) (j := 2) (e := 4) (FY := run321_1.FY) (FX := run321_1.FX)
      (qs := run321_1.labels) (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) rfl
      run321_1.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run321_1.reg_zero
      run321_1.tested (by decide +kernel) run321_1.entry_1 run321_1.entry_2 run321_1.entry_4
      run321_1.clean_1 run321_1.clean_2 run321_1.labels_tested run321_1.labels_ok [2, 1, 3, 1, 3, 2]
      4 1 0

/-- The line `21o31*32` on the host 2. -/
def line321_2 : List (Word.Point 4) := [.photon 2, .photon 1, .unit, .photon 3, .photon 1, .external, .photon 3, .photon 2]
/-- **The value of this line in the factor `pauli [2, 1, 3, 1, 3, 2] place 4 j 1 k 0`**, from its run. -/
theorem value321_2 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line321_2.map toLinePoint) ++ run321_2.par_0.ls)) : HostLabels) *
        labelValue d run321_2.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex true [2, 1, 3, 1, 3, 2] 4
        1 0) line321_2 :=
  pauli_line (M := Host2.products) (P := run321_2.par_0) (T := run321_2.table)
      (ps := run321_2.parts) (i := 1) (j := 2) (e := 4) (FY := run321_2.FY) (FX := run321_2.FX)
      (qs := run321_2.labels) (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) rfl
      run321_2.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run321_2.reg_zero
      run321_2.tested (by decide +kernel) run321_2.entry_1 run321_2.entry_2 run321_2.entry_4
      run321_2.clean_1 run321_2.clean_2 run321_2.labels_tested run321_2.labels_ok [2, 1, 3, 1, 3, 2]
      4 1 0

/-- The line `2o131*32` on the host 2. -/
def line321_3 : List (Word.Point 4) := [.photon 2, .unit, .photon 1, .photon 3, .photon 1, .external, .photon 3, .photon 2]
/-- **The value of this line in the factor `pauli [2, 1, 3, 1, 3, 2] place 4 j 1 k 0`**, from its run. -/
theorem value321_3 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line321_3.map toLinePoint) ++ run321_3.par_0.ls)) : HostLabels) *
        labelValue d run321_3.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex true [2, 1, 3, 1, 3, 2] 4
        1 0) line321_3 :=
  pauli_line (M := Host2.products) (P := run321_3.par_0) (T := run321_3.table)
      (ps := run321_3.parts) (i := 1) (j := 2) (e := 4) (FY := run321_3.FY) (FX := run321_3.FX)
      (qs := run321_3.labels) (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) rfl
      run321_3.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run321_3.reg_zero
      run321_3.tested (by decide +kernel) run321_3.entry_1 run321_3.entry_2 run321_3.entry_4
      run321_3.clean_1 run321_3.clean_2 run321_3.labels_tested run321_3.labels_ok [2, 1, 3, 1, 3, 2]
      4 1 0

/-- The line `21313*2` on the host 2. -/
def line322_0 : List (Word.Point 4) := [.photon 2, .photon 1, .photon 3, .photon 1, .photon 3, .external, .photon 2]
/-- **The value of this line in the factor `pauli [2, 1, 3, 1, 3, 2] place 5 j 0 k 0`**, from its run. -/
theorem value322_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line322_0.map toLinePoint) ++ run322_0.par_0.ls)) : HostLabels) *
        labelValue d run322_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex true [2, 1, 3, 1, 3, 2] 5
        0 0) line322_0 :=
  pauli_line (M := Host2.products) (P := run322_0.par_0) (T := run322_0.table)
      (ps := run322_0.parts) (i := 1) (j := 2) (e := 4) (FY := run322_0.FY) (FX := run322_0.FX)
      (qs := run322_0.labels) (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) rfl
      run322_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run322_0.reg_zero
      run322_0.tested (by decide +kernel) run322_0.entry_1 run322_0.entry_2 run322_0.entry_4
      run322_0.clean_1 run322_0.clean_2 run322_0.labels_tested run322_0.labels_ok [2, 1, 3, 1, 3, 2]
      5 0 0

/-- The line `21313o*2` on the host 2. -/
def line324_0 : List (Word.Point 4) := [.photon 2, .photon 1, .photon 3, .photon 1, .photon 3, .unit, .external, .photon 2]
/-- **The value of this line in the factor `pauli [2, 1, 3, 1, 3, 2] place 5 j 1 k 0`**, from its run. -/
theorem value324_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line324_0.map toLinePoint) ++ run324_0.par_0.ls)) : HostLabels) *
        labelValue d run324_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex true [2, 1, 3, 1, 3, 2] 5
        1 0) line324_0 :=
  pauli_line (M := Host2.products) (P := run324_0.par_0) (T := run324_0.table)
      (ps := run324_0.parts) (i := 1) (j := 2) (e := 4) (FY := run324_0.FY) (FX := run324_0.FX)
      (qs := run324_0.labels) (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) rfl
      run324_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run324_0.reg_zero
      run324_0.tested (by decide +kernel) run324_0.entry_1 run324_0.entry_2 run324_0.entry_4
      run324_0.clean_1 run324_0.clean_2 run324_0.labels_tested run324_0.labels_ok [2, 1, 3, 1, 3, 2]
      5 1 0

/-- The line `2131o3*2` on the host 2. -/
def line324_1 : List (Word.Point 4) := [.photon 2, .photon 1, .photon 3, .photon 1, .unit, .photon 3, .external, .photon 2]
/-- **The value of this line in the factor `pauli [2, 1, 3, 1, 3, 2] place 5 j 1 k 0`**, from its run. -/
theorem value324_1 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line324_1.map toLinePoint) ++ run324_1.par_0.ls)) : HostLabels) *
        labelValue d run324_1.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex true [2, 1, 3, 1, 3, 2] 5
        1 0) line324_1 :=
  pauli_line (M := Host2.products) (P := run324_1.par_0) (T := run324_1.table)
      (ps := run324_1.parts) (i := 1) (j := 2) (e := 4) (FY := run324_1.FY) (FX := run324_1.FX)
      (qs := run324_1.labels) (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) rfl
      run324_1.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run324_1.reg_zero
      run324_1.tested (by decide +kernel) run324_1.entry_1 run324_1.entry_2 run324_1.entry_4
      run324_1.clean_1 run324_1.clean_2 run324_1.labels_tested run324_1.labels_ok [2, 1, 3, 1, 3, 2]
      5 1 0

/-- The line `213o13*2` on the host 2. -/
def line324_2 : List (Word.Point 4) := [.photon 2, .photon 1, .photon 3, .unit, .photon 1, .photon 3, .external, .photon 2]
/-- **The value of this line in the factor `pauli [2, 1, 3, 1, 3, 2] place 5 j 1 k 0`**, from its run. -/
theorem value324_2 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line324_2.map toLinePoint) ++ run324_2.par_0.ls)) : HostLabels) *
        labelValue d run324_2.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex true [2, 1, 3, 1, 3, 2] 5
        1 0) line324_2 :=
  pauli_line (M := Host2.products) (P := run324_2.par_0) (T := run324_2.table)
      (ps := run324_2.parts) (i := 1) (j := 2) (e := 4) (FY := run324_2.FY) (FX := run324_2.FX)
      (qs := run324_2.labels) (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) rfl
      run324_2.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run324_2.reg_zero
      run324_2.tested (by decide +kernel) run324_2.entry_1 run324_2.entry_2 run324_2.entry_4
      run324_2.clean_1 run324_2.clean_2 run324_2.labels_tested run324_2.labels_ok [2, 1, 3, 1, 3, 2]
      5 1 0

/-- The line `21o313*2` on the host 2. -/
def line324_3 : List (Word.Point 4) := [.photon 2, .photon 1, .unit, .photon 3, .photon 1, .photon 3, .external, .photon 2]
/-- **The value of this line in the factor `pauli [2, 1, 3, 1, 3, 2] place 5 j 1 k 0`**, from its run. -/
theorem value324_3 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line324_3.map toLinePoint) ++ run324_3.par_0.ls)) : HostLabels) *
        labelValue d run324_3.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex true [2, 1, 3, 1, 3, 2] 5
        1 0) line324_3 :=
  pauli_line (M := Host2.products) (P := run324_3.par_0) (T := run324_3.table)
      (ps := run324_3.parts) (i := 1) (j := 2) (e := 4) (FY := run324_3.FY) (FX := run324_3.FX)
      (qs := run324_3.labels) (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) rfl
      run324_3.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run324_3.reg_zero
      run324_3.tested (by decide +kernel) run324_3.entry_1 run324_3.entry_2 run324_3.entry_4
      run324_3.clean_1 run324_3.clean_2 run324_3.labels_tested run324_3.labels_ok [2, 1, 3, 1, 3, 2]
      5 1 0

/-- The line `2o1313*2` on the host 2. -/
def line324_4 : List (Word.Point 4) := [.photon 2, .unit, .photon 1, .photon 3, .photon 1, .photon 3, .external, .photon 2]
/-- **The value of this line in the factor `pauli [2, 1, 3, 1, 3, 2] place 5 j 1 k 0`**, from its run. -/
theorem value324_4 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line324_4.map toLinePoint) ++ run324_4.par_0.ls)) : HostLabels) *
        labelValue d run324_4.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex true [2, 1, 3, 1, 3, 2] 5
        1 0) line324_4 :=
  pauli_line (M := Host2.products) (P := run324_4.par_0) (T := run324_4.table)
      (ps := run324_4.parts) (i := 1) (j := 2) (e := 4) (FY := run324_4.FY) (FX := run324_4.FX)
      (qs := run324_4.labels) (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) rfl
      run324_4.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run324_4.reg_zero
      run324_4.tested (by decide +kernel) run324_4.entry_1 run324_4.entry_2 run324_4.entry_4
      run324_4.clean_1 run324_4.clean_2 run324_4.labels_tested run324_4.labels_ok [2, 1, 3, 1, 3, 2]
      5 1 0

end QED.FourLoop.GroupV.FactorRuns
