/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.TraceLabels.HostData
public import QED.FourLoop.GroupV.TraceLabels.FactorLines
public import QED.FourLoop.GroupV.FactorRuns.Runs19

/-!
# Values of the lines of factors from their runs, part 19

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

/-- The line `2*1313o2` on the host 2. -/
def line311_0 : List (Word.Point 4) := [.photon 2, .external, .photon 1, .photon 3, .photon 1, .photon 3, .unit, .photon 2]
/-- **The value of this line in the factor `pauli [2, 1, 3, 1, 3, 2] place 1 j 0 k 1`**, from its run. -/
theorem value311_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line311_0.map toLinePoint) ++ run311_0.par_0.ls)) : HostLabels) *
        labelValue d run311_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex true [2, 1, 3, 1, 3, 2] 1
        0 1) line311_0 :=
  pauli_line (M := Host2.products) (P := run311_0.par_0) (T := run311_0.table)
      (ps := run311_0.parts) (i := 1) (j := 2) (e := 4) (FY := run311_0.FY) (FX := run311_0.FX)
      (qs := run311_0.labels) (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) rfl
      run311_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run311_0.reg_zero
      run311_0.tested (by decide +kernel) run311_0.entry_1 run311_0.entry_2 run311_0.entry_4
      run311_0.clean_1 run311_0.clean_2 run311_0.labels_tested run311_0.labels_ok [2, 1, 3, 1, 3, 2]
      1 0 1

/-- The line `2*131o32` on the host 2. -/
def line311_1 : List (Word.Point 4) := [.photon 2, .external, .photon 1, .photon 3, .photon 1, .unit, .photon 3, .photon 2]
/-- **The value of this line in the factor `pauli [2, 1, 3, 1, 3, 2] place 1 j 0 k 1`**, from its run. -/
theorem value311_1 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line311_1.map toLinePoint) ++ run311_1.par_0.ls)) : HostLabels) *
        labelValue d run311_1.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex true [2, 1, 3, 1, 3, 2] 1
        0 1) line311_1 :=
  pauli_line (M := Host2.products) (P := run311_1.par_0) (T := run311_1.table)
      (ps := run311_1.parts) (i := 1) (j := 2) (e := 4) (FY := run311_1.FY) (FX := run311_1.FX)
      (qs := run311_1.labels) (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) rfl
      run311_1.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run311_1.reg_zero
      run311_1.tested (by decide +kernel) run311_1.entry_1 run311_1.entry_2 run311_1.entry_4
      run311_1.clean_1 run311_1.clean_2 run311_1.labels_tested run311_1.labels_ok [2, 1, 3, 1, 3, 2]
      1 0 1

/-- The line `2*13o132` on the host 2. -/
def line311_2 : List (Word.Point 4) := [.photon 2, .external, .photon 1, .photon 3, .unit, .photon 1, .photon 3, .photon 2]
/-- **The value of this line in the factor `pauli [2, 1, 3, 1, 3, 2] place 1 j 0 k 1`**, from its run. -/
theorem value311_2 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line311_2.map toLinePoint) ++ run311_2.par_0.ls)) : HostLabels) *
        labelValue d run311_2.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex true [2, 1, 3, 1, 3, 2] 1
        0 1) line311_2 :=
  pauli_line (M := Host2.products) (P := run311_2.par_0) (T := run311_2.table)
      (ps := run311_2.parts) (i := 1) (j := 2) (e := 4) (FY := run311_2.FY) (FX := run311_2.FX)
      (qs := run311_2.labels) (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) rfl
      run311_2.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run311_2.reg_zero
      run311_2.tested (by decide +kernel) run311_2.entry_1 run311_2.entry_2 run311_2.entry_4
      run311_2.clean_1 run311_2.clean_2 run311_2.labels_tested run311_2.labels_ok [2, 1, 3, 1, 3, 2]
      1 0 1

/-- The line `2*1o3132` on the host 2. -/
def line311_3 : List (Word.Point 4) := [.photon 2, .external, .photon 1, .unit, .photon 3, .photon 1, .photon 3, .photon 2]
/-- **The value of this line in the factor `pauli [2, 1, 3, 1, 3, 2] place 1 j 0 k 1`**, from its run. -/
theorem value311_3 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line311_3.map toLinePoint) ++ run311_3.par_0.ls)) : HostLabels) *
        labelValue d run311_3.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex true [2, 1, 3, 1, 3, 2] 1
        0 1) line311_3 :=
  pauli_line (M := Host2.products) (P := run311_3.par_0) (T := run311_3.table)
      (ps := run311_3.parts) (i := 1) (j := 2) (e := 4) (FY := run311_3.FY) (FX := run311_3.FX)
      (qs := run311_3.labels) (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) rfl
      run311_3.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run311_3.reg_zero
      run311_3.tested (by decide +kernel) run311_3.entry_1 run311_3.entry_2 run311_3.entry_4
      run311_3.clean_1 run311_3.clean_2 run311_3.labels_tested run311_3.labels_ok [2, 1, 3, 1, 3, 2]
      1 0 1

/-- The line `2*o13132` on the host 2. -/
def line311_4 : List (Word.Point 4) := [.photon 2, .external, .unit, .photon 1, .photon 3, .photon 1, .photon 3, .photon 2]
/-- **The value of this line in the factor `pauli [2, 1, 3, 1, 3, 2] place 1 j 0 k 1`**, from its run. -/
theorem value311_4 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line311_4.map toLinePoint) ++ run311_4.par_0.ls)) : HostLabels) *
        labelValue d run311_4.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex true [2, 1, 3, 1, 3, 2] 1
        0 1) line311_4 :=
  pauli_line (M := Host2.products) (P := run311_4.par_0) (T := run311_4.table)
      (ps := run311_4.parts) (i := 1) (j := 2) (e := 4) (FY := run311_4.FY) (FX := run311_4.FX)
      (qs := run311_4.labels) (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) rfl
      run311_4.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run311_4.reg_zero
      run311_4.tested (by decide +kernel) run311_4.entry_1 run311_4.entry_2 run311_4.entry_4
      run311_4.clean_1 run311_4.clean_2 run311_4.labels_tested run311_4.labels_ok [2, 1, 3, 1, 3, 2]
      1 0 1

/-- The line `21*3132` on the host 2. -/
def line313_0 : List (Word.Point 4) := [.photon 2, .photon 1, .external, .photon 3, .photon 1, .photon 3, .photon 2]
/-- **The value of this line in the factor `pauli [2, 1, 3, 1, 3, 2] place 2 j 0 k 0`**, from its run. -/
theorem value313_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line313_0.map toLinePoint) ++ run313_0.par_0.ls)) : HostLabels) *
        labelValue d run313_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex true [2, 1, 3, 1, 3, 2] 2
        0 0) line313_0 :=
  pauli_line (M := Host2.products) (P := run313_0.par_0) (T := run313_0.table)
      (ps := run313_0.parts) (i := 1) (j := 2) (e := 4) (FY := run313_0.FY) (FX := run313_0.FX)
      (qs := run313_0.labels) (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) rfl
      run313_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run313_0.reg_zero
      run313_0.tested (by decide +kernel) run313_0.entry_1 run313_0.entry_2 run313_0.entry_4
      run313_0.clean_1 run313_0.clean_2 run313_0.labels_tested run313_0.labels_ok [2, 1, 3, 1, 3, 2]
      2 0 0

/-- The line `21*313o2` on the host 2. -/
def line314_0 : List (Word.Point 4) := [.photon 2, .photon 1, .external, .photon 3, .photon 1, .photon 3, .unit, .photon 2]
/-- **The value of this line in the factor `pauli [2, 1, 3, 1, 3, 2] place 2 j 0 k 1`**, from its run. -/
theorem value314_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line314_0.map toLinePoint) ++ run314_0.par_0.ls)) : HostLabels) *
        labelValue d run314_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex true [2, 1, 3, 1, 3, 2] 2
        0 1) line314_0 :=
  pauli_line (M := Host2.products) (P := run314_0.par_0) (T := run314_0.table)
      (ps := run314_0.parts) (i := 1) (j := 2) (e := 4) (FY := run314_0.FY) (FX := run314_0.FX)
      (qs := run314_0.labels) (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) rfl
      run314_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run314_0.reg_zero
      run314_0.tested (by decide +kernel) run314_0.entry_1 run314_0.entry_2 run314_0.entry_4
      run314_0.clean_1 run314_0.clean_2 run314_0.labels_tested run314_0.labels_ok [2, 1, 3, 1, 3, 2]
      2 0 1

/-- The line `21*31o32` on the host 2. -/
def line314_1 : List (Word.Point 4) := [.photon 2, .photon 1, .external, .photon 3, .photon 1, .unit, .photon 3, .photon 2]
/-- **The value of this line in the factor `pauli [2, 1, 3, 1, 3, 2] place 2 j 0 k 1`**, from its run. -/
theorem value314_1 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line314_1.map toLinePoint) ++ run314_1.par_0.ls)) : HostLabels) *
        labelValue d run314_1.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex true [2, 1, 3, 1, 3, 2] 2
        0 1) line314_1 :=
  pauli_line (M := Host2.products) (P := run314_1.par_0) (T := run314_1.table)
      (ps := run314_1.parts) (i := 1) (j := 2) (e := 4) (FY := run314_1.FY) (FX := run314_1.FX)
      (qs := run314_1.labels) (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) rfl
      run314_1.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run314_1.reg_zero
      run314_1.tested (by decide +kernel) run314_1.entry_1 run314_1.entry_2 run314_1.entry_4
      run314_1.clean_1 run314_1.clean_2 run314_1.labels_tested run314_1.labels_ok [2, 1, 3, 1, 3, 2]
      2 0 1

/-- The line `21*3o132` on the host 2. -/
def line314_2 : List (Word.Point 4) := [.photon 2, .photon 1, .external, .photon 3, .unit, .photon 1, .photon 3, .photon 2]
/-- **The value of this line in the factor `pauli [2, 1, 3, 1, 3, 2] place 2 j 0 k 1`**, from its run. -/
theorem value314_2 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line314_2.map toLinePoint) ++ run314_2.par_0.ls)) : HostLabels) *
        labelValue d run314_2.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex true [2, 1, 3, 1, 3, 2] 2
        0 1) line314_2 :=
  pauli_line (M := Host2.products) (P := run314_2.par_0) (T := run314_2.table)
      (ps := run314_2.parts) (i := 1) (j := 2) (e := 4) (FY := run314_2.FY) (FX := run314_2.FX)
      (qs := run314_2.labels) (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) rfl
      run314_2.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run314_2.reg_zero
      run314_2.tested (by decide +kernel) run314_2.entry_1 run314_2.entry_2 run314_2.entry_4
      run314_2.clean_1 run314_2.clean_2 run314_2.labels_tested run314_2.labels_ok [2, 1, 3, 1, 3, 2]
      2 0 1

/-- The line `21*o3132` on the host 2. -/
def line314_3 : List (Word.Point 4) := [.photon 2, .photon 1, .external, .unit, .photon 3, .photon 1, .photon 3, .photon 2]
/-- **The value of this line in the factor `pauli [2, 1, 3, 1, 3, 2] place 2 j 0 k 1`**, from its run. -/
theorem value314_3 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line314_3.map toLinePoint) ++ run314_3.par_0.ls)) : HostLabels) *
        labelValue d run314_3.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex true [2, 1, 3, 1, 3, 2] 2
        0 1) line314_3 :=
  pauli_line (M := Host2.products) (P := run314_3.par_0) (T := run314_3.table)
      (ps := run314_3.parts) (i := 1) (j := 2) (e := 4) (FY := run314_3.FY) (FX := run314_3.FX)
      (qs := run314_3.labels) (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) rfl
      run314_3.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run314_3.reg_zero
      run314_3.tested (by decide +kernel) run314_3.entry_1 run314_3.entry_2 run314_3.entry_4
      run314_3.clean_1 run314_3.clean_2 run314_3.labels_tested run314_3.labels_ok [2, 1, 3, 1, 3, 2]
      2 0 1

/-- The line `21o*3132` on the host 2. -/
def line315_0 : List (Word.Point 4) := [.photon 2, .photon 1, .unit, .external, .photon 3, .photon 1, .photon 3, .photon 2]
/-- **The value of this line in the factor `pauli [2, 1, 3, 1, 3, 2] place 2 j 1 k 0`**, from its run. -/
theorem value315_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line315_0.map toLinePoint) ++ run315_0.par_0.ls)) : HostLabels) *
        labelValue d run315_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex true [2, 1, 3, 1, 3, 2] 2
        1 0) line315_0 :=
  pauli_line (M := Host2.products) (P := run315_0.par_0) (T := run315_0.table)
      (ps := run315_0.parts) (i := 1) (j := 2) (e := 4) (FY := run315_0.FY) (FX := run315_0.FX)
      (qs := run315_0.labels) (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) rfl
      run315_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run315_0.reg_zero
      run315_0.tested (by decide +kernel) run315_0.entry_1 run315_0.entry_2 run315_0.entry_4
      run315_0.clean_1 run315_0.clean_2 run315_0.labels_tested run315_0.labels_ok [2, 1, 3, 1, 3, 2]
      2 1 0

/-- The line `2o1*3132` on the host 2. -/
def line315_1 : List (Word.Point 4) := [.photon 2, .unit, .photon 1, .external, .photon 3, .photon 1, .photon 3, .photon 2]
/-- **The value of this line in the factor `pauli [2, 1, 3, 1, 3, 2] place 2 j 1 k 0`**, from its run. -/
theorem value315_1 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line315_1.map toLinePoint) ++ run315_1.par_0.ls)) : HostLabels) *
        labelValue d run315_1.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex true [2, 1, 3, 1, 3, 2] 2
        1 0) line315_1 :=
  pauli_line (M := Host2.products) (P := run315_1.par_0) (T := run315_1.table)
      (ps := run315_1.parts) (i := 1) (j := 2) (e := 4) (FY := run315_1.FY) (FX := run315_1.FX)
      (qs := run315_1.labels) (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) rfl
      run315_1.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run315_1.reg_zero
      run315_1.tested (by decide +kernel) run315_1.entry_1 run315_1.entry_2 run315_1.entry_4
      run315_1.clean_1 run315_1.clean_2 run315_1.labels_tested run315_1.labels_ok [2, 1, 3, 1, 3, 2]
      2 1 0

/-- The line `213*132` on the host 2. -/
def line316_0 : List (Word.Point 4) := [.photon 2, .photon 1, .photon 3, .external, .photon 1, .photon 3, .photon 2]
/-- **The value of this line in the factor `pauli [2, 1, 3, 1, 3, 2] place 3 j 0 k 0`**, from its run. -/
theorem value316_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line316_0.map toLinePoint) ++ run316_0.par_0.ls)) : HostLabels) *
        labelValue d run316_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex true [2, 1, 3, 1, 3, 2] 3
        0 0) line316_0 :=
  pauli_line (M := Host2.products) (P := run316_0.par_0) (T := run316_0.table)
      (ps := run316_0.parts) (i := 1) (j := 2) (e := 4) (FY := run316_0.FY) (FX := run316_0.FX)
      (qs := run316_0.labels) (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) rfl
      run316_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run316_0.reg_zero
      run316_0.tested (by decide +kernel) run316_0.entry_1 run316_0.entry_2 run316_0.entry_4
      run316_0.clean_1 run316_0.clean_2 run316_0.labels_tested run316_0.labels_ok [2, 1, 3, 1, 3, 2]
      3 0 0

/-- The line `213*13o2` on the host 2. -/
def line317_0 : List (Word.Point 4) := [.photon 2, .photon 1, .photon 3, .external, .photon 1, .photon 3, .unit, .photon 2]
/-- **The value of this line in the factor `pauli [2, 1, 3, 1, 3, 2] place 3 j 0 k 1`**, from its run. -/
theorem value317_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line317_0.map toLinePoint) ++ run317_0.par_0.ls)) : HostLabels) *
        labelValue d run317_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex true [2, 1, 3, 1, 3, 2] 3
        0 1) line317_0 :=
  pauli_line (M := Host2.products) (P := run317_0.par_0) (T := run317_0.table)
      (ps := run317_0.parts) (i := 1) (j := 2) (e := 4) (FY := run317_0.FY) (FX := run317_0.FX)
      (qs := run317_0.labels) (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) rfl
      run317_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run317_0.reg_zero
      run317_0.tested (by decide +kernel) run317_0.entry_1 run317_0.entry_2 run317_0.entry_4
      run317_0.clean_1 run317_0.clean_2 run317_0.labels_tested run317_0.labels_ok [2, 1, 3, 1, 3, 2]
      3 0 1

/-- The line `213*1o32` on the host 2. -/
def line317_1 : List (Word.Point 4) := [.photon 2, .photon 1, .photon 3, .external, .photon 1, .unit, .photon 3, .photon 2]
/-- **The value of this line in the factor `pauli [2, 1, 3, 1, 3, 2] place 3 j 0 k 1`**, from its run. -/
theorem value317_1 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line317_1.map toLinePoint) ++ run317_1.par_0.ls)) : HostLabels) *
        labelValue d run317_1.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex true [2, 1, 3, 1, 3, 2] 3
        0 1) line317_1 :=
  pauli_line (M := Host2.products) (P := run317_1.par_0) (T := run317_1.table)
      (ps := run317_1.parts) (i := 1) (j := 2) (e := 4) (FY := run317_1.FY) (FX := run317_1.FX)
      (qs := run317_1.labels) (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) rfl
      run317_1.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run317_1.reg_zero
      run317_1.tested (by decide +kernel) run317_1.entry_1 run317_1.entry_2 run317_1.entry_4
      run317_1.clean_1 run317_1.clean_2 run317_1.labels_tested run317_1.labels_ok [2, 1, 3, 1, 3, 2]
      3 0 1

/-- The line `213*o132` on the host 2. -/
def line317_2 : List (Word.Point 4) := [.photon 2, .photon 1, .photon 3, .external, .unit, .photon 1, .photon 3, .photon 2]
/-- **The value of this line in the factor `pauli [2, 1, 3, 1, 3, 2] place 3 j 0 k 1`**, from its run. -/
theorem value317_2 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line317_2.map toLinePoint) ++ run317_2.par_0.ls)) : HostLabels) *
        labelValue d run317_2.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex true [2, 1, 3, 1, 3, 2] 3
        0 1) line317_2 :=
  pauli_line (M := Host2.products) (P := run317_2.par_0) (T := run317_2.table)
      (ps := run317_2.parts) (i := 1) (j := 2) (e := 4) (FY := run317_2.FY) (FX := run317_2.FX)
      (qs := run317_2.labels) (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) rfl
      run317_2.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run317_2.reg_zero
      run317_2.tested (by decide +kernel) run317_2.entry_1 run317_2.entry_2 run317_2.entry_4
      run317_2.clean_1 run317_2.clean_2 run317_2.labels_tested run317_2.labels_ok [2, 1, 3, 1, 3, 2]
      3 0 1

end QED.FourLoop.GroupV.FactorRuns
