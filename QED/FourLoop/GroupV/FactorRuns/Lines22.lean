/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.TraceLabels.HostData
public import QED.FourLoop.GroupV.TraceLabels.FactorLines
public import QED.FourLoop.GroupV.FactorRuns.Runs22

/-!
# Values of the lines of factors from their runs, part 22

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

/-- The line `231*32o1` on the host 2. -/
def line332_0 : List (Word.Point 4) := [.photon 2, .photon 3, .photon 1, .external, .photon 3, .photon 2, .unit, .photon 1]
/-- **The value of this line in the factor `pauli [2, 3, 1, 3, 2, 1] place 3 j 0 k 1`**, from its run. -/
theorem value332_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line332_0.map toLinePoint) ++ run332_0.par_0.ls)) : HostLabels) *
        labelValue d run332_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex true [2, 3, 1, 3, 2, 1] 3
        0 1) line332_0 :=
  pauli_line (M := Host2.products) (P := run332_0.par_0) (T := run332_0.table)
      (ps := run332_0.parts) (i := 1) (j := 2) (e := 4) (FY := run332_0.FY) (FX := run332_0.FX)
      (qs := run332_0.labels) (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) rfl
      run332_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run332_0.reg_zero
      run332_0.tested (by decide +kernel) run332_0.entry_1 run332_0.entry_2 run332_0.entry_4
      run332_0.clean_1 run332_0.clean_2 run332_0.labels_tested run332_0.labels_ok [2, 3, 1, 3, 2, 1]
      3 0 1

/-- The line `231*3o21` on the host 2. -/
def line332_1 : List (Word.Point 4) := [.photon 2, .photon 3, .photon 1, .external, .photon 3, .unit, .photon 2, .photon 1]
/-- **The value of this line in the factor `pauli [2, 3, 1, 3, 2, 1] place 3 j 0 k 1`**, from its run. -/
theorem value332_1 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line332_1.map toLinePoint) ++ run332_1.par_0.ls)) : HostLabels) *
        labelValue d run332_1.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex true [2, 3, 1, 3, 2, 1] 3
        0 1) line332_1 :=
  pauli_line (M := Host2.products) (P := run332_1.par_0) (T := run332_1.table)
      (ps := run332_1.parts) (i := 1) (j := 2) (e := 4) (FY := run332_1.FY) (FX := run332_1.FX)
      (qs := run332_1.labels) (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) rfl
      run332_1.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run332_1.reg_zero
      run332_1.tested (by decide +kernel) run332_1.entry_1 run332_1.entry_2 run332_1.entry_4
      run332_1.clean_1 run332_1.clean_2 run332_1.labels_tested run332_1.labels_ok [2, 3, 1, 3, 2, 1]
      3 0 1

/-- The line `231*o321` on the host 2. -/
def line332_2 : List (Word.Point 4) := [.photon 2, .photon 3, .photon 1, .external, .unit, .photon 3, .photon 2, .photon 1]
/-- **The value of this line in the factor `pauli [2, 3, 1, 3, 2, 1] place 3 j 0 k 1`**, from its run. -/
theorem value332_2 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line332_2.map toLinePoint) ++ run332_2.par_0.ls)) : HostLabels) *
        labelValue d run332_2.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex true [2, 3, 1, 3, 2, 1] 3
        0 1) line332_2 :=
  pauli_line (M := Host2.products) (P := run332_2.par_0) (T := run332_2.table)
      (ps := run332_2.parts) (i := 1) (j := 2) (e := 4) (FY := run332_2.FY) (FX := run332_2.FX)
      (qs := run332_2.labels) (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) rfl
      run332_2.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run332_2.reg_zero
      run332_2.tested (by decide +kernel) run332_2.entry_1 run332_2.entry_2 run332_2.entry_4
      run332_2.clean_1 run332_2.clean_2 run332_2.labels_tested run332_2.labels_ok [2, 3, 1, 3, 2, 1]
      3 0 1

/-- The line `231o*321` on the host 2. -/
def line333_0 : List (Word.Point 4) := [.photon 2, .photon 3, .photon 1, .unit, .external, .photon 3, .photon 2, .photon 1]
/-- **The value of this line in the factor `pauli [2, 3, 1, 3, 2, 1] place 3 j 1 k 0`**, from its run. -/
theorem value333_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line333_0.map toLinePoint) ++ run333_0.par_0.ls)) : HostLabels) *
        labelValue d run333_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex true [2, 3, 1, 3, 2, 1] 3
        1 0) line333_0 :=
  pauli_line (M := Host2.products) (P := run333_0.par_0) (T := run333_0.table)
      (ps := run333_0.parts) (i := 1) (j := 2) (e := 4) (FY := run333_0.FY) (FX := run333_0.FX)
      (qs := run333_0.labels) (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) rfl
      run333_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run333_0.reg_zero
      run333_0.tested (by decide +kernel) run333_0.entry_1 run333_0.entry_2 run333_0.entry_4
      run333_0.clean_1 run333_0.clean_2 run333_0.labels_tested run333_0.labels_ok [2, 3, 1, 3, 2, 1]
      3 1 0

/-- The line `23o1*321` on the host 2. -/
def line333_1 : List (Word.Point 4) := [.photon 2, .photon 3, .unit, .photon 1, .external, .photon 3, .photon 2, .photon 1]
/-- **The value of this line in the factor `pauli [2, 3, 1, 3, 2, 1] place 3 j 1 k 0`**, from its run. -/
theorem value333_1 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line333_1.map toLinePoint) ++ run333_1.par_0.ls)) : HostLabels) *
        labelValue d run333_1.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex true [2, 3, 1, 3, 2, 1] 3
        1 0) line333_1 :=
  pauli_line (M := Host2.products) (P := run333_1.par_0) (T := run333_1.table)
      (ps := run333_1.parts) (i := 1) (j := 2) (e := 4) (FY := run333_1.FY) (FX := run333_1.FX)
      (qs := run333_1.labels) (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) rfl
      run333_1.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run333_1.reg_zero
      run333_1.tested (by decide +kernel) run333_1.entry_1 run333_1.entry_2 run333_1.entry_4
      run333_1.clean_1 run333_1.clean_2 run333_1.labels_tested run333_1.labels_ok [2, 3, 1, 3, 2, 1]
      3 1 0

/-- The line `2o31*321` on the host 2. -/
def line333_2 : List (Word.Point 4) := [.photon 2, .unit, .photon 3, .photon 1, .external, .photon 3, .photon 2, .photon 1]
/-- **The value of this line in the factor `pauli [2, 3, 1, 3, 2, 1] place 3 j 1 k 0`**, from its run. -/
theorem value333_2 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line333_2.map toLinePoint) ++ run333_2.par_0.ls)) : HostLabels) *
        labelValue d run333_2.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex true [2, 3, 1, 3, 2, 1] 3
        1 0) line333_2 :=
  pauli_line (M := Host2.products) (P := run333_2.par_0) (T := run333_2.table)
      (ps := run333_2.parts) (i := 1) (j := 2) (e := 4) (FY := run333_2.FY) (FX := run333_2.FX)
      (qs := run333_2.labels) (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) rfl
      run333_2.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run333_2.reg_zero
      run333_2.tested (by decide +kernel) run333_2.entry_1 run333_2.entry_2 run333_2.entry_4
      run333_2.clean_1 run333_2.clean_2 run333_2.labels_tested run333_2.labels_ok [2, 3, 1, 3, 2, 1]
      3 1 0

/-- The line `2313*21` on the host 2. -/
def line334_0 : List (Word.Point 4) := [.photon 2, .photon 3, .photon 1, .photon 3, .external, .photon 2, .photon 1]
/-- **The value of this line in the factor `pauli [2, 3, 1, 3, 2, 1] place 4 j 0 k 0`**, from its run. -/
theorem value334_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line334_0.map toLinePoint) ++ run334_0.par_0.ls)) : HostLabels) *
        labelValue d run334_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex true [2, 3, 1, 3, 2, 1] 4
        0 0) line334_0 :=
  pauli_line (M := Host2.products) (P := run334_0.par_0) (T := run334_0.table)
      (ps := run334_0.parts) (i := 1) (j := 2) (e := 4) (FY := run334_0.FY) (FX := run334_0.FX)
      (qs := run334_0.labels) (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) rfl
      run334_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run334_0.reg_zero
      run334_0.tested (by decide +kernel) run334_0.entry_1 run334_0.entry_2 run334_0.entry_4
      run334_0.clean_1 run334_0.clean_2 run334_0.labels_tested run334_0.labels_ok [2, 3, 1, 3, 2, 1]
      4 0 0

/-- The line `2313*2o1` on the host 2. -/
def line335_0 : List (Word.Point 4) := [.photon 2, .photon 3, .photon 1, .photon 3, .external, .photon 2, .unit, .photon 1]
/-- **The value of this line in the factor `pauli [2, 3, 1, 3, 2, 1] place 4 j 0 k 1`**, from its run. -/
theorem value335_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line335_0.map toLinePoint) ++ run335_0.par_0.ls)) : HostLabels) *
        labelValue d run335_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex true [2, 3, 1, 3, 2, 1] 4
        0 1) line335_0 :=
  pauli_line (M := Host2.products) (P := run335_0.par_0) (T := run335_0.table)
      (ps := run335_0.parts) (i := 1) (j := 2) (e := 4) (FY := run335_0.FY) (FX := run335_0.FX)
      (qs := run335_0.labels) (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) rfl
      run335_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run335_0.reg_zero
      run335_0.tested (by decide +kernel) run335_0.entry_1 run335_0.entry_2 run335_0.entry_4
      run335_0.clean_1 run335_0.clean_2 run335_0.labels_tested run335_0.labels_ok [2, 3, 1, 3, 2, 1]
      4 0 1

/-- The line `2313*o21` on the host 2. -/
def line335_1 : List (Word.Point 4) := [.photon 2, .photon 3, .photon 1, .photon 3, .external, .unit, .photon 2, .photon 1]
/-- **The value of this line in the factor `pauli [2, 3, 1, 3, 2, 1] place 4 j 0 k 1`**, from its run. -/
theorem value335_1 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line335_1.map toLinePoint) ++ run335_1.par_0.ls)) : HostLabels) *
        labelValue d run335_1.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex true [2, 3, 1, 3, 2, 1] 4
        0 1) line335_1 :=
  pauli_line (M := Host2.products) (P := run335_1.par_0) (T := run335_1.table)
      (ps := run335_1.parts) (i := 1) (j := 2) (e := 4) (FY := run335_1.FY) (FX := run335_1.FX)
      (qs := run335_1.labels) (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) rfl
      run335_1.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run335_1.reg_zero
      run335_1.tested (by decide +kernel) run335_1.entry_1 run335_1.entry_2 run335_1.entry_4
      run335_1.clean_1 run335_1.clean_2 run335_1.labels_tested run335_1.labels_ok [2, 3, 1, 3, 2, 1]
      4 0 1

/-- The line `2313o*21` on the host 2. -/
def line336_0 : List (Word.Point 4) := [.photon 2, .photon 3, .photon 1, .photon 3, .unit, .external, .photon 2, .photon 1]
/-- **The value of this line in the factor `pauli [2, 3, 1, 3, 2, 1] place 4 j 1 k 0`**, from its run. -/
theorem value336_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line336_0.map toLinePoint) ++ run336_0.par_0.ls)) : HostLabels) *
        labelValue d run336_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex true [2, 3, 1, 3, 2, 1] 4
        1 0) line336_0 :=
  pauli_line (M := Host2.products) (P := run336_0.par_0) (T := run336_0.table)
      (ps := run336_0.parts) (i := 1) (j := 2) (e := 4) (FY := run336_0.FY) (FX := run336_0.FX)
      (qs := run336_0.labels) (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) rfl
      run336_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run336_0.reg_zero
      run336_0.tested (by decide +kernel) run336_0.entry_1 run336_0.entry_2 run336_0.entry_4
      run336_0.clean_1 run336_0.clean_2 run336_0.labels_tested run336_0.labels_ok [2, 3, 1, 3, 2, 1]
      4 1 0

/-- The line `231o3*21` on the host 2. -/
def line336_1 : List (Word.Point 4) := [.photon 2, .photon 3, .photon 1, .unit, .photon 3, .external, .photon 2, .photon 1]
/-- **The value of this line in the factor `pauli [2, 3, 1, 3, 2, 1] place 4 j 1 k 0`**, from its run. -/
theorem value336_1 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line336_1.map toLinePoint) ++ run336_1.par_0.ls)) : HostLabels) *
        labelValue d run336_1.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex true [2, 3, 1, 3, 2, 1] 4
        1 0) line336_1 :=
  pauli_line (M := Host2.products) (P := run336_1.par_0) (T := run336_1.table)
      (ps := run336_1.parts) (i := 1) (j := 2) (e := 4) (FY := run336_1.FY) (FX := run336_1.FX)
      (qs := run336_1.labels) (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) rfl
      run336_1.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run336_1.reg_zero
      run336_1.tested (by decide +kernel) run336_1.entry_1 run336_1.entry_2 run336_1.entry_4
      run336_1.clean_1 run336_1.clean_2 run336_1.labels_tested run336_1.labels_ok [2, 3, 1, 3, 2, 1]
      4 1 0

/-- The line `23o13*21` on the host 2. -/
def line336_2 : List (Word.Point 4) := [.photon 2, .photon 3, .unit, .photon 1, .photon 3, .external, .photon 2, .photon 1]
/-- **The value of this line in the factor `pauli [2, 3, 1, 3, 2, 1] place 4 j 1 k 0`**, from its run. -/
theorem value336_2 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line336_2.map toLinePoint) ++ run336_2.par_0.ls)) : HostLabels) *
        labelValue d run336_2.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex true [2, 3, 1, 3, 2, 1] 4
        1 0) line336_2 :=
  pauli_line (M := Host2.products) (P := run336_2.par_0) (T := run336_2.table)
      (ps := run336_2.parts) (i := 1) (j := 2) (e := 4) (FY := run336_2.FY) (FX := run336_2.FX)
      (qs := run336_2.labels) (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) rfl
      run336_2.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run336_2.reg_zero
      run336_2.tested (by decide +kernel) run336_2.entry_1 run336_2.entry_2 run336_2.entry_4
      run336_2.clean_1 run336_2.clean_2 run336_2.labels_tested run336_2.labels_ok [2, 3, 1, 3, 2, 1]
      4 1 0

/-- The line `2o313*21` on the host 2. -/
def line336_3 : List (Word.Point 4) := [.photon 2, .unit, .photon 3, .photon 1, .photon 3, .external, .photon 2, .photon 1]
/-- **The value of this line in the factor `pauli [2, 3, 1, 3, 2, 1] place 4 j 1 k 0`**, from its run. -/
theorem value336_3 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line336_3.map toLinePoint) ++ run336_3.par_0.ls)) : HostLabels) *
        labelValue d run336_3.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex true [2, 3, 1, 3, 2, 1] 4
        1 0) line336_3 :=
  pauli_line (M := Host2.products) (P := run336_3.par_0) (T := run336_3.table)
      (ps := run336_3.parts) (i := 1) (j := 2) (e := 4) (FY := run336_3.FY) (FX := run336_3.FX)
      (qs := run336_3.labels) (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) rfl
      run336_3.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run336_3.reg_zero
      run336_3.tested (by decide +kernel) run336_3.entry_1 run336_3.entry_2 run336_3.entry_4
      run336_3.clean_1 run336_3.clean_2 run336_3.labels_tested run336_3.labels_ok [2, 3, 1, 3, 2, 1]
      4 1 0

/-- The line `23132*1` on the host 2. -/
def line337_0 : List (Word.Point 4) := [.photon 2, .photon 3, .photon 1, .photon 3, .photon 2, .external, .photon 1]
/-- **The value of this line in the factor `pauli [2, 3, 1, 3, 2, 1] place 5 j 0 k 0`**, from its run. -/
theorem value337_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line337_0.map toLinePoint) ++ run337_0.par_0.ls)) : HostLabels) *
        labelValue d run337_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex true [2, 3, 1, 3, 2, 1] 5
        0 0) line337_0 :=
  pauli_line (M := Host2.products) (P := run337_0.par_0) (T := run337_0.table)
      (ps := run337_0.parts) (i := 1) (j := 2) (e := 4) (FY := run337_0.FY) (FX := run337_0.FX)
      (qs := run337_0.labels) (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) rfl
      run337_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run337_0.reg_zero
      run337_0.tested (by decide +kernel) run337_0.entry_1 run337_0.entry_2 run337_0.entry_4
      run337_0.clean_1 run337_0.clean_2 run337_0.labels_tested run337_0.labels_ok [2, 3, 1, 3, 2, 1]
      5 0 0

end QED.FourLoop.GroupV.FactorRuns
