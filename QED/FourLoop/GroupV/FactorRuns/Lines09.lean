/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.TraceLabels.HostData
public import QED.FourLoop.GroupV.TraceLabels.FactorLines
public import QED.FourLoop.GroupV.FactorRuns.Runs09

/-!
# Values of the lines of factors from their runs, part 09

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

/-- The line `12133*2` on the host 0. -/
def line174_0 : List (Word.Point 4) := [.photon 1, .photon 2, .photon 1, .photon 3, .photon 3, .external, .photon 2]
/-- **The value of this line in the factor `pauli [1, 2, 1, 3, 3, 2] place 5 j 0 k 0`**, from its run. -/
theorem value174_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host0.num (line174_0.map toLinePoint) ++ run174_0.par_0.ls)) : HostLabels) *
        labelValue d run174_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [1, 2, 1, 3, 3, 2] 5
        0 0) line174_0 :=
  pauli_line (M := Host0.products) (P := run174_0.par_0) (T := run174_0.table)
      (ps := run174_0.parts) (i := 1) (j := 2) (e := 4) (FY := run174_0.FY) (FX := run174_0.FX)
      (qs := run174_0.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run174_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run174_0.reg_zero
      run174_0.tested (by decide +kernel) run174_0.entry_1 run174_0.entry_2 run174_0.entry_4
      run174_0.clean_1 run174_0.clean_2 run174_0.labels_tested run174_0.labels_ok [1, 2, 1, 3, 3, 2]
      5 0 0

/-- The line `1*221` on the host 0. -/
def line175_0 : List (Word.Point 4) := [.photon 1, .external, .photon 2, .photon 2, .photon 1]
/-- **The value of this line in the factor `pauli [1, 2, 2, 1] place 1 j 0 k 0`**, from its run. -/
theorem value175_0 (d : ℝ) :
    (monomial (baseExponents [1, 2]
        (lineNos Host0.num (line175_0.map toLinePoint) ++ run175_0.par_0.ls)) : HostLabels) *
        labelValue d run175_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [1, 2, 2, 1] 1 0 0)
        line175_0 :=
  pauli_line (M := Host0.products) (P := run175_0.par_0) (T := run175_0.table)
      (ps := run175_0.parts) (i := 1) (j := 2) (e := 4) (FY := run175_0.FY) (FX := run175_0.FX)
      (qs := run175_0.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run175_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run175_0.reg_zero
      run175_0.tested (by decide +kernel) run175_0.entry_1 run175_0.entry_2 run175_0.entry_4
      run175_0.clean_1 run175_0.clean_2 run175_0.labels_tested run175_0.labels_ok [1, 2, 2, 1] 1 0 0

/-- The line `1*22o1` on the host 0. -/
def line176_0 : List (Word.Point 4) := [.photon 1, .external, .photon 2, .photon 2, .unit, .photon 1]
/-- **The value of this line in the factor `pauli [1, 2, 2, 1] place 1 j 0 k 1`**, from its run. -/
theorem value176_0 (d : ℝ) :
    (monomial (baseExponents [1, 2]
        (lineNos Host0.num (line176_0.map toLinePoint) ++ run176_0.par_0.ls)) : HostLabels) *
        labelValue d run176_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [1, 2, 2, 1] 1 0 1)
        line176_0 :=
  pauli_line (M := Host0.products) (P := run176_0.par_0) (T := run176_0.table)
      (ps := run176_0.parts) (i := 1) (j := 2) (e := 4) (FY := run176_0.FY) (FX := run176_0.FX)
      (qs := run176_0.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run176_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run176_0.reg_zero
      run176_0.tested (by decide +kernel) run176_0.entry_1 run176_0.entry_2 run176_0.entry_4
      run176_0.clean_1 run176_0.clean_2 run176_0.labels_tested run176_0.labels_ok [1, 2, 2, 1] 1 0 1

/-- The line `1*2o21` on the host 0. -/
def line176_1 : List (Word.Point 4) := [.photon 1, .external, .photon 2, .unit, .photon 2, .photon 1]
/-- **The value of this line in the factor `pauli [1, 2, 2, 1] place 1 j 0 k 1`**, from its run. -/
theorem value176_1 (d : ℝ) :
    (monomial (baseExponents [1, 2]
        (lineNos Host0.num (line176_1.map toLinePoint) ++ run176_1.par_0.ls)) : HostLabels) *
        labelValue d run176_1.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [1, 2, 2, 1] 1 0 1)
        line176_1 :=
  pauli_line (M := Host0.products) (P := run176_1.par_0) (T := run176_1.table)
      (ps := run176_1.parts) (i := 1) (j := 2) (e := 4) (FY := run176_1.FY) (FX := run176_1.FX)
      (qs := run176_1.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run176_1.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run176_1.reg_zero
      run176_1.tested (by decide +kernel) run176_1.entry_1 run176_1.entry_2 run176_1.entry_4
      run176_1.clean_1 run176_1.clean_2 run176_1.labels_tested run176_1.labels_ok [1, 2, 2, 1] 1 0 1

/-- The line `1*o221` on the host 0. -/
def line176_2 : List (Word.Point 4) := [.photon 1, .external, .unit, .photon 2, .photon 2, .photon 1]
/-- **The value of this line in the factor `pauli [1, 2, 2, 1] place 1 j 0 k 1`**, from its run. -/
theorem value176_2 (d : ℝ) :
    (monomial (baseExponents [1, 2]
        (lineNos Host0.num (line176_2.map toLinePoint) ++ run176_2.par_0.ls)) : HostLabels) *
        labelValue d run176_2.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [1, 2, 2, 1] 1 0 1)
        line176_2 :=
  pauli_line (M := Host0.products) (P := run176_2.par_0) (T := run176_2.table)
      (ps := run176_2.parts) (i := 1) (j := 2) (e := 4) (FY := run176_2.FY) (FX := run176_2.FX)
      (qs := run176_2.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run176_2.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run176_2.reg_zero
      run176_2.tested (by decide +kernel) run176_2.entry_1 run176_2.entry_2 run176_2.entry_4
      run176_2.clean_1 run176_2.clean_2 run176_2.labels_tested run176_2.labels_ok [1, 2, 2, 1] 1 0 1

/-- The line `1o*221` on the host 0. -/
def line177_0 : List (Word.Point 4) := [.photon 1, .unit, .external, .photon 2, .photon 2, .photon 1]
/-- **The value of this line in the factor `pauli [1, 2, 2, 1] place 1 j 1 k 0`**, from its run. -/
theorem value177_0 (d : ℝ) :
    (monomial (baseExponents [1, 2]
        (lineNos Host0.num (line177_0.map toLinePoint) ++ run177_0.par_0.ls)) : HostLabels) *
        labelValue d run177_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [1, 2, 2, 1] 1 1 0)
        line177_0 :=
  pauli_line (M := Host0.products) (P := run177_0.par_0) (T := run177_0.table)
      (ps := run177_0.parts) (i := 1) (j := 2) (e := 4) (FY := run177_0.FY) (FX := run177_0.FX)
      (qs := run177_0.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run177_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run177_0.reg_zero
      run177_0.tested (by decide +kernel) run177_0.entry_1 run177_0.entry_2 run177_0.entry_4
      run177_0.clean_1 run177_0.clean_2 run177_0.labels_tested run177_0.labels_ok [1, 2, 2, 1] 1 1 0

/-- The line `12*21` on the host 0. -/
def line178_0 : List (Word.Point 4) := [.photon 1, .photon 2, .external, .photon 2, .photon 1]
/-- **The value of this line in the factor `pauli [1, 2, 2, 1] place 2 j 0 k 0`**, from its run. -/
theorem value178_0 (d : ℝ) :
    (monomial (baseExponents [1, 2]
        (lineNos Host0.num (line178_0.map toLinePoint) ++ run178_0.par_0.ls)) : HostLabels) *
        labelValue d run178_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [1, 2, 2, 1] 2 0 0)
        line178_0 :=
  pauli_line (M := Host0.products) (P := run178_0.par_0) (T := run178_0.table)
      (ps := run178_0.parts) (i := 1) (j := 2) (e := 4) (FY := run178_0.FY) (FX := run178_0.FX)
      (qs := run178_0.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run178_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run178_0.reg_zero
      run178_0.tested (by decide +kernel) run178_0.entry_1 run178_0.entry_2 run178_0.entry_4
      run178_0.clean_1 run178_0.clean_2 run178_0.labels_tested run178_0.labels_ok [1, 2, 2, 1] 2 0 0

/-- The line `12*2o1` on the host 0. -/
def line179_0 : List (Word.Point 4) := [.photon 1, .photon 2, .external, .photon 2, .unit, .photon 1]
/-- **The value of this line in the factor `pauli [1, 2, 2, 1] place 2 j 0 k 1`**, from its run. -/
theorem value179_0 (d : ℝ) :
    (monomial (baseExponents [1, 2]
        (lineNos Host0.num (line179_0.map toLinePoint) ++ run179_0.par_0.ls)) : HostLabels) *
        labelValue d run179_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [1, 2, 2, 1] 2 0 1)
        line179_0 :=
  pauli_line (M := Host0.products) (P := run179_0.par_0) (T := run179_0.table)
      (ps := run179_0.parts) (i := 1) (j := 2) (e := 4) (FY := run179_0.FY) (FX := run179_0.FX)
      (qs := run179_0.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run179_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run179_0.reg_zero
      run179_0.tested (by decide +kernel) run179_0.entry_1 run179_0.entry_2 run179_0.entry_4
      run179_0.clean_1 run179_0.clean_2 run179_0.labels_tested run179_0.labels_ok [1, 2, 2, 1] 2 0 1

/-- The line `12*o21` on the host 0. -/
def line179_1 : List (Word.Point 4) := [.photon 1, .photon 2, .external, .unit, .photon 2, .photon 1]
/-- **The value of this line in the factor `pauli [1, 2, 2, 1] place 2 j 0 k 1`**, from its run. -/
theorem value179_1 (d : ℝ) :
    (monomial (baseExponents [1, 2]
        (lineNos Host0.num (line179_1.map toLinePoint) ++ run179_1.par_0.ls)) : HostLabels) *
        labelValue d run179_1.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [1, 2, 2, 1] 2 0 1)
        line179_1 :=
  pauli_line (M := Host0.products) (P := run179_1.par_0) (T := run179_1.table)
      (ps := run179_1.parts) (i := 1) (j := 2) (e := 4) (FY := run179_1.FY) (FX := run179_1.FX)
      (qs := run179_1.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run179_1.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run179_1.reg_zero
      run179_1.tested (by decide +kernel) run179_1.entry_1 run179_1.entry_2 run179_1.entry_4
      run179_1.clean_1 run179_1.clean_2 run179_1.labels_tested run179_1.labels_ok [1, 2, 2, 1] 2 0 1

/-- The line `12o*21` on the host 0. -/
def line180_0 : List (Word.Point 4) := [.photon 1, .photon 2, .unit, .external, .photon 2, .photon 1]
/-- **The value of this line in the factor `pauli [1, 2, 2, 1] place 2 j 1 k 0`**, from its run. -/
theorem value180_0 (d : ℝ) :
    (monomial (baseExponents [1, 2]
        (lineNos Host0.num (line180_0.map toLinePoint) ++ run180_0.par_0.ls)) : HostLabels) *
        labelValue d run180_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [1, 2, 2, 1] 2 1 0)
        line180_0 :=
  pauli_line (M := Host0.products) (P := run180_0.par_0) (T := run180_0.table)
      (ps := run180_0.parts) (i := 1) (j := 2) (e := 4) (FY := run180_0.FY) (FX := run180_0.FX)
      (qs := run180_0.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run180_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run180_0.reg_zero
      run180_0.tested (by decide +kernel) run180_0.entry_1 run180_0.entry_2 run180_0.entry_4
      run180_0.clean_1 run180_0.clean_2 run180_0.labels_tested run180_0.labels_ok [1, 2, 2, 1] 2 1 0

/-- The line `1o2*21` on the host 0. -/
def line180_1 : List (Word.Point 4) := [.photon 1, .unit, .photon 2, .external, .photon 2, .photon 1]
/-- **The value of this line in the factor `pauli [1, 2, 2, 1] place 2 j 1 k 0`**, from its run. -/
theorem value180_1 (d : ℝ) :
    (monomial (baseExponents [1, 2]
        (lineNos Host0.num (line180_1.map toLinePoint) ++ run180_1.par_0.ls)) : HostLabels) *
        labelValue d run180_1.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [1, 2, 2, 1] 2 1 0)
        line180_1 :=
  pauli_line (M := Host0.products) (P := run180_1.par_0) (T := run180_1.table)
      (ps := run180_1.parts) (i := 1) (j := 2) (e := 4) (FY := run180_1.FY) (FX := run180_1.FX)
      (qs := run180_1.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run180_1.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run180_1.reg_zero
      run180_1.tested (by decide +kernel) run180_1.entry_1 run180_1.entry_2 run180_1.entry_4
      run180_1.clean_1 run180_1.clean_2 run180_1.labels_tested run180_1.labels_ok [1, 2, 2, 1] 2 1 0

/-- The line `122*1` on the host 0. -/
def line181_0 : List (Word.Point 4) := [.photon 1, .photon 2, .photon 2, .external, .photon 1]
/-- **The value of this line in the factor `pauli [1, 2, 2, 1] place 3 j 0 k 0`**, from its run. -/
theorem value181_0 (d : ℝ) :
    (monomial (baseExponents [1, 2]
        (lineNos Host0.num (line181_0.map toLinePoint) ++ run181_0.par_0.ls)) : HostLabels) *
        labelValue d run181_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [1, 2, 2, 1] 3 0 0)
        line181_0 :=
  pauli_line (M := Host0.products) (P := run181_0.par_0) (T := run181_0.table)
      (ps := run181_0.parts) (i := 1) (j := 2) (e := 4) (FY := run181_0.FY) (FX := run181_0.FX)
      (qs := run181_0.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run181_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run181_0.reg_zero
      run181_0.tested (by decide +kernel) run181_0.entry_1 run181_0.entry_2 run181_0.entry_4
      run181_0.clean_1 run181_0.clean_2 run181_0.labels_tested run181_0.labels_ok [1, 2, 2, 1] 3 0 0

/-- The line `122*o1` on the host 0. -/
def line182_0 : List (Word.Point 4) := [.photon 1, .photon 2, .photon 2, .external, .unit, .photon 1]
/-- **The value of this line in the factor `pauli [1, 2, 2, 1] place 3 j 0 k 1`**, from its run. -/
theorem value182_0 (d : ℝ) :
    (monomial (baseExponents [1, 2]
        (lineNos Host0.num (line182_0.map toLinePoint) ++ run182_0.par_0.ls)) : HostLabels) *
        labelValue d run182_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [1, 2, 2, 1] 3 0 1)
        line182_0 :=
  pauli_line (M := Host0.products) (P := run182_0.par_0) (T := run182_0.table)
      (ps := run182_0.parts) (i := 1) (j := 2) (e := 4) (FY := run182_0.FY) (FX := run182_0.FX)
      (qs := run182_0.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run182_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run182_0.reg_zero
      run182_0.tested (by decide +kernel) run182_0.entry_1 run182_0.entry_2 run182_0.entry_4
      run182_0.clean_1 run182_0.clean_2 run182_0.labels_tested run182_0.labels_ok [1, 2, 2, 1] 3 0 1

/-- The line `122o*1` on the host 0. -/
def line183_0 : List (Word.Point 4) := [.photon 1, .photon 2, .photon 2, .unit, .external, .photon 1]
/-- **The value of this line in the factor `pauli [1, 2, 2, 1] place 3 j 1 k 0`**, from its run. -/
theorem value183_0 (d : ℝ) :
    (monomial (baseExponents [1, 2]
        (lineNos Host0.num (line183_0.map toLinePoint) ++ run183_0.par_0.ls)) : HostLabels) *
        labelValue d run183_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [1, 2, 2, 1] 3 1 0)
        line183_0 :=
  pauli_line (M := Host0.products) (P := run183_0.par_0) (T := run183_0.table)
      (ps := run183_0.parts) (i := 1) (j := 2) (e := 4) (FY := run183_0.FY) (FX := run183_0.FX)
      (qs := run183_0.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run183_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run183_0.reg_zero
      run183_0.tested (by decide +kernel) run183_0.entry_1 run183_0.entry_2 run183_0.entry_4
      run183_0.clean_1 run183_0.clean_2 run183_0.labels_tested run183_0.labels_ok [1, 2, 2, 1] 3 1 0

/-- The line `12o2*1` on the host 0. -/
def line183_1 : List (Word.Point 4) := [.photon 1, .photon 2, .unit, .photon 2, .external, .photon 1]
/-- **The value of this line in the factor `pauli [1, 2, 2, 1] place 3 j 1 k 0`**, from its run. -/
theorem value183_1 (d : ℝ) :
    (monomial (baseExponents [1, 2]
        (lineNos Host0.num (line183_1.map toLinePoint) ++ run183_1.par_0.ls)) : HostLabels) *
        labelValue d run183_1.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [1, 2, 2, 1] 3 1 0)
        line183_1 :=
  pauli_line (M := Host0.products) (P := run183_1.par_0) (T := run183_1.table)
      (ps := run183_1.parts) (i := 1) (j := 2) (e := 4) (FY := run183_1.FY) (FX := run183_1.FX)
      (qs := run183_1.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run183_1.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run183_1.reg_zero
      run183_1.tested (by decide +kernel) run183_1.entry_1 run183_1.entry_2 run183_1.entry_4
      run183_1.clean_1 run183_1.clean_2 run183_1.labels_tested run183_1.labels_ok [1, 2, 2, 1] 3 1 0

/-- The line `1o22*1` on the host 0. -/
def line183_2 : List (Word.Point 4) := [.photon 1, .unit, .photon 2, .photon 2, .external, .photon 1]
/-- **The value of this line in the factor `pauli [1, 2, 2, 1] place 3 j 1 k 0`**, from its run. -/
theorem value183_2 (d : ℝ) :
    (monomial (baseExponents [1, 2]
        (lineNos Host0.num (line183_2.map toLinePoint) ++ run183_2.par_0.ls)) : HostLabels) *
        labelValue d run183_2.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [1, 2, 2, 1] 3 1 0)
        line183_2 :=
  pauli_line (M := Host0.products) (P := run183_2.par_0) (T := run183_2.table)
      (ps := run183_2.parts) (i := 1) (j := 2) (e := 4) (FY := run183_2.FY) (FX := run183_2.FX)
      (qs := run183_2.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run183_2.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run183_2.reg_zero
      run183_2.tested (by decide +kernel) run183_2.entry_1 run183_2.entry_2 run183_2.entry_4
      run183_2.clean_1 run183_2.clean_2 run183_2.labels_tested run183_2.labels_ok [1, 2, 2, 1] 3 1 0

/-- The line `2*11323` on the host 0. -/
def line184_0 : List (Word.Point 4) := [.photon 2, .external, .photon 1, .photon 1, .photon 3, .photon 2, .photon 3]
/-- **The value of this line in the factor `pauli [2, 1, 1, 3, 2, 3] place 1 j 0 k 0`**, from its run. -/
theorem value184_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host0.num (line184_0.map toLinePoint) ++ run184_0.par_0.ls)) : HostLabels) *
        labelValue d run184_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [2, 1, 1, 3, 2, 3] 1
        0 0) line184_0 :=
  pauli_line (M := Host0.products) (P := run184_0.par_0) (T := run184_0.table)
      (ps := run184_0.parts) (i := 1) (j := 2) (e := 4) (FY := run184_0.FY) (FX := run184_0.FX)
      (qs := run184_0.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run184_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run184_0.reg_zero
      run184_0.tested (by decide +kernel) run184_0.entry_1 run184_0.entry_2 run184_0.entry_4
      run184_0.clean_1 run184_0.clean_2 run184_0.labels_tested run184_0.labels_ok [2, 1, 1, 3, 2, 3]
      1 0 0

/-- The line `21*1323` on the host 0. -/
def line185_0 : List (Word.Point 4) := [.photon 2, .photon 1, .external, .photon 1, .photon 3, .photon 2, .photon 3]
/-- **The value of this line in the factor `pauli [2, 1, 1, 3, 2, 3] place 2 j 0 k 0`**, from its run. -/
theorem value185_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host0.num (line185_0.map toLinePoint) ++ run185_0.par_0.ls)) : HostLabels) *
        labelValue d run185_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [2, 1, 1, 3, 2, 3] 2
        0 0) line185_0 :=
  pauli_line (M := Host0.products) (P := run185_0.par_0) (T := run185_0.table)
      (ps := run185_0.parts) (i := 1) (j := 2) (e := 4) (FY := run185_0.FY) (FX := run185_0.FX)
      (qs := run185_0.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run185_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run185_0.reg_zero
      run185_0.tested (by decide +kernel) run185_0.entry_1 run185_0.entry_2 run185_0.entry_4
      run185_0.clean_1 run185_0.clean_2 run185_0.labels_tested run185_0.labels_ok [2, 1, 1, 3, 2, 3]
      2 0 0

/-- The line `211*323` on the host 0. -/
def line186_0 : List (Word.Point 4) := [.photon 2, .photon 1, .photon 1, .external, .photon 3, .photon 2, .photon 3]
/-- **The value of this line in the factor `pauli [2, 1, 1, 3, 2, 3] place 3 j 0 k 0`**, from its run. -/
theorem value186_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host0.num (line186_0.map toLinePoint) ++ run186_0.par_0.ls)) : HostLabels) *
        labelValue d run186_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [2, 1, 1, 3, 2, 3] 3
        0 0) line186_0 :=
  pauli_line (M := Host0.products) (P := run186_0.par_0) (T := run186_0.table)
      (ps := run186_0.parts) (i := 1) (j := 2) (e := 4) (FY := run186_0.FY) (FX := run186_0.FX)
      (qs := run186_0.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run186_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run186_0.reg_zero
      run186_0.tested (by decide +kernel) run186_0.entry_1 run186_0.entry_2 run186_0.entry_4
      run186_0.clean_1 run186_0.clean_2 run186_0.labels_tested run186_0.labels_ok [2, 1, 1, 3, 2, 3]
      3 0 0

/-- The line `2113*23` on the host 0. -/
def line187_0 : List (Word.Point 4) := [.photon 2, .photon 1, .photon 1, .photon 3, .external, .photon 2, .photon 3]
/-- **The value of this line in the factor `pauli [2, 1, 1, 3, 2, 3] place 4 j 0 k 0`**, from its run. -/
theorem value187_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host0.num (line187_0.map toLinePoint) ++ run187_0.par_0.ls)) : HostLabels) *
        labelValue d run187_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [2, 1, 1, 3, 2, 3] 4
        0 0) line187_0 :=
  pauli_line (M := Host0.products) (P := run187_0.par_0) (T := run187_0.table)
      (ps := run187_0.parts) (i := 1) (j := 2) (e := 4) (FY := run187_0.FY) (FX := run187_0.FX)
      (qs := run187_0.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run187_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run187_0.reg_zero
      run187_0.tested (by decide +kernel) run187_0.entry_1 run187_0.entry_2 run187_0.entry_4
      run187_0.clean_1 run187_0.clean_2 run187_0.labels_tested run187_0.labels_ok [2, 1, 1, 3, 2, 3]
      4 0 0

/-- The line `21132*3` on the host 0. -/
def line188_0 : List (Word.Point 4) := [.photon 2, .photon 1, .photon 1, .photon 3, .photon 2, .external, .photon 3]
/-- **The value of this line in the factor `pauli [2, 1, 1, 3, 2, 3] place 5 j 0 k 0`**, from its run. -/
theorem value188_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host0.num (line188_0.map toLinePoint) ++ run188_0.par_0.ls)) : HostLabels) *
        labelValue d run188_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [2, 1, 1, 3, 2, 3] 5
        0 0) line188_0 :=
  pauli_line (M := Host0.products) (P := run188_0.par_0) (T := run188_0.table)
      (ps := run188_0.parts) (i := 1) (j := 2) (e := 4) (FY := run188_0.FY) (FX := run188_0.FX)
      (qs := run188_0.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run188_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run188_0.reg_zero
      run188_0.tested (by decide +kernel) run188_0.entry_1 run188_0.entry_2 run188_0.entry_4
      run188_0.clean_1 run188_0.clean_2 run188_0.labels_tested run188_0.labels_ok [2, 1, 1, 3, 2, 3]
      5 0 0

/-- The line `2*11332` on the host 0. -/
def line189_0 : List (Word.Point 4) := [.photon 2, .external, .photon 1, .photon 1, .photon 3, .photon 3, .photon 2]
/-- **The value of this line in the factor `pauli [2, 1, 1, 3, 3, 2] place 1 j 0 k 0`**, from its run. -/
theorem value189_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host0.num (line189_0.map toLinePoint) ++ run189_0.par_0.ls)) : HostLabels) *
        labelValue d run189_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [2, 1, 1, 3, 3, 2] 1
        0 0) line189_0 :=
  pauli_line (M := Host0.products) (P := run189_0.par_0) (T := run189_0.table)
      (ps := run189_0.parts) (i := 1) (j := 2) (e := 4) (FY := run189_0.FY) (FX := run189_0.FX)
      (qs := run189_0.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run189_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run189_0.reg_zero
      run189_0.tested (by decide +kernel) run189_0.entry_1 run189_0.entry_2 run189_0.entry_4
      run189_0.clean_1 run189_0.clean_2 run189_0.labels_tested run189_0.labels_ok [2, 1, 1, 3, 3, 2]
      1 0 0

/-- The line `21*1332` on the host 0. -/
def line190_0 : List (Word.Point 4) := [.photon 2, .photon 1, .external, .photon 1, .photon 3, .photon 3, .photon 2]
/-- **The value of this line in the factor `pauli [2, 1, 1, 3, 3, 2] place 2 j 0 k 0`**, from its run. -/
theorem value190_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host0.num (line190_0.map toLinePoint) ++ run190_0.par_0.ls)) : HostLabels) *
        labelValue d run190_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [2, 1, 1, 3, 3, 2] 2
        0 0) line190_0 :=
  pauli_line (M := Host0.products) (P := run190_0.par_0) (T := run190_0.table)
      (ps := run190_0.parts) (i := 1) (j := 2) (e := 4) (FY := run190_0.FY) (FX := run190_0.FX)
      (qs := run190_0.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run190_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run190_0.reg_zero
      run190_0.tested (by decide +kernel) run190_0.entry_1 run190_0.entry_2 run190_0.entry_4
      run190_0.clean_1 run190_0.clean_2 run190_0.labels_tested run190_0.labels_ok [2, 1, 1, 3, 3, 2]
      2 0 0

/-- The line `211*332` on the host 0. -/
def line191_0 : List (Word.Point 4) := [.photon 2, .photon 1, .photon 1, .external, .photon 3, .photon 3, .photon 2]
/-- **The value of this line in the factor `pauli [2, 1, 1, 3, 3, 2] place 3 j 0 k 0`**, from its run. -/
theorem value191_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host0.num (line191_0.map toLinePoint) ++ run191_0.par_0.ls)) : HostLabels) *
        labelValue d run191_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [2, 1, 1, 3, 3, 2] 3
        0 0) line191_0 :=
  pauli_line (M := Host0.products) (P := run191_0.par_0) (T := run191_0.table)
      (ps := run191_0.parts) (i := 1) (j := 2) (e := 4) (FY := run191_0.FY) (FX := run191_0.FX)
      (qs := run191_0.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run191_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run191_0.reg_zero
      run191_0.tested (by decide +kernel) run191_0.entry_1 run191_0.entry_2 run191_0.entry_4
      run191_0.clean_1 run191_0.clean_2 run191_0.labels_tested run191_0.labels_ok [2, 1, 1, 3, 3, 2]
      3 0 0

/-- The line `2113*32` on the host 0. -/
def line192_0 : List (Word.Point 4) := [.photon 2, .photon 1, .photon 1, .photon 3, .external, .photon 3, .photon 2]
/-- **The value of this line in the factor `pauli [2, 1, 1, 3, 3, 2] place 4 j 0 k 0`**, from its run. -/
theorem value192_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host0.num (line192_0.map toLinePoint) ++ run192_0.par_0.ls)) : HostLabels) *
        labelValue d run192_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [2, 1, 1, 3, 3, 2] 4
        0 0) line192_0 :=
  pauli_line (M := Host0.products) (P := run192_0.par_0) (T := run192_0.table)
      (ps := run192_0.parts) (i := 1) (j := 2) (e := 4) (FY := run192_0.FY) (FX := run192_0.FX)
      (qs := run192_0.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run192_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run192_0.reg_zero
      run192_0.tested (by decide +kernel) run192_0.entry_1 run192_0.entry_2 run192_0.entry_4
      run192_0.clean_1 run192_0.clean_2 run192_0.labels_tested run192_0.labels_ok [2, 1, 1, 3, 3, 2]
      4 0 0

/-- The line `21133*2` on the host 0. -/
def line193_0 : List (Word.Point 4) := [.photon 2, .photon 1, .photon 1, .photon 3, .photon 3, .external, .photon 2]
/-- **The value of this line in the factor `pauli [2, 1, 1, 3, 3, 2] place 5 j 0 k 0`**, from its run. -/
theorem value193_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host0.num (line193_0.map toLinePoint) ++ run193_0.par_0.ls)) : HostLabels) *
        labelValue d run193_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [2, 1, 1, 3, 3, 2] 5
        0 0) line193_0 :=
  pauli_line (M := Host0.products) (P := run193_0.par_0) (T := run193_0.table)
      (ps := run193_0.parts) (i := 1) (j := 2) (e := 4) (FY := run193_0.FY) (FX := run193_0.FX)
      (qs := run193_0.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run193_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run193_0.reg_zero
      run193_0.tested (by decide +kernel) run193_0.entry_1 run193_0.entry_2 run193_0.entry_4
      run193_0.clean_1 run193_0.clean_2 run193_0.labels_tested run193_0.labels_ok [2, 1, 1, 3, 3, 2]
      5 0 0

/-- The line `2*2` on the host 0. -/
def line194_0 : List (Word.Point 4) := [.photon 2, .external, .photon 2]
/-- **The value of this line in the factor `pauli [2, 2] place 1 j 0 k 0`**, from its run. -/
theorem value194_0 (d : ℝ) :
    (monomial (baseExponents [2]
        (lineNos Host0.num (line194_0.map toLinePoint) ++ run194_0.par_0.ls)) : HostLabels) *
        labelValue d run194_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [2, 2] 1 0 0)
        line194_0 :=
  pauli_line (M := Host0.products) (P := run194_0.par_0) (T := run194_0.table)
      (ps := run194_0.parts) (i := 1) (j := 2) (e := 4) (FY := run194_0.FY) (FX := run194_0.FX)
      (qs := run194_0.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run194_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run194_0.reg_zero
      run194_0.tested (by decide +kernel) run194_0.entry_1 run194_0.entry_2 run194_0.entry_4
      run194_0.clean_1 run194_0.clean_2 run194_0.labels_tested run194_0.labels_ok [2, 2] 1 0 0

/-- The line `2*o2` on the host 0. -/
def line195_0 : List (Word.Point 4) := [.photon 2, .external, .unit, .photon 2]
/-- **The value of this line in the factor `pauli [2, 2] place 1 j 0 k 1`**, from its run. -/
theorem value195_0 (d : ℝ) :
    (monomial (baseExponents [2]
        (lineNos Host0.num (line195_0.map toLinePoint) ++ run195_0.par_0.ls)) : HostLabels) *
        labelValue d run195_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [2, 2] 1 0 1)
        line195_0 :=
  pauli_line (M := Host0.products) (P := run195_0.par_0) (T := run195_0.table)
      (ps := run195_0.parts) (i := 1) (j := 2) (e := 4) (FY := run195_0.FY) (FX := run195_0.FX)
      (qs := run195_0.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run195_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run195_0.reg_zero
      run195_0.tested (by decide +kernel) run195_0.entry_1 run195_0.entry_2 run195_0.entry_4
      run195_0.clean_1 run195_0.clean_2 run195_0.labels_tested run195_0.labels_ok [2, 2] 1 0 1

/-- The line `2o*2` on the host 0. -/
def line196_0 : List (Word.Point 4) := [.photon 2, .unit, .external, .photon 2]
/-- **The value of this line in the factor `pauli [2, 2] place 1 j 1 k 0`**, from its run. -/
theorem value196_0 (d : ℝ) :
    (monomial (baseExponents [2]
        (lineNos Host0.num (line196_0.map toLinePoint) ++ run196_0.par_0.ls)) : HostLabels) *
        labelValue d run196_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [2, 2] 1 1 0)
        line196_0 :=
  pauli_line (M := Host0.products) (P := run196_0.par_0) (T := run196_0.table)
      (ps := run196_0.parts) (i := 1) (j := 2) (e := 4) (FY := run196_0.FY) (FX := run196_0.FX)
      (qs := run196_0.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run196_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run196_0.reg_zero
      run196_0.tested (by decide +kernel) run196_0.entry_1 run196_0.entry_2 run196_0.entry_4
      run196_0.clean_1 run196_0.clean_2 run196_0.labels_tested run196_0.labels_ok [2, 2] 1 1 0

/-- The line `2*323` on the host 0. -/
def line197_0 : List (Word.Point 4) := [.photon 2, .external, .photon 3, .photon 2, .photon 3]
/-- **The value of this line in the factor `pauli [2, 3, 2, 3] place 1 j 0 k 0`**, from its run. -/
theorem value197_0 (d : ℝ) :
    (monomial (baseExponents [2, 3]
        (lineNos Host0.num (line197_0.map toLinePoint) ++ run197_0.par_0.ls)) : HostLabels) *
        labelValue d run197_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [2, 3, 2, 3] 1 0 0)
        line197_0 :=
  pauli_line (M := Host0.products) (P := run197_0.par_0) (T := run197_0.table)
      (ps := run197_0.parts) (i := 1) (j := 2) (e := 4) (FY := run197_0.FY) (FX := run197_0.FX)
      (qs := run197_0.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run197_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run197_0.reg_zero
      run197_0.tested (by decide +kernel) run197_0.entry_1 run197_0.entry_2 run197_0.entry_4
      run197_0.clean_1 run197_0.clean_2 run197_0.labels_tested run197_0.labels_ok [2, 3, 2, 3] 1 0 0

/-- The line `23*23` on the host 0. -/
def line198_0 : List (Word.Point 4) := [.photon 2, .photon 3, .external, .photon 2, .photon 3]
/-- **The value of this line in the factor `pauli [2, 3, 2, 3] place 2 j 0 k 0`**, from its run. -/
theorem value198_0 (d : ℝ) :
    (monomial (baseExponents [2, 3]
        (lineNos Host0.num (line198_0.map toLinePoint) ++ run198_0.par_0.ls)) : HostLabels) *
        labelValue d run198_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [2, 3, 2, 3] 2 0 0)
        line198_0 :=
  pauli_line (M := Host0.products) (P := run198_0.par_0) (T := run198_0.table)
      (ps := run198_0.parts) (i := 1) (j := 2) (e := 4) (FY := run198_0.FY) (FX := run198_0.FX)
      (qs := run198_0.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run198_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run198_0.reg_zero
      run198_0.tested (by decide +kernel) run198_0.entry_1 run198_0.entry_2 run198_0.entry_4
      run198_0.clean_1 run198_0.clean_2 run198_0.labels_tested run198_0.labels_ok [2, 3, 2, 3] 2 0 0

/-- The line `232*3` on the host 0. -/
def line199_0 : List (Word.Point 4) := [.photon 2, .photon 3, .photon 2, .external, .photon 3]
/-- **The value of this line in the factor `pauli [2, 3, 2, 3] place 3 j 0 k 0`**, from its run. -/
theorem value199_0 (d : ℝ) :
    (monomial (baseExponents [2, 3]
        (lineNos Host0.num (line199_0.map toLinePoint) ++ run199_0.par_0.ls)) : HostLabels) *
        labelValue d run199_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [2, 3, 2, 3] 3 0 0)
        line199_0 :=
  pauli_line (M := Host0.products) (P := run199_0.par_0) (T := run199_0.table)
      (ps := run199_0.parts) (i := 1) (j := 2) (e := 4) (FY := run199_0.FY) (FX := run199_0.FX)
      (qs := run199_0.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run199_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run199_0.reg_zero
      run199_0.tested (by decide +kernel) run199_0.entry_1 run199_0.entry_2 run199_0.entry_4
      run199_0.clean_1 run199_0.clean_2 run199_0.labels_tested run199_0.labels_ok [2, 3, 2, 3] 3 0 0

/-- The line `2*332` on the host 0. -/
def line200_0 : List (Word.Point 4) := [.photon 2, .external, .photon 3, .photon 3, .photon 2]
/-- **The value of this line in the factor `pauli [2, 3, 3, 2] place 1 j 0 k 0`**, from its run. -/
theorem value200_0 (d : ℝ) :
    (monomial (baseExponents [2, 3]
        (lineNos Host0.num (line200_0.map toLinePoint) ++ run200_0.par_0.ls)) : HostLabels) *
        labelValue d run200_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [2, 3, 3, 2] 1 0 0)
        line200_0 :=
  pauli_line (M := Host0.products) (P := run200_0.par_0) (T := run200_0.table)
      (ps := run200_0.parts) (i := 1) (j := 2) (e := 4) (FY := run200_0.FY) (FX := run200_0.FX)
      (qs := run200_0.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run200_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run200_0.reg_zero
      run200_0.tested (by decide +kernel) run200_0.entry_1 run200_0.entry_2 run200_0.entry_4
      run200_0.clean_1 run200_0.clean_2 run200_0.labels_tested run200_0.labels_ok [2, 3, 3, 2] 1 0 0

/-- The line `23*32` on the host 0. -/
def line201_0 : List (Word.Point 4) := [.photon 2, .photon 3, .external, .photon 3, .photon 2]
/-- **The value of this line in the factor `pauli [2, 3, 3, 2] place 2 j 0 k 0`**, from its run. -/
theorem value201_0 (d : ℝ) :
    (monomial (baseExponents [2, 3]
        (lineNos Host0.num (line201_0.map toLinePoint) ++ run201_0.par_0.ls)) : HostLabels) *
        labelValue d run201_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [2, 3, 3, 2] 2 0 0)
        line201_0 :=
  pauli_line (M := Host0.products) (P := run201_0.par_0) (T := run201_0.table)
      (ps := run201_0.parts) (i := 1) (j := 2) (e := 4) (FY := run201_0.FY) (FX := run201_0.FX)
      (qs := run201_0.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run201_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run201_0.reg_zero
      run201_0.tested (by decide +kernel) run201_0.entry_1 run201_0.entry_2 run201_0.entry_4
      run201_0.clean_1 run201_0.clean_2 run201_0.labels_tested run201_0.labels_ok [2, 3, 3, 2] 2 0 0

/-- The line `233*2` on the host 0. -/
def line202_0 : List (Word.Point 4) := [.photon 2, .photon 3, .photon 3, .external, .photon 2]
/-- **The value of this line in the factor `pauli [2, 3, 3, 2] place 3 j 0 k 0`**, from its run. -/
theorem value202_0 (d : ℝ) :
    (monomial (baseExponents [2, 3]
        (lineNos Host0.num (line202_0.map toLinePoint) ++ run202_0.par_0.ls)) : HostLabels) *
        labelValue d run202_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [2, 3, 3, 2] 3 0 0)
        line202_0 :=
  pauli_line (M := Host0.products) (P := run202_0.par_0) (T := run202_0.table)
      (ps := run202_0.parts) (i := 1) (j := 2) (e := 4) (FY := run202_0.FY) (FX := run202_0.FX)
      (qs := run202_0.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run202_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run202_0.reg_zero
      run202_0.tested (by decide +kernel) run202_0.entry_1 run202_0.entry_2 run202_0.entry_4
      run202_0.clean_1 run202_0.clean_2 run202_0.labels_tested run202_0.labels_ok [2, 3, 3, 2] 3 0 0

/-- The line `3*3` on the host 0. -/
def line203_0 : List (Word.Point 4) := [.photon 3, .external, .photon 3]
/-- **The value of this line in the factor `pauli [3, 3] place 1 j 0 k 0`**, from its run. -/
theorem value203_0 (d : ℝ) :
    (monomial (baseExponents [3]
        (lineNos Host0.num (line203_0.map toLinePoint) ++ run203_0.par_0.ls)) : HostLabels) *
        labelValue d run203_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [3, 3] 1 0 0)
        line203_0 :=
  pauli_line (M := Host0.products) (P := run203_0.par_0) (T := run203_0.table)
      (ps := run203_0.parts) (i := 1) (j := 2) (e := 4) (FY := run203_0.FY) (FX := run203_0.FX)
      (qs := run203_0.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run203_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run203_0.reg_zero
      run203_0.tested (by decide +kernel) run203_0.entry_1 run203_0.entry_2 run203_0.entry_4
      run203_0.clean_1 run203_0.clean_2 run203_0.labels_tested run203_0.labels_ok [3, 3] 1 0 0

/-- The line `00` on the host 1. -/
def line204_0 : List (Word.Point 4) := [.photon 0, .photon 0]
/-- **The value of this line in the factor `mass [0, 0] j 0`**, from its run. -/
theorem value204_0 (d : ℝ) :
    (monomial (baseExponents [0]
        (lineNos Host1.num (line204_0.map toLinePoint) ++ run204_0.par_0.ls)) : HostLabels) *
        labelValue d run204_0.r_2 =
      ((16 : ℚ) : ℝ) • lineLabels (hostPhotons 1) (hostDots 1) d (.mass [0, 0] 0) line204_0 :=
  mass_line (M := Host1.products) (P := run204_0.par_0) (T := run204_0.table) (ps := run204_0.parts)
      (rs := [(1, run204_0.FY)]) (qs := run204_0.labels) (e := 2) (Host1.matches_num d)
      (hostPhotons_spec 1).1 (by decide +kernel) rfl run204_0.gram_ok (by decide +kernel)
      run204_0.reg_zero run204_0.tested (by decide +kernel)
      ⟨⟨_, by rw [run204_0.entry_1]; exact run204_0.clean_1⟩, trivial⟩ run204_0.labels_tested
      run204_0.labels_ok run204_0.entry_2 [0, 0] 0

/-- The line `123123` on the host 1. -/
def line205_0 : List (Word.Point 4) := [.photon 1, .photon 2, .photon 3, .photon 1, .photon 2, .photon 3]
/-- **The value of this line in the factor `mass [1, 2, 3, 1, 2, 3] j 0`**, from its run. -/
theorem value205_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host1.num (line205_0.map toLinePoint) ++ run205_0.par_0.ls)) : HostLabels) *
        labelValue d run205_0.r_2 =
      ((16 : ℚ) : ℝ) • lineLabels (hostPhotons 1) (hostDots 1) d (.mass [1, 2, 3, 1, 2, 3] 0)
        line205_0 :=
  mass_line (M := Host1.products) (P := run205_0.par_0) (T := run205_0.table) (ps := run205_0.parts)
      (rs := [(1, run205_0.FY)]) (qs := run205_0.labels) (e := 2) (Host1.matches_num d)
      (hostPhotons_spec 1).1 (by decide +kernel) rfl run205_0.gram_ok (by decide +kernel)
      run205_0.reg_zero run205_0.tested (by decide +kernel)
      ⟨⟨_, by rw [run205_0.entry_1]; exact run205_0.clean_1⟩, trivial⟩ run205_0.labels_tested
      run205_0.labels_ok run205_0.entry_2 [1, 2, 3, 1, 2, 3] 0

/-- The line `123321` on the host 1. -/
def line206_0 : List (Word.Point 4) := [.photon 1, .photon 2, .photon 3, .photon 3, .photon 2, .photon 1]
/-- **The value of this line in the factor `mass [1, 2, 3, 3, 2, 1] j 0`**, from its run. -/
theorem value206_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host1.num (line206_0.map toLinePoint) ++ run206_0.par_0.ls)) : HostLabels) *
        labelValue d run206_0.r_2 =
      ((16 : ℚ) : ℝ) • lineLabels (hostPhotons 1) (hostDots 1) d (.mass [1, 2, 3, 3, 2, 1] 0)
        line206_0 :=
  mass_line (M := Host1.products) (P := run206_0.par_0) (T := run206_0.table) (ps := run206_0.parts)
      (rs := [(1, run206_0.FY)]) (qs := run206_0.labels) (e := 2) (Host1.matches_num d)
      (hostPhotons_spec 1).1 (by decide +kernel) rfl run206_0.gram_ok (by decide +kernel)
      run206_0.reg_zero run206_0.tested (by decide +kernel)
      ⟨⟨_, by rw [run206_0.entry_1]; exact run206_0.clean_1⟩, trivial⟩ run206_0.labels_tested
      run206_0.labels_ok run206_0.entry_2 [1, 2, 3, 3, 2, 1] 0

/-- The line `0*0` on the host 1. -/
def line207_0 : List (Word.Point 4) := [.photon 0, .external, .photon 0]
/-- **The value of this line in the factor `charge [0, 0] place 1 j 0 k 0`**, from its run. -/
theorem value207_0 (d : ℝ) :
    (monomial (baseExponents [0]
        (lineNos Host1.num (line207_0.map toLinePoint) ++ run207_0.par_0.ls)) : HostLabels) *
        labelValue d run207_0.r_2 =
      ((16 : ℚ) : ℝ) • lineLabels (hostPhotons 1) (hostDots 1) d (.vertex false [0, 0] 1 0 0)
        line207_0 :=
  charge_line (M := Host1.products) (P := run207_0.par_0) (T := run207_0.table)
      (ps := run207_0.parts) (rs := [(1, run207_0.FY)]) (qs := run207_0.labels) (e := 2)
      (Host1.matches_num d) (hostPhotons_spec 1).1 (by decide +kernel) (by decide) rfl
      run207_0.gram_ok (by decide +kernel) run207_0.reg_zero run207_0.tested (by decide +kernel)
      ⟨⟨_, by rw [run207_0.entry_1]; exact run207_0.clean_1⟩, trivial⟩ run207_0.labels_tested
      run207_0.labels_ok run207_0.entry_2 [0, 0] 1 0 0

/-- The line `1*23123` on the host 1. -/
def line208_0 : List (Word.Point 4) := [.photon 1, .external, .photon 2, .photon 3, .photon 1, .photon 2, .photon 3]
/-- **The value of this line in the factor `charge [1, 2, 3, 1, 2, 3] place 1 j 0 k 0`**, from its run. -/
theorem value208_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host1.num (line208_0.map toLinePoint) ++ run208_0.par_0.ls)) : HostLabels) *
        labelValue d run208_0.r_2 =
      ((16 : ℚ) : ℝ) • lineLabels (hostPhotons 1) (hostDots 1) d (.vertex false [1, 2, 3, 1, 2, 3] 1
        0 0) line208_0 :=
  charge_line (M := Host1.products) (P := run208_0.par_0) (T := run208_0.table)
      (ps := run208_0.parts) (rs := [(1, run208_0.FY)]) (qs := run208_0.labels) (e := 2)
      (Host1.matches_num d) (hostPhotons_spec 1).1 (by decide +kernel) (by decide) rfl
      run208_0.gram_ok (by decide +kernel) run208_0.reg_zero run208_0.tested (by decide +kernel)
      ⟨⟨_, by rw [run208_0.entry_1]; exact run208_0.clean_1⟩, trivial⟩ run208_0.labels_tested
      run208_0.labels_ok run208_0.entry_2 [1, 2, 3, 1, 2, 3] 1 0 0

/-- The line `12*3123` on the host 1. -/
def line209_0 : List (Word.Point 4) := [.photon 1, .photon 2, .external, .photon 3, .photon 1, .photon 2, .photon 3]
/-- **The value of this line in the factor `charge [1, 2, 3, 1, 2, 3] place 2 j 0 k 0`**, from its run. -/
theorem value209_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host1.num (line209_0.map toLinePoint) ++ run209_0.par_0.ls)) : HostLabels) *
        labelValue d run209_0.r_2 =
      ((16 : ℚ) : ℝ) • lineLabels (hostPhotons 1) (hostDots 1) d (.vertex false [1, 2, 3, 1, 2, 3] 2
        0 0) line209_0 :=
  charge_line (M := Host1.products) (P := run209_0.par_0) (T := run209_0.table)
      (ps := run209_0.parts) (rs := [(1, run209_0.FY)]) (qs := run209_0.labels) (e := 2)
      (Host1.matches_num d) (hostPhotons_spec 1).1 (by decide +kernel) (by decide) rfl
      run209_0.gram_ok (by decide +kernel) run209_0.reg_zero run209_0.tested (by decide +kernel)
      ⟨⟨_, by rw [run209_0.entry_1]; exact run209_0.clean_1⟩, trivial⟩ run209_0.labels_tested
      run209_0.labels_ok run209_0.entry_2 [1, 2, 3, 1, 2, 3] 2 0 0

/-- The line `123*123` on the host 1. -/
def line210_0 : List (Word.Point 4) := [.photon 1, .photon 2, .photon 3, .external, .photon 1, .photon 2, .photon 3]
/-- **The value of this line in the factor `charge [1, 2, 3, 1, 2, 3] place 3 j 0 k 0`**, from its run. -/
theorem value210_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host1.num (line210_0.map toLinePoint) ++ run210_0.par_0.ls)) : HostLabels) *
        labelValue d run210_0.r_2 =
      ((16 : ℚ) : ℝ) • lineLabels (hostPhotons 1) (hostDots 1) d (.vertex false [1, 2, 3, 1, 2, 3] 3
        0 0) line210_0 :=
  charge_line (M := Host1.products) (P := run210_0.par_0) (T := run210_0.table)
      (ps := run210_0.parts) (rs := [(1, run210_0.FY)]) (qs := run210_0.labels) (e := 2)
      (Host1.matches_num d) (hostPhotons_spec 1).1 (by decide +kernel) (by decide) rfl
      run210_0.gram_ok (by decide +kernel) run210_0.reg_zero run210_0.tested (by decide +kernel)
      ⟨⟨_, by rw [run210_0.entry_1]; exact run210_0.clean_1⟩, trivial⟩ run210_0.labels_tested
      run210_0.labels_ok run210_0.entry_2 [1, 2, 3, 1, 2, 3] 3 0 0

/-- The line `1231*23` on the host 1. -/
def line211_0 : List (Word.Point 4) := [.photon 1, .photon 2, .photon 3, .photon 1, .external, .photon 2, .photon 3]
/-- **The value of this line in the factor `charge [1, 2, 3, 1, 2, 3] place 4 j 0 k 0`**, from its run. -/
theorem value211_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host1.num (line211_0.map toLinePoint) ++ run211_0.par_0.ls)) : HostLabels) *
        labelValue d run211_0.r_2 =
      ((16 : ℚ) : ℝ) • lineLabels (hostPhotons 1) (hostDots 1) d (.vertex false [1, 2, 3, 1, 2, 3] 4
        0 0) line211_0 :=
  charge_line (M := Host1.products) (P := run211_0.par_0) (T := run211_0.table)
      (ps := run211_0.parts) (rs := [(1, run211_0.FY)]) (qs := run211_0.labels) (e := 2)
      (Host1.matches_num d) (hostPhotons_spec 1).1 (by decide +kernel) (by decide) rfl
      run211_0.gram_ok (by decide +kernel) run211_0.reg_zero run211_0.tested (by decide +kernel)
      ⟨⟨_, by rw [run211_0.entry_1]; exact run211_0.clean_1⟩, trivial⟩ run211_0.labels_tested
      run211_0.labels_ok run211_0.entry_2 [1, 2, 3, 1, 2, 3] 4 0 0

/-- The line `12312*3` on the host 1. -/
def line212_0 : List (Word.Point 4) := [.photon 1, .photon 2, .photon 3, .photon 1, .photon 2, .external, .photon 3]
/-- **The value of this line in the factor `charge [1, 2, 3, 1, 2, 3] place 5 j 0 k 0`**, from its run. -/
theorem value212_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host1.num (line212_0.map toLinePoint) ++ run212_0.par_0.ls)) : HostLabels) *
        labelValue d run212_0.r_2 =
      ((16 : ℚ) : ℝ) • lineLabels (hostPhotons 1) (hostDots 1) d (.vertex false [1, 2, 3, 1, 2, 3] 5
        0 0) line212_0 :=
  charge_line (M := Host1.products) (P := run212_0.par_0) (T := run212_0.table)
      (ps := run212_0.parts) (rs := [(1, run212_0.FY)]) (qs := run212_0.labels) (e := 2)
      (Host1.matches_num d) (hostPhotons_spec 1).1 (by decide +kernel) (by decide) rfl
      run212_0.gram_ok (by decide +kernel) run212_0.reg_zero run212_0.tested (by decide +kernel)
      ⟨⟨_, by rw [run212_0.entry_1]; exact run212_0.clean_1⟩, trivial⟩ run212_0.labels_tested
      run212_0.labels_ok run212_0.entry_2 [1, 2, 3, 1, 2, 3] 5 0 0

/-- The line `1*23321` on the host 1. -/
def line213_0 : List (Word.Point 4) := [.photon 1, .external, .photon 2, .photon 3, .photon 3, .photon 2, .photon 1]
/-- **The value of this line in the factor `charge [1, 2, 3, 3, 2, 1] place 1 j 0 k 0`**, from its run. -/
theorem value213_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host1.num (line213_0.map toLinePoint) ++ run213_0.par_0.ls)) : HostLabels) *
        labelValue d run213_0.r_2 =
      ((16 : ℚ) : ℝ) • lineLabels (hostPhotons 1) (hostDots 1) d (.vertex false [1, 2, 3, 3, 2, 1] 1
        0 0) line213_0 :=
  charge_line (M := Host1.products) (P := run213_0.par_0) (T := run213_0.table)
      (ps := run213_0.parts) (rs := [(1, run213_0.FY)]) (qs := run213_0.labels) (e := 2)
      (Host1.matches_num d) (hostPhotons_spec 1).1 (by decide +kernel) (by decide) rfl
      run213_0.gram_ok (by decide +kernel) run213_0.reg_zero run213_0.tested (by decide +kernel)
      ⟨⟨_, by rw [run213_0.entry_1]; exact run213_0.clean_1⟩, trivial⟩ run213_0.labels_tested
      run213_0.labels_ok run213_0.entry_2 [1, 2, 3, 3, 2, 1] 1 0 0

/-- The line `12*3321` on the host 1. -/
def line214_0 : List (Word.Point 4) := [.photon 1, .photon 2, .external, .photon 3, .photon 3, .photon 2, .photon 1]
/-- **The value of this line in the factor `charge [1, 2, 3, 3, 2, 1] place 2 j 0 k 0`**, from its run. -/
theorem value214_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host1.num (line214_0.map toLinePoint) ++ run214_0.par_0.ls)) : HostLabels) *
        labelValue d run214_0.r_2 =
      ((16 : ℚ) : ℝ) • lineLabels (hostPhotons 1) (hostDots 1) d (.vertex false [1, 2, 3, 3, 2, 1] 2
        0 0) line214_0 :=
  charge_line (M := Host1.products) (P := run214_0.par_0) (T := run214_0.table)
      (ps := run214_0.parts) (rs := [(1, run214_0.FY)]) (qs := run214_0.labels) (e := 2)
      (Host1.matches_num d) (hostPhotons_spec 1).1 (by decide +kernel) (by decide) rfl
      run214_0.gram_ok (by decide +kernel) run214_0.reg_zero run214_0.tested (by decide +kernel)
      ⟨⟨_, by rw [run214_0.entry_1]; exact run214_0.clean_1⟩, trivial⟩ run214_0.labels_tested
      run214_0.labels_ok run214_0.entry_2 [1, 2, 3, 3, 2, 1] 2 0 0

/-- The line `123*321` on the host 1. -/
def line215_0 : List (Word.Point 4) := [.photon 1, .photon 2, .photon 3, .external, .photon 3, .photon 2, .photon 1]
/-- **The value of this line in the factor `charge [1, 2, 3, 3, 2, 1] place 3 j 0 k 0`**, from its run. -/
theorem value215_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host1.num (line215_0.map toLinePoint) ++ run215_0.par_0.ls)) : HostLabels) *
        labelValue d run215_0.r_2 =
      ((16 : ℚ) : ℝ) • lineLabels (hostPhotons 1) (hostDots 1) d (.vertex false [1, 2, 3, 3, 2, 1] 3
        0 0) line215_0 :=
  charge_line (M := Host1.products) (P := run215_0.par_0) (T := run215_0.table)
      (ps := run215_0.parts) (rs := [(1, run215_0.FY)]) (qs := run215_0.labels) (e := 2)
      (Host1.matches_num d) (hostPhotons_spec 1).1 (by decide +kernel) (by decide) rfl
      run215_0.gram_ok (by decide +kernel) run215_0.reg_zero run215_0.tested (by decide +kernel)
      ⟨⟨_, by rw [run215_0.entry_1]; exact run215_0.clean_1⟩, trivial⟩ run215_0.labels_tested
      run215_0.labels_ok run215_0.entry_2 [1, 2, 3, 3, 2, 1] 3 0 0

/-- The line `1233*21` on the host 1. -/
def line216_0 : List (Word.Point 4) := [.photon 1, .photon 2, .photon 3, .photon 3, .external, .photon 2, .photon 1]
/-- **The value of this line in the factor `charge [1, 2, 3, 3, 2, 1] place 4 j 0 k 0`**, from its run. -/
theorem value216_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host1.num (line216_0.map toLinePoint) ++ run216_0.par_0.ls)) : HostLabels) *
        labelValue d run216_0.r_2 =
      ((16 : ℚ) : ℝ) • lineLabels (hostPhotons 1) (hostDots 1) d (.vertex false [1, 2, 3, 3, 2, 1] 4
        0 0) line216_0 :=
  charge_line (M := Host1.products) (P := run216_0.par_0) (T := run216_0.table)
      (ps := run216_0.parts) (rs := [(1, run216_0.FY)]) (qs := run216_0.labels) (e := 2)
      (Host1.matches_num d) (hostPhotons_spec 1).1 (by decide +kernel) (by decide) rfl
      run216_0.gram_ok (by decide +kernel) run216_0.reg_zero run216_0.tested (by decide +kernel)
      ⟨⟨_, by rw [run216_0.entry_1]; exact run216_0.clean_1⟩, trivial⟩ run216_0.labels_tested
      run216_0.labels_ok run216_0.entry_2 [1, 2, 3, 3, 2, 1] 4 0 0

/-- The line `12332*1` on the host 1. -/
def line217_0 : List (Word.Point 4) := [.photon 1, .photon 2, .photon 3, .photon 3, .photon 2, .external, .photon 1]
/-- **The value of this line in the factor `charge [1, 2, 3, 3, 2, 1] place 5 j 0 k 0`**, from its run. -/
theorem value217_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host1.num (line217_0.map toLinePoint) ++ run217_0.par_0.ls)) : HostLabels) *
        labelValue d run217_0.r_2 =
      ((16 : ℚ) : ℝ) • lineLabels (hostPhotons 1) (hostDots 1) d (.vertex false [1, 2, 3, 3, 2, 1] 5
        0 0) line217_0 :=
  charge_line (M := Host1.products) (P := run217_0.par_0) (T := run217_0.table)
      (ps := run217_0.parts) (rs := [(1, run217_0.FY)]) (qs := run217_0.labels) (e := 2)
      (Host1.matches_num d) (hostPhotons_spec 1).1 (by decide +kernel) (by decide) rfl
      run217_0.gram_ok (by decide +kernel) run217_0.reg_zero run217_0.tested (by decide +kernel)
      ⟨⟨_, by rw [run217_0.entry_1]; exact run217_0.clean_1⟩, trivial⟩ run217_0.labels_tested
      run217_0.labels_ok run217_0.entry_2 [1, 2, 3, 3, 2, 1] 5 0 0

/-- The line `0*0` on the host 1. -/
def line218_0 : List (Word.Point 4) := [.photon 0, .external, .photon 0]
/-- **The value of this line in the factor `pauli [0, 0] place 1 j 0 k 0`**, from its run. -/
theorem value218_0 (d : ℝ) :
    (monomial (baseExponents [0]
        (lineNos Host1.num (line218_0.map toLinePoint) ++ run218_0.par_0.ls)) : HostLabels) *
        labelValue d run218_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 1) (hostDots 1) d (.vertex true [0, 0] 1 0 0)
        line218_0 :=
  pauli_line (M := Host1.products) (P := run218_0.par_0) (T := run218_0.table)
      (ps := run218_0.parts) (i := 1) (j := 2) (e := 4) (FY := run218_0.FY) (FX := run218_0.FX)
      (qs := run218_0.labels) (Host1.matches_num d) (hostPhotons_spec 1).1 (by decide +kernel) rfl
      run218_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run218_0.reg_zero
      run218_0.tested (by decide +kernel) run218_0.entry_1 run218_0.entry_2 run218_0.entry_4
      run218_0.clean_1 run218_0.clean_2 run218_0.labels_tested run218_0.labels_ok [0, 0] 1 0 0

/-- The line `0*o0` on the host 1. -/
def line219_0 : List (Word.Point 4) := [.photon 0, .external, .unit, .photon 0]
/-- **The value of this line in the factor `pauli [0, 0] place 1 j 0 k 1`**, from its run. -/
theorem value219_0 (d : ℝ) :
    (monomial (baseExponents [0]
        (lineNos Host1.num (line219_0.map toLinePoint) ++ run219_0.par_0.ls)) : HostLabels) *
        labelValue d run219_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 1) (hostDots 1) d (.vertex true [0, 0] 1 0 1)
        line219_0 :=
  pauli_line (M := Host1.products) (P := run219_0.par_0) (T := run219_0.table)
      (ps := run219_0.parts) (i := 1) (j := 2) (e := 4) (FY := run219_0.FY) (FX := run219_0.FX)
      (qs := run219_0.labels) (Host1.matches_num d) (hostPhotons_spec 1).1 (by decide +kernel) rfl
      run219_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run219_0.reg_zero
      run219_0.tested (by decide +kernel) run219_0.entry_1 run219_0.entry_2 run219_0.entry_4
      run219_0.clean_1 run219_0.clean_2 run219_0.labels_tested run219_0.labels_ok [0, 0] 1 0 1

/-- The line `0o*0` on the host 1. -/
def line220_0 : List (Word.Point 4) := [.photon 0, .unit, .external, .photon 0]
/-- **The value of this line in the factor `pauli [0, 0] place 1 j 1 k 0`**, from its run. -/
theorem value220_0 (d : ℝ) :
    (monomial (baseExponents [0]
        (lineNos Host1.num (line220_0.map toLinePoint) ++ run220_0.par_0.ls)) : HostLabels) *
        labelValue d run220_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 1) (hostDots 1) d (.vertex true [0, 0] 1 1 0)
        line220_0 :=
  pauli_line (M := Host1.products) (P := run220_0.par_0) (T := run220_0.table)
      (ps := run220_0.parts) (i := 1) (j := 2) (e := 4) (FY := run220_0.FY) (FX := run220_0.FX)
      (qs := run220_0.labels) (Host1.matches_num d) (hostPhotons_spec 1).1 (by decide +kernel) rfl
      run220_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run220_0.reg_zero
      run220_0.tested (by decide +kernel) run220_0.entry_1 run220_0.entry_2 run220_0.entry_4
      run220_0.clean_1 run220_0.clean_2 run220_0.labels_tested run220_0.labels_ok [0, 0] 1 1 0

/-- The line `1*23123` on the host 1. -/
def line221_0 : List (Word.Point 4) := [.photon 1, .external, .photon 2, .photon 3, .photon 1, .photon 2, .photon 3]
/-- **The value of this line in the factor `pauli [1, 2, 3, 1, 2, 3] place 1 j 0 k 0`**, from its run. -/
theorem value221_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host1.num (line221_0.map toLinePoint) ++ run221_0.par_0.ls)) : HostLabels) *
        labelValue d run221_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 1) (hostDots 1) d (.vertex true [1, 2, 3, 1, 2, 3] 1
        0 0) line221_0 :=
  pauli_line (M := Host1.products) (P := run221_0.par_0) (T := run221_0.table)
      (ps := run221_0.parts) (i := 1) (j := 2) (e := 4) (FY := run221_0.FY) (FX := run221_0.FX)
      (qs := run221_0.labels) (Host1.matches_num d) (hostPhotons_spec 1).1 (by decide +kernel) rfl
      run221_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run221_0.reg_zero
      run221_0.tested (by decide +kernel) run221_0.entry_1 run221_0.entry_2 run221_0.entry_4
      run221_0.clean_1 run221_0.clean_2 run221_0.labels_tested run221_0.labels_ok [1, 2, 3, 1, 2, 3]
      1 0 0

end QED.FourLoop.GroupV.FactorRuns
