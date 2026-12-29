/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.TraceLabels.HostData
public import QED.FourLoop.GroupV.TraceLabels.FactorLines
public import QED.FourLoop.GroupV.FactorRuns.Runs07

/-!
# Values of the lines of factors from their runs, part 07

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

/-- The line `10*022o1` on the host 0. -/
def line142_0 : List (Word.Point 4) := [.photon 1, .photon 0, .external, .photon 0, .photon 2, .photon 2, .unit, .photon 1]
/-- **The value of this line in the factor `pauli [1, 0, 0, 2, 2, 1] place 2 j 0 k 1`**, from its run. -/
theorem value142_0 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2]
        (lineNos Host0.num (line142_0.map toLinePoint) ++ run142_0.par_0.ls)) : HostLabels) *
        labelValue d run142_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [1, 0, 0, 2, 2, 1] 2
        0 1) line142_0 :=
  pauli_line (M := Host0.products) (P := run142_0.par_0) (T := run142_0.table)
      (ps := run142_0.parts) (i := 1) (j := 2) (e := 4) (FY := run142_0.FY) (FX := run142_0.FX)
      (qs := run142_0.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run142_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run142_0.reg_zero
      run142_0.tested (by decide +kernel) run142_0.entry_1 run142_0.entry_2 run142_0.entry_4
      run142_0.clean_1 run142_0.clean_2 run142_0.labels_tested run142_0.labels_ok [1, 0, 0, 2, 2, 1]
      2 0 1

/-- The line `10*02o21` on the host 0. -/
def line142_1 : List (Word.Point 4) := [.photon 1, .photon 0, .external, .photon 0, .photon 2, .unit, .photon 2, .photon 1]
/-- **The value of this line in the factor `pauli [1, 0, 0, 2, 2, 1] place 2 j 0 k 1`**, from its run. -/
theorem value142_1 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2]
        (lineNos Host0.num (line142_1.map toLinePoint) ++ run142_1.par_0.ls)) : HostLabels) *
        labelValue d run142_1.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [1, 0, 0, 2, 2, 1] 2
        0 1) line142_1 :=
  pauli_line (M := Host0.products) (P := run142_1.par_0) (T := run142_1.table)
      (ps := run142_1.parts) (i := 1) (j := 2) (e := 4) (FY := run142_1.FY) (FX := run142_1.FX)
      (qs := run142_1.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run142_1.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run142_1.reg_zero
      run142_1.tested (by decide +kernel) run142_1.entry_1 run142_1.entry_2 run142_1.entry_4
      run142_1.clean_1 run142_1.clean_2 run142_1.labels_tested run142_1.labels_ok [1, 0, 0, 2, 2, 1]
      2 0 1

/-- The line `10*0o221` on the host 0. -/
def line142_2 : List (Word.Point 4) := [.photon 1, .photon 0, .external, .photon 0, .unit, .photon 2, .photon 2, .photon 1]
/-- **The value of this line in the factor `pauli [1, 0, 0, 2, 2, 1] place 2 j 0 k 1`**, from its run. -/
theorem value142_2 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2]
        (lineNos Host0.num (line142_2.map toLinePoint) ++ run142_2.par_0.ls)) : HostLabels) *
        labelValue d run142_2.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [1, 0, 0, 2, 2, 1] 2
        0 1) line142_2 :=
  pauli_line (M := Host0.products) (P := run142_2.par_0) (T := run142_2.table)
      (ps := run142_2.parts) (i := 1) (j := 2) (e := 4) (FY := run142_2.FY) (FX := run142_2.FX)
      (qs := run142_2.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run142_2.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run142_2.reg_zero
      run142_2.tested (by decide +kernel) run142_2.entry_1 run142_2.entry_2 run142_2.entry_4
      run142_2.clean_1 run142_2.clean_2 run142_2.labels_tested run142_2.labels_ok [1, 0, 0, 2, 2, 1]
      2 0 1

/-- The line `10*o0221` on the host 0. -/
def line142_3 : List (Word.Point 4) := [.photon 1, .photon 0, .external, .unit, .photon 0, .photon 2, .photon 2, .photon 1]
/-- **The value of this line in the factor `pauli [1, 0, 0, 2, 2, 1] place 2 j 0 k 1`**, from its run. -/
theorem value142_3 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2]
        (lineNos Host0.num (line142_3.map toLinePoint) ++ run142_3.par_0.ls)) : HostLabels) *
        labelValue d run142_3.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [1, 0, 0, 2, 2, 1] 2
        0 1) line142_3 :=
  pauli_line (M := Host0.products) (P := run142_3.par_0) (T := run142_3.table)
      (ps := run142_3.parts) (i := 1) (j := 2) (e := 4) (FY := run142_3.FY) (FX := run142_3.FX)
      (qs := run142_3.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run142_3.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run142_3.reg_zero
      run142_3.tested (by decide +kernel) run142_3.entry_1 run142_3.entry_2 run142_3.entry_4
      run142_3.clean_1 run142_3.clean_2 run142_3.labels_tested run142_3.labels_ok [1, 0, 0, 2, 2, 1]
      2 0 1

/-- The line `10o*0221` on the host 0. -/
def line143_0 : List (Word.Point 4) := [.photon 1, .photon 0, .unit, .external, .photon 0, .photon 2, .photon 2, .photon 1]
/-- **The value of this line in the factor `pauli [1, 0, 0, 2, 2, 1] place 2 j 1 k 0`**, from its run. -/
theorem value143_0 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2]
        (lineNos Host0.num (line143_0.map toLinePoint) ++ run143_0.par_0.ls)) : HostLabels) *
        labelValue d run143_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [1, 0, 0, 2, 2, 1] 2
        1 0) line143_0 :=
  pauli_line (M := Host0.products) (P := run143_0.par_0) (T := run143_0.table)
      (ps := run143_0.parts) (i := 1) (j := 2) (e := 4) (FY := run143_0.FY) (FX := run143_0.FX)
      (qs := run143_0.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run143_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run143_0.reg_zero
      run143_0.tested (by decide +kernel) run143_0.entry_1 run143_0.entry_2 run143_0.entry_4
      run143_0.clean_1 run143_0.clean_2 run143_0.labels_tested run143_0.labels_ok [1, 0, 0, 2, 2, 1]
      2 1 0

/-- The line `1o0*0221` on the host 0. -/
def line143_1 : List (Word.Point 4) := [.photon 1, .unit, .photon 0, .external, .photon 0, .photon 2, .photon 2, .photon 1]
/-- **The value of this line in the factor `pauli [1, 0, 0, 2, 2, 1] place 2 j 1 k 0`**, from its run. -/
theorem value143_1 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2]
        (lineNos Host0.num (line143_1.map toLinePoint) ++ run143_1.par_0.ls)) : HostLabels) *
        labelValue d run143_1.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [1, 0, 0, 2, 2, 1] 2
        1 0) line143_1 :=
  pauli_line (M := Host0.products) (P := run143_1.par_0) (T := run143_1.table)
      (ps := run143_1.parts) (i := 1) (j := 2) (e := 4) (FY := run143_1.FY) (FX := run143_1.FX)
      (qs := run143_1.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run143_1.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run143_1.reg_zero
      run143_1.tested (by decide +kernel) run143_1.entry_1 run143_1.entry_2 run143_1.entry_4
      run143_1.clean_1 run143_1.clean_2 run143_1.labels_tested run143_1.labels_ok [1, 0, 0, 2, 2, 1]
      2 1 0

/-- The line `1002*2o1` on the host 0. -/
def line146_0 : List (Word.Point 4) := [.photon 1, .photon 0, .photon 0, .photon 2, .external, .photon 2, .unit, .photon 1]
/-- **The value of this line in the factor `pauli [1, 0, 0, 2, 2, 1] place 4 j 0 k 1`**, from its run. -/
theorem value146_0 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2]
        (lineNos Host0.num (line146_0.map toLinePoint) ++ run146_0.par_0.ls)) : HostLabels) *
        labelValue d run146_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [1, 0, 0, 2, 2, 1] 4
        0 1) line146_0 :=
  pauli_line (M := Host0.products) (P := run146_0.par_0) (T := run146_0.table)
      (ps := run146_0.parts) (i := 1) (j := 2) (e := 4) (FY := run146_0.FY) (FX := run146_0.FX)
      (qs := run146_0.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run146_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run146_0.reg_zero
      run146_0.tested (by decide +kernel) run146_0.entry_1 run146_0.entry_2 run146_0.entry_4
      run146_0.clean_1 run146_0.clean_2 run146_0.labels_tested run146_0.labels_ok [1, 0, 0, 2, 2, 1]
      4 0 1

/-- The line `1002*o21` on the host 0. -/
def line146_1 : List (Word.Point 4) := [.photon 1, .photon 0, .photon 0, .photon 2, .external, .unit, .photon 2, .photon 1]
/-- **The value of this line in the factor `pauli [1, 0, 0, 2, 2, 1] place 4 j 0 k 1`**, from its run. -/
theorem value146_1 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2]
        (lineNos Host0.num (line146_1.map toLinePoint) ++ run146_1.par_0.ls)) : HostLabels) *
        labelValue d run146_1.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [1, 0, 0, 2, 2, 1] 4
        0 1) line146_1 :=
  pauli_line (M := Host0.products) (P := run146_1.par_0) (T := run146_1.table)
      (ps := run146_1.parts) (i := 1) (j := 2) (e := 4) (FY := run146_1.FY) (FX := run146_1.FX)
      (qs := run146_1.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run146_1.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run146_1.reg_zero
      run146_1.tested (by decide +kernel) run146_1.entry_1 run146_1.entry_2 run146_1.entry_4
      run146_1.clean_1 run146_1.clean_2 run146_1.labels_tested run146_1.labels_ok [1, 0, 0, 2, 2, 1]
      4 0 1

/-- The line `1002o*21` on the host 0. -/
def line147_0 : List (Word.Point 4) := [.photon 1, .photon 0, .photon 0, .photon 2, .unit, .external, .photon 2, .photon 1]
/-- **The value of this line in the factor `pauli [1, 0, 0, 2, 2, 1] place 4 j 1 k 0`**, from its run. -/
theorem value147_0 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2]
        (lineNos Host0.num (line147_0.map toLinePoint) ++ run147_0.par_0.ls)) : HostLabels) *
        labelValue d run147_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [1, 0, 0, 2, 2, 1] 4
        1 0) line147_0 :=
  pauli_line (M := Host0.products) (P := run147_0.par_0) (T := run147_0.table)
      (ps := run147_0.parts) (i := 1) (j := 2) (e := 4) (FY := run147_0.FY) (FX := run147_0.FX)
      (qs := run147_0.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run147_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run147_0.reg_zero
      run147_0.tested (by decide +kernel) run147_0.entry_1 run147_0.entry_2 run147_0.entry_4
      run147_0.clean_1 run147_0.clean_2 run147_0.labels_tested run147_0.labels_ok [1, 0, 0, 2, 2, 1]
      4 1 0

/-- The line `100o2*21` on the host 0. -/
def line147_1 : List (Word.Point 4) := [.photon 1, .photon 0, .photon 0, .unit, .photon 2, .external, .photon 2, .photon 1]
/-- **The value of this line in the factor `pauli [1, 0, 0, 2, 2, 1] place 4 j 1 k 0`**, from its run. -/
theorem value147_1 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2]
        (lineNos Host0.num (line147_1.map toLinePoint) ++ run147_1.par_0.ls)) : HostLabels) *
        labelValue d run147_1.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [1, 0, 0, 2, 2, 1] 4
        1 0) line147_1 :=
  pauli_line (M := Host0.products) (P := run147_1.par_0) (T := run147_1.table)
      (ps := run147_1.parts) (i := 1) (j := 2) (e := 4) (FY := run147_1.FY) (FX := run147_1.FX)
      (qs := run147_1.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run147_1.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run147_1.reg_zero
      run147_1.tested (by decide +kernel) run147_1.entry_1 run147_1.entry_2 run147_1.entry_4
      run147_1.clean_1 run147_1.clean_2 run147_1.labels_tested run147_1.labels_ok [1, 0, 0, 2, 2, 1]
      4 1 0

/-- The line `10o02*21` on the host 0. -/
def line147_2 : List (Word.Point 4) := [.photon 1, .photon 0, .unit, .photon 0, .photon 2, .external, .photon 2, .photon 1]
/-- **The value of this line in the factor `pauli [1, 0, 0, 2, 2, 1] place 4 j 1 k 0`**, from its run. -/
theorem value147_2 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2]
        (lineNos Host0.num (line147_2.map toLinePoint) ++ run147_2.par_0.ls)) : HostLabels) *
        labelValue d run147_2.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [1, 0, 0, 2, 2, 1] 4
        1 0) line147_2 :=
  pauli_line (M := Host0.products) (P := run147_2.par_0) (T := run147_2.table)
      (ps := run147_2.parts) (i := 1) (j := 2) (e := 4) (FY := run147_2.FY) (FX := run147_2.FX)
      (qs := run147_2.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run147_2.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run147_2.reg_zero
      run147_2.tested (by decide +kernel) run147_2.entry_1 run147_2.entry_2 run147_2.entry_4
      run147_2.clean_1 run147_2.clean_2 run147_2.labels_tested run147_2.labels_ok [1, 0, 0, 2, 2, 1]
      4 1 0

/-- The line `1o002*21` on the host 0. -/
def line147_3 : List (Word.Point 4) := [.photon 1, .unit, .photon 0, .photon 0, .photon 2, .external, .photon 2, .photon 1]
/-- **The value of this line in the factor `pauli [1, 0, 0, 2, 2, 1] place 4 j 1 k 0`**, from its run. -/
theorem value147_3 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2]
        (lineNos Host0.num (line147_3.map toLinePoint) ++ run147_3.par_0.ls)) : HostLabels) *
        labelValue d run147_3.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [1, 0, 0, 2, 2, 1] 4
        1 0) line147_3 :=
  pauli_line (M := Host0.products) (P := run147_3.par_0) (T := run147_3.table)
      (ps := run147_3.parts) (i := 1) (j := 2) (e := 4) (FY := run147_3.FY) (FX := run147_3.FX)
      (qs := run147_3.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run147_3.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run147_3.reg_zero
      run147_3.tested (by decide +kernel) run147_3.entry_1 run147_3.entry_2 run147_3.entry_4
      run147_3.clean_1 run147_3.clean_2 run147_3.labels_tested run147_3.labels_ok [1, 0, 0, 2, 2, 1]
      4 1 0

end QED.FourLoop.GroupV.FactorRuns
