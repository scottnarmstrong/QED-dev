/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.TraceLabels.HostData
public import QED.FourLoop.GroupV.TraceLabels.FactorLines
public import QED.FourLoop.GroupV.FactorRuns.Runs23

/-!
# Values of the lines of factors from their runs, part 23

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

/-- The line `23132o*1` on the host 2. -/
def line339_0 : List (Word.Point 4) := [.photon 2, .photon 3, .photon 1, .photon 3, .photon 2, .unit, .external, .photon 1]
/-- **The value of this line in the factor `pauli [2, 3, 1, 3, 2, 1] place 5 j 1 k 0`**, from its run. -/
theorem value339_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line339_0.map toLinePoint) ++ run339_0.par_0.ls)) : HostLabels) *
        labelValue d run339_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex true [2, 3, 1, 3, 2, 1] 5
        1 0) line339_0 :=
  pauli_line (M := Host2.products) (P := run339_0.par_0) (T := run339_0.table)
      (ps := run339_0.parts) (i := 1) (j := 2) (e := 4) (FY := run339_0.FY) (FX := run339_0.FX)
      (qs := run339_0.labels) (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) rfl
      run339_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run339_0.reg_zero
      run339_0.tested (by decide +kernel) run339_0.entry_1 run339_0.entry_2 run339_0.entry_4
      run339_0.clean_1 run339_0.clean_2 run339_0.labels_tested run339_0.labels_ok [2, 3, 1, 3, 2, 1]
      5 1 0

/-- The line `2313o2*1` on the host 2. -/
def line339_1 : List (Word.Point 4) := [.photon 2, .photon 3, .photon 1, .photon 3, .unit, .photon 2, .external, .photon 1]
/-- **The value of this line in the factor `pauli [2, 3, 1, 3, 2, 1] place 5 j 1 k 0`**, from its run. -/
theorem value339_1 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line339_1.map toLinePoint) ++ run339_1.par_0.ls)) : HostLabels) *
        labelValue d run339_1.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex true [2, 3, 1, 3, 2, 1] 5
        1 0) line339_1 :=
  pauli_line (M := Host2.products) (P := run339_1.par_0) (T := run339_1.table)
      (ps := run339_1.parts) (i := 1) (j := 2) (e := 4) (FY := run339_1.FY) (FX := run339_1.FX)
      (qs := run339_1.labels) (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) rfl
      run339_1.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run339_1.reg_zero
      run339_1.tested (by decide +kernel) run339_1.entry_1 run339_1.entry_2 run339_1.entry_4
      run339_1.clean_1 run339_1.clean_2 run339_1.labels_tested run339_1.labels_ok [2, 3, 1, 3, 2, 1]
      5 1 0

/-- The line `231o32*1` on the host 2. -/
def line339_2 : List (Word.Point 4) := [.photon 2, .photon 3, .photon 1, .unit, .photon 3, .photon 2, .external, .photon 1]
/-- **The value of this line in the factor `pauli [2, 3, 1, 3, 2, 1] place 5 j 1 k 0`**, from its run. -/
theorem value339_2 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line339_2.map toLinePoint) ++ run339_2.par_0.ls)) : HostLabels) *
        labelValue d run339_2.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex true [2, 3, 1, 3, 2, 1] 5
        1 0) line339_2 :=
  pauli_line (M := Host2.products) (P := run339_2.par_0) (T := run339_2.table)
      (ps := run339_2.parts) (i := 1) (j := 2) (e := 4) (FY := run339_2.FY) (FX := run339_2.FX)
      (qs := run339_2.labels) (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) rfl
      run339_2.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run339_2.reg_zero
      run339_2.tested (by decide +kernel) run339_2.entry_1 run339_2.entry_2 run339_2.entry_4
      run339_2.clean_1 run339_2.clean_2 run339_2.labels_tested run339_2.labels_ok [2, 3, 1, 3, 2, 1]
      5 1 0

/-- The line `23o132*1` on the host 2. -/
def line339_3 : List (Word.Point 4) := [.photon 2, .photon 3, .unit, .photon 1, .photon 3, .photon 2, .external, .photon 1]
/-- **The value of this line in the factor `pauli [2, 3, 1, 3, 2, 1] place 5 j 1 k 0`**, from its run. -/
theorem value339_3 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line339_3.map toLinePoint) ++ run339_3.par_0.ls)) : HostLabels) *
        labelValue d run339_3.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex true [2, 3, 1, 3, 2, 1] 5
        1 0) line339_3 :=
  pauli_line (M := Host2.products) (P := run339_3.par_0) (T := run339_3.table)
      (ps := run339_3.parts) (i := 1) (j := 2) (e := 4) (FY := run339_3.FY) (FX := run339_3.FX)
      (qs := run339_3.labels) (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) rfl
      run339_3.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run339_3.reg_zero
      run339_3.tested (by decide +kernel) run339_3.entry_1 run339_3.entry_2 run339_3.entry_4
      run339_3.clean_1 run339_3.clean_2 run339_3.labels_tested run339_3.labels_ok [2, 3, 1, 3, 2, 1]
      5 1 0

/-- The line `2o3132*1` on the host 2. -/
def line339_4 : List (Word.Point 4) := [.photon 2, .unit, .photon 3, .photon 1, .photon 3, .photon 2, .external, .photon 1]
/-- **The value of this line in the factor `pauli [2, 3, 1, 3, 2, 1] place 5 j 1 k 0`**, from its run. -/
theorem value339_4 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line339_4.map toLinePoint) ++ run339_4.par_0.ls)) : HostLabels) *
        labelValue d run339_4.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex true [2, 3, 1, 3, 2, 1] 5
        1 0) line339_4 :=
  pauli_line (M := Host2.products) (P := run339_4.par_0) (T := run339_4.table)
      (ps := run339_4.parts) (i := 1) (j := 2) (e := 4) (FY := run339_4.FY) (FX := run339_4.FX)
      (qs := run339_4.labels) (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) rfl
      run339_4.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run339_4.reg_zero
      run339_4.tested (by decide +kernel) run339_4.entry_1 run339_4.entry_2 run339_4.entry_4
      run339_4.clean_1 run339_4.clean_2 run339_4.labels_tested run339_4.labels_ok [2, 3, 1, 3, 2, 1]
      5 1 0

end QED.FourLoop.GroupV.FactorRuns
