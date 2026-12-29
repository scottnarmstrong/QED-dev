/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.TraceLabels.HostData
public import QED.FourLoop.GroupV.TraceLabels.FactorLines
public import QED.FourLoop.GroupV.FactorRuns.Runs17

/-!
# Values of the lines of factors from their runs, part 17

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

/-- The line `12*3312` on the host 2. -/
def line298_0 : List (Word.Point 4) := [.photon 1, .photon 2, .external, .photon 3, .photon 3, .photon 1, .photon 2]
/-- **The value of this line in the factor `pauli [1, 2, 3, 3, 1, 2] place 2 j 0 k 0`**, from its run. -/
theorem value298_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line298_0.map toLinePoint) ++ run298_0.par_0.ls)) : HostLabels) *
        labelValue d run298_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex true [1, 2, 3, 3, 1, 2] 2
        0 0) line298_0 :=
  pauli_line (M := Host2.products) (P := run298_0.par_0) (T := run298_0.table)
      (ps := run298_0.parts) (i := 1) (j := 2) (e := 4) (FY := run298_0.FY) (FX := run298_0.FX)
      (qs := run298_0.labels) (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) rfl
      run298_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run298_0.reg_zero
      run298_0.tested (by decide +kernel) run298_0.entry_1 run298_0.entry_2 run298_0.entry_4
      run298_0.clean_1 run298_0.clean_2 run298_0.labels_tested run298_0.labels_ok [1, 2, 3, 3, 1, 2]
      2 0 0

/-- The line `12*331o2` on the host 2. -/
def line299_0 : List (Word.Point 4) := [.photon 1, .photon 2, .external, .photon 3, .photon 3, .photon 1, .unit, .photon 2]
/-- **The value of this line in the factor `pauli [1, 2, 3, 3, 1, 2] place 2 j 0 k 1`**, from its run. -/
theorem value299_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line299_0.map toLinePoint) ++ run299_0.par_0.ls)) : HostLabels) *
        labelValue d run299_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex true [1, 2, 3, 3, 1, 2] 2
        0 1) line299_0 :=
  pauli_line (M := Host2.products) (P := run299_0.par_0) (T := run299_0.table)
      (ps := run299_0.parts) (i := 1) (j := 2) (e := 4) (FY := run299_0.FY) (FX := run299_0.FX)
      (qs := run299_0.labels) (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) rfl
      run299_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run299_0.reg_zero
      run299_0.tested (by decide +kernel) run299_0.entry_1 run299_0.entry_2 run299_0.entry_4
      run299_0.clean_1 run299_0.clean_2 run299_0.labels_tested run299_0.labels_ok [1, 2, 3, 3, 1, 2]
      2 0 1

/-- The line `12*33o12` on the host 2. -/
def line299_1 : List (Word.Point 4) := [.photon 1, .photon 2, .external, .photon 3, .photon 3, .unit, .photon 1, .photon 2]
/-- **The value of this line in the factor `pauli [1, 2, 3, 3, 1, 2] place 2 j 0 k 1`**, from its run. -/
theorem value299_1 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line299_1.map toLinePoint) ++ run299_1.par_0.ls)) : HostLabels) *
        labelValue d run299_1.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex true [1, 2, 3, 3, 1, 2] 2
        0 1) line299_1 :=
  pauli_line (M := Host2.products) (P := run299_1.par_0) (T := run299_1.table)
      (ps := run299_1.parts) (i := 1) (j := 2) (e := 4) (FY := run299_1.FY) (FX := run299_1.FX)
      (qs := run299_1.labels) (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) rfl
      run299_1.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run299_1.reg_zero
      run299_1.tested (by decide +kernel) run299_1.entry_1 run299_1.entry_2 run299_1.entry_4
      run299_1.clean_1 run299_1.clean_2 run299_1.labels_tested run299_1.labels_ok [1, 2, 3, 3, 1, 2]
      2 0 1

/-- The line `12*3o312` on the host 2. -/
def line299_2 : List (Word.Point 4) := [.photon 1, .photon 2, .external, .photon 3, .unit, .photon 3, .photon 1, .photon 2]
/-- **The value of this line in the factor `pauli [1, 2, 3, 3, 1, 2] place 2 j 0 k 1`**, from its run. -/
theorem value299_2 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line299_2.map toLinePoint) ++ run299_2.par_0.ls)) : HostLabels) *
        labelValue d run299_2.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex true [1, 2, 3, 3, 1, 2] 2
        0 1) line299_2 :=
  pauli_line (M := Host2.products) (P := run299_2.par_0) (T := run299_2.table)
      (ps := run299_2.parts) (i := 1) (j := 2) (e := 4) (FY := run299_2.FY) (FX := run299_2.FX)
      (qs := run299_2.labels) (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) rfl
      run299_2.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run299_2.reg_zero
      run299_2.tested (by decide +kernel) run299_2.entry_1 run299_2.entry_2 run299_2.entry_4
      run299_2.clean_1 run299_2.clean_2 run299_2.labels_tested run299_2.labels_ok [1, 2, 3, 3, 1, 2]
      2 0 1

/-- The line `12*o3312` on the host 2. -/
def line299_3 : List (Word.Point 4) := [.photon 1, .photon 2, .external, .unit, .photon 3, .photon 3, .photon 1, .photon 2]
/-- **The value of this line in the factor `pauli [1, 2, 3, 3, 1, 2] place 2 j 0 k 1`**, from its run. -/
theorem value299_3 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line299_3.map toLinePoint) ++ run299_3.par_0.ls)) : HostLabels) *
        labelValue d run299_3.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex true [1, 2, 3, 3, 1, 2] 2
        0 1) line299_3 :=
  pauli_line (M := Host2.products) (P := run299_3.par_0) (T := run299_3.table)
      (ps := run299_3.parts) (i := 1) (j := 2) (e := 4) (FY := run299_3.FY) (FX := run299_3.FX)
      (qs := run299_3.labels) (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) rfl
      run299_3.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run299_3.reg_zero
      run299_3.tested (by decide +kernel) run299_3.entry_1 run299_3.entry_2 run299_3.entry_4
      run299_3.clean_1 run299_3.clean_2 run299_3.labels_tested run299_3.labels_ok [1, 2, 3, 3, 1, 2]
      2 0 1

/-- The line `12o*3312` on the host 2. -/
def line300_0 : List (Word.Point 4) := [.photon 1, .photon 2, .unit, .external, .photon 3, .photon 3, .photon 1, .photon 2]
/-- **The value of this line in the factor `pauli [1, 2, 3, 3, 1, 2] place 2 j 1 k 0`**, from its run. -/
theorem value300_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line300_0.map toLinePoint) ++ run300_0.par_0.ls)) : HostLabels) *
        labelValue d run300_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex true [1, 2, 3, 3, 1, 2] 2
        1 0) line300_0 :=
  pauli_line (M := Host2.products) (P := run300_0.par_0) (T := run300_0.table)
      (ps := run300_0.parts) (i := 1) (j := 2) (e := 4) (FY := run300_0.FY) (FX := run300_0.FX)
      (qs := run300_0.labels) (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) rfl
      run300_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run300_0.reg_zero
      run300_0.tested (by decide +kernel) run300_0.entry_1 run300_0.entry_2 run300_0.entry_4
      run300_0.clean_1 run300_0.clean_2 run300_0.labels_tested run300_0.labels_ok [1, 2, 3, 3, 1, 2]
      2 1 0

/-- The line `1o2*3312` on the host 2. -/
def line300_1 : List (Word.Point 4) := [.photon 1, .unit, .photon 2, .external, .photon 3, .photon 3, .photon 1, .photon 2]
/-- **The value of this line in the factor `pauli [1, 2, 3, 3, 1, 2] place 2 j 1 k 0`**, from its run. -/
theorem value300_1 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line300_1.map toLinePoint) ++ run300_1.par_0.ls)) : HostLabels) *
        labelValue d run300_1.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex true [1, 2, 3, 3, 1, 2] 2
        1 0) line300_1 :=
  pauli_line (M := Host2.products) (P := run300_1.par_0) (T := run300_1.table)
      (ps := run300_1.parts) (i := 1) (j := 2) (e := 4) (FY := run300_1.FY) (FX := run300_1.FX)
      (qs := run300_1.labels) (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) rfl
      run300_1.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run300_1.reg_zero
      run300_1.tested (by decide +kernel) run300_1.entry_1 run300_1.entry_2 run300_1.entry_4
      run300_1.clean_1 run300_1.clean_2 run300_1.labels_tested run300_1.labels_ok [1, 2, 3, 3, 1, 2]
      2 1 0

/-- The line `123*312` on the host 2. -/
def line301_0 : List (Word.Point 4) := [.photon 1, .photon 2, .photon 3, .external, .photon 3, .photon 1, .photon 2]
/-- **The value of this line in the factor `pauli [1, 2, 3, 3, 1, 2] place 3 j 0 k 0`**, from its run. -/
theorem value301_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line301_0.map toLinePoint) ++ run301_0.par_0.ls)) : HostLabels) *
        labelValue d run301_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex true [1, 2, 3, 3, 1, 2] 3
        0 0) line301_0 :=
  pauli_line (M := Host2.products) (P := run301_0.par_0) (T := run301_0.table)
      (ps := run301_0.parts) (i := 1) (j := 2) (e := 4) (FY := run301_0.FY) (FX := run301_0.FX)
      (qs := run301_0.labels) (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) rfl
      run301_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run301_0.reg_zero
      run301_0.tested (by decide +kernel) run301_0.entry_1 run301_0.entry_2 run301_0.entry_4
      run301_0.clean_1 run301_0.clean_2 run301_0.labels_tested run301_0.labels_ok [1, 2, 3, 3, 1, 2]
      3 0 0

/-- The line `123*31o2` on the host 2. -/
def line302_0 : List (Word.Point 4) := [.photon 1, .photon 2, .photon 3, .external, .photon 3, .photon 1, .unit, .photon 2]
/-- **The value of this line in the factor `pauli [1, 2, 3, 3, 1, 2] place 3 j 0 k 1`**, from its run. -/
theorem value302_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line302_0.map toLinePoint) ++ run302_0.par_0.ls)) : HostLabels) *
        labelValue d run302_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex true [1, 2, 3, 3, 1, 2] 3
        0 1) line302_0 :=
  pauli_line (M := Host2.products) (P := run302_0.par_0) (T := run302_0.table)
      (ps := run302_0.parts) (i := 1) (j := 2) (e := 4) (FY := run302_0.FY) (FX := run302_0.FX)
      (qs := run302_0.labels) (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) rfl
      run302_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run302_0.reg_zero
      run302_0.tested (by decide +kernel) run302_0.entry_1 run302_0.entry_2 run302_0.entry_4
      run302_0.clean_1 run302_0.clean_2 run302_0.labels_tested run302_0.labels_ok [1, 2, 3, 3, 1, 2]
      3 0 1

/-- The line `123*3o12` on the host 2. -/
def line302_1 : List (Word.Point 4) := [.photon 1, .photon 2, .photon 3, .external, .photon 3, .unit, .photon 1, .photon 2]
/-- **The value of this line in the factor `pauli [1, 2, 3, 3, 1, 2] place 3 j 0 k 1`**, from its run. -/
theorem value302_1 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line302_1.map toLinePoint) ++ run302_1.par_0.ls)) : HostLabels) *
        labelValue d run302_1.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex true [1, 2, 3, 3, 1, 2] 3
        0 1) line302_1 :=
  pauli_line (M := Host2.products) (P := run302_1.par_0) (T := run302_1.table)
      (ps := run302_1.parts) (i := 1) (j := 2) (e := 4) (FY := run302_1.FY) (FX := run302_1.FX)
      (qs := run302_1.labels) (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) rfl
      run302_1.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run302_1.reg_zero
      run302_1.tested (by decide +kernel) run302_1.entry_1 run302_1.entry_2 run302_1.entry_4
      run302_1.clean_1 run302_1.clean_2 run302_1.labels_tested run302_1.labels_ok [1, 2, 3, 3, 1, 2]
      3 0 1

/-- The line `123*o312` on the host 2. -/
def line302_2 : List (Word.Point 4) := [.photon 1, .photon 2, .photon 3, .external, .unit, .photon 3, .photon 1, .photon 2]
/-- **The value of this line in the factor `pauli [1, 2, 3, 3, 1, 2] place 3 j 0 k 1`**, from its run. -/
theorem value302_2 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line302_2.map toLinePoint) ++ run302_2.par_0.ls)) : HostLabels) *
        labelValue d run302_2.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex true [1, 2, 3, 3, 1, 2] 3
        0 1) line302_2 :=
  pauli_line (M := Host2.products) (P := run302_2.par_0) (T := run302_2.table)
      (ps := run302_2.parts) (i := 1) (j := 2) (e := 4) (FY := run302_2.FY) (FX := run302_2.FX)
      (qs := run302_2.labels) (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) rfl
      run302_2.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run302_2.reg_zero
      run302_2.tested (by decide +kernel) run302_2.entry_1 run302_2.entry_2 run302_2.entry_4
      run302_2.clean_1 run302_2.clean_2 run302_2.labels_tested run302_2.labels_ok [1, 2, 3, 3, 1, 2]
      3 0 1

/-- The line `123o*312` on the host 2. -/
def line303_0 : List (Word.Point 4) := [.photon 1, .photon 2, .photon 3, .unit, .external, .photon 3, .photon 1, .photon 2]
/-- **The value of this line in the factor `pauli [1, 2, 3, 3, 1, 2] place 3 j 1 k 0`**, from its run. -/
theorem value303_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line303_0.map toLinePoint) ++ run303_0.par_0.ls)) : HostLabels) *
        labelValue d run303_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex true [1, 2, 3, 3, 1, 2] 3
        1 0) line303_0 :=
  pauli_line (M := Host2.products) (P := run303_0.par_0) (T := run303_0.table)
      (ps := run303_0.parts) (i := 1) (j := 2) (e := 4) (FY := run303_0.FY) (FX := run303_0.FX)
      (qs := run303_0.labels) (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) rfl
      run303_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run303_0.reg_zero
      run303_0.tested (by decide +kernel) run303_0.entry_1 run303_0.entry_2 run303_0.entry_4
      run303_0.clean_1 run303_0.clean_2 run303_0.labels_tested run303_0.labels_ok [1, 2, 3, 3, 1, 2]
      3 1 0

/-- The line `12o3*312` on the host 2. -/
def line303_1 : List (Word.Point 4) := [.photon 1, .photon 2, .unit, .photon 3, .external, .photon 3, .photon 1, .photon 2]
/-- **The value of this line in the factor `pauli [1, 2, 3, 3, 1, 2] place 3 j 1 k 0`**, from its run. -/
theorem value303_1 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line303_1.map toLinePoint) ++ run303_1.par_0.ls)) : HostLabels) *
        labelValue d run303_1.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex true [1, 2, 3, 3, 1, 2] 3
        1 0) line303_1 :=
  pauli_line (M := Host2.products) (P := run303_1.par_0) (T := run303_1.table)
      (ps := run303_1.parts) (i := 1) (j := 2) (e := 4) (FY := run303_1.FY) (FX := run303_1.FX)
      (qs := run303_1.labels) (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) rfl
      run303_1.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run303_1.reg_zero
      run303_1.tested (by decide +kernel) run303_1.entry_1 run303_1.entry_2 run303_1.entry_4
      run303_1.clean_1 run303_1.clean_2 run303_1.labels_tested run303_1.labels_ok [1, 2, 3, 3, 1, 2]
      3 1 0

/-- The line `1o23*312` on the host 2. -/
def line303_2 : List (Word.Point 4) := [.photon 1, .unit, .photon 2, .photon 3, .external, .photon 3, .photon 1, .photon 2]
/-- **The value of this line in the factor `pauli [1, 2, 3, 3, 1, 2] place 3 j 1 k 0`**, from its run. -/
theorem value303_2 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line303_2.map toLinePoint) ++ run303_2.par_0.ls)) : HostLabels) *
        labelValue d run303_2.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex true [1, 2, 3, 3, 1, 2] 3
        1 0) line303_2 :=
  pauli_line (M := Host2.products) (P := run303_2.par_0) (T := run303_2.table)
      (ps := run303_2.parts) (i := 1) (j := 2) (e := 4) (FY := run303_2.FY) (FX := run303_2.FX)
      (qs := run303_2.labels) (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) rfl
      run303_2.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run303_2.reg_zero
      run303_2.tested (by decide +kernel) run303_2.entry_1 run303_2.entry_2 run303_2.entry_4
      run303_2.clean_1 run303_2.clean_2 run303_2.labels_tested run303_2.labels_ok [1, 2, 3, 3, 1, 2]
      3 1 0

/-- The line `1233*12` on the host 2. -/
def line304_0 : List (Word.Point 4) := [.photon 1, .photon 2, .photon 3, .photon 3, .external, .photon 1, .photon 2]
/-- **The value of this line in the factor `pauli [1, 2, 3, 3, 1, 2] place 4 j 0 k 0`**, from its run. -/
theorem value304_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line304_0.map toLinePoint) ++ run304_0.par_0.ls)) : HostLabels) *
        labelValue d run304_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex true [1, 2, 3, 3, 1, 2] 4
        0 0) line304_0 :=
  pauli_line (M := Host2.products) (P := run304_0.par_0) (T := run304_0.table)
      (ps := run304_0.parts) (i := 1) (j := 2) (e := 4) (FY := run304_0.FY) (FX := run304_0.FX)
      (qs := run304_0.labels) (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) rfl
      run304_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run304_0.reg_zero
      run304_0.tested (by decide +kernel) run304_0.entry_1 run304_0.entry_2 run304_0.entry_4
      run304_0.clean_1 run304_0.clean_2 run304_0.labels_tested run304_0.labels_ok [1, 2, 3, 3, 1, 2]
      4 0 0

end QED.FourLoop.GroupV.FactorRuns
