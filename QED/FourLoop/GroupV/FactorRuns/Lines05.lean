/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.TraceLabels.HostData
public import QED.FourLoop.GroupV.TraceLabels.FactorLines
public import QED.FourLoop.GroupV.FactorRuns.Runs05

/-!
# Values of the lines of factors from their runs, part 05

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

/-- The line `1*0021o2` on the host 0. -/
def line130_0 : List (Word.Point 4) := [.photon 1, .external, .photon 0, .photon 0, .photon 2, .photon 1, .unit, .photon 2]
/-- **The value of this line in the factor `pauli [1, 0, 0, 2, 1, 2] place 1 j 0 k 1`**, from its run. -/
theorem value130_0 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2]
        (lineNos Host0.num (line130_0.map toLinePoint) ++ run130_0.par_0.ls)) : HostLabels) *
        labelValue d run130_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [1, 0, 0, 2, 1, 2] 1
        0 1) line130_0 :=
  pauli_line (M := Host0.products) (P := run130_0.par_0) (T := run130_0.table)
      (ps := run130_0.parts) (i := 1) (j := 2) (e := 4) (FY := run130_0.FY) (FX := run130_0.FX)
      (qs := run130_0.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run130_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run130_0.reg_zero
      run130_0.tested (by decide +kernel) run130_0.entry_1 run130_0.entry_2 run130_0.entry_4
      run130_0.clean_1 run130_0.clean_2 run130_0.labels_tested run130_0.labels_ok [1, 0, 0, 2, 1, 2]
      1 0 1

/-- The line `1*002o12` on the host 0. -/
def line130_1 : List (Word.Point 4) := [.photon 1, .external, .photon 0, .photon 0, .photon 2, .unit, .photon 1, .photon 2]
/-- **The value of this line in the factor `pauli [1, 0, 0, 2, 1, 2] place 1 j 0 k 1`**, from its run. -/
theorem value130_1 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2]
        (lineNos Host0.num (line130_1.map toLinePoint) ++ run130_1.par_0.ls)) : HostLabels) *
        labelValue d run130_1.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [1, 0, 0, 2, 1, 2] 1
        0 1) line130_1 :=
  pauli_line (M := Host0.products) (P := run130_1.par_0) (T := run130_1.table)
      (ps := run130_1.parts) (i := 1) (j := 2) (e := 4) (FY := run130_1.FY) (FX := run130_1.FX)
      (qs := run130_1.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run130_1.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run130_1.reg_zero
      run130_1.tested (by decide +kernel) run130_1.entry_1 run130_1.entry_2 run130_1.entry_4
      run130_1.clean_1 run130_1.clean_2 run130_1.labels_tested run130_1.labels_ok [1, 0, 0, 2, 1, 2]
      1 0 1

/-- The line `1*00o212` on the host 0. -/
def line130_2 : List (Word.Point 4) := [.photon 1, .external, .photon 0, .photon 0, .unit, .photon 2, .photon 1, .photon 2]
/-- **The value of this line in the factor `pauli [1, 0, 0, 2, 1, 2] place 1 j 0 k 1`**, from its run. -/
theorem value130_2 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2]
        (lineNos Host0.num (line130_2.map toLinePoint) ++ run130_2.par_0.ls)) : HostLabels) *
        labelValue d run130_2.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [1, 0, 0, 2, 1, 2] 1
        0 1) line130_2 :=
  pauli_line (M := Host0.products) (P := run130_2.par_0) (T := run130_2.table)
      (ps := run130_2.parts) (i := 1) (j := 2) (e := 4) (FY := run130_2.FY) (FX := run130_2.FX)
      (qs := run130_2.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run130_2.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run130_2.reg_zero
      run130_2.tested (by decide +kernel) run130_2.entry_1 run130_2.entry_2 run130_2.entry_4
      run130_2.clean_1 run130_2.clean_2 run130_2.labels_tested run130_2.labels_ok [1, 0, 0, 2, 1, 2]
      1 0 1

/-- The line `1*0o0212` on the host 0. -/
def line130_3 : List (Word.Point 4) := [.photon 1, .external, .photon 0, .unit, .photon 0, .photon 2, .photon 1, .photon 2]
/-- **The value of this line in the factor `pauli [1, 0, 0, 2, 1, 2] place 1 j 0 k 1`**, from its run. -/
theorem value130_3 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2]
        (lineNos Host0.num (line130_3.map toLinePoint) ++ run130_3.par_0.ls)) : HostLabels) *
        labelValue d run130_3.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [1, 0, 0, 2, 1, 2] 1
        0 1) line130_3 :=
  pauli_line (M := Host0.products) (P := run130_3.par_0) (T := run130_3.table)
      (ps := run130_3.parts) (i := 1) (j := 2) (e := 4) (FY := run130_3.FY) (FX := run130_3.FX)
      (qs := run130_3.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run130_3.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run130_3.reg_zero
      run130_3.tested (by decide +kernel) run130_3.entry_1 run130_3.entry_2 run130_3.entry_4
      run130_3.clean_1 run130_3.clean_2 run130_3.labels_tested run130_3.labels_ok [1, 0, 0, 2, 1, 2]
      1 0 1

/-- The line `1*o00212` on the host 0. -/
def line130_4 : List (Word.Point 4) := [.photon 1, .external, .unit, .photon 0, .photon 0, .photon 2, .photon 1, .photon 2]
/-- **The value of this line in the factor `pauli [1, 0, 0, 2, 1, 2] place 1 j 0 k 1`**, from its run. -/
theorem value130_4 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2]
        (lineNos Host0.num (line130_4.map toLinePoint) ++ run130_4.par_0.ls)) : HostLabels) *
        labelValue d run130_4.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [1, 0, 0, 2, 1, 2] 1
        0 1) line130_4 :=
  pauli_line (M := Host0.products) (P := run130_4.par_0) (T := run130_4.table)
      (ps := run130_4.parts) (i := 1) (j := 2) (e := 4) (FY := run130_4.FY) (FX := run130_4.FX)
      (qs := run130_4.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run130_4.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run130_4.reg_zero
      run130_4.tested (by decide +kernel) run130_4.entry_1 run130_4.entry_2 run130_4.entry_4
      run130_4.clean_1 run130_4.clean_2 run130_4.labels_tested run130_4.labels_ok [1, 0, 0, 2, 1, 2]
      1 0 1

/-- The line `10*021o2` on the host 0. -/
def line132_0 : List (Word.Point 4) := [.photon 1, .photon 0, .external, .photon 0, .photon 2, .photon 1, .unit, .photon 2]
/-- **The value of this line in the factor `pauli [1, 0, 0, 2, 1, 2] place 2 j 0 k 1`**, from its run. -/
theorem value132_0 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2]
        (lineNos Host0.num (line132_0.map toLinePoint) ++ run132_0.par_0.ls)) : HostLabels) *
        labelValue d run132_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [1, 0, 0, 2, 1, 2] 2
        0 1) line132_0 :=
  pauli_line (M := Host0.products) (P := run132_0.par_0) (T := run132_0.table)
      (ps := run132_0.parts) (i := 1) (j := 2) (e := 4) (FY := run132_0.FY) (FX := run132_0.FX)
      (qs := run132_0.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run132_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run132_0.reg_zero
      run132_0.tested (by decide +kernel) run132_0.entry_1 run132_0.entry_2 run132_0.entry_4
      run132_0.clean_1 run132_0.clean_2 run132_0.labels_tested run132_0.labels_ok [1, 0, 0, 2, 1, 2]
      2 0 1

/-- The line `10*02o12` on the host 0. -/
def line132_1 : List (Word.Point 4) := [.photon 1, .photon 0, .external, .photon 0, .photon 2, .unit, .photon 1, .photon 2]
/-- **The value of this line in the factor `pauli [1, 0, 0, 2, 1, 2] place 2 j 0 k 1`**, from its run. -/
theorem value132_1 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2]
        (lineNos Host0.num (line132_1.map toLinePoint) ++ run132_1.par_0.ls)) : HostLabels) *
        labelValue d run132_1.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [1, 0, 0, 2, 1, 2] 2
        0 1) line132_1 :=
  pauli_line (M := Host0.products) (P := run132_1.par_0) (T := run132_1.table)
      (ps := run132_1.parts) (i := 1) (j := 2) (e := 4) (FY := run132_1.FY) (FX := run132_1.FX)
      (qs := run132_1.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run132_1.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run132_1.reg_zero
      run132_1.tested (by decide +kernel) run132_1.entry_1 run132_1.entry_2 run132_1.entry_4
      run132_1.clean_1 run132_1.clean_2 run132_1.labels_tested run132_1.labels_ok [1, 0, 0, 2, 1, 2]
      2 0 1

/-- The line `10*0o212` on the host 0. -/
def line132_2 : List (Word.Point 4) := [.photon 1, .photon 0, .external, .photon 0, .unit, .photon 2, .photon 1, .photon 2]
/-- **The value of this line in the factor `pauli [1, 0, 0, 2, 1, 2] place 2 j 0 k 1`**, from its run. -/
theorem value132_2 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2]
        (lineNos Host0.num (line132_2.map toLinePoint) ++ run132_2.par_0.ls)) : HostLabels) *
        labelValue d run132_2.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [1, 0, 0, 2, 1, 2] 2
        0 1) line132_2 :=
  pauli_line (M := Host0.products) (P := run132_2.par_0) (T := run132_2.table)
      (ps := run132_2.parts) (i := 1) (j := 2) (e := 4) (FY := run132_2.FY) (FX := run132_2.FX)
      (qs := run132_2.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run132_2.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run132_2.reg_zero
      run132_2.tested (by decide +kernel) run132_2.entry_1 run132_2.entry_2 run132_2.entry_4
      run132_2.clean_1 run132_2.clean_2 run132_2.labels_tested run132_2.labels_ok [1, 0, 0, 2, 1, 2]
      2 0 1

/-- The line `10*o0212` on the host 0. -/
def line132_3 : List (Word.Point 4) := [.photon 1, .photon 0, .external, .unit, .photon 0, .photon 2, .photon 1, .photon 2]
/-- **The value of this line in the factor `pauli [1, 0, 0, 2, 1, 2] place 2 j 0 k 1`**, from its run. -/
theorem value132_3 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2]
        (lineNos Host0.num (line132_3.map toLinePoint) ++ run132_3.par_0.ls)) : HostLabels) *
        labelValue d run132_3.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [1, 0, 0, 2, 1, 2] 2
        0 1) line132_3 :=
  pauli_line (M := Host0.products) (P := run132_3.par_0) (T := run132_3.table)
      (ps := run132_3.parts) (i := 1) (j := 2) (e := 4) (FY := run132_3.FY) (FX := run132_3.FX)
      (qs := run132_3.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run132_3.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run132_3.reg_zero
      run132_3.tested (by decide +kernel) run132_3.entry_1 run132_3.entry_2 run132_3.entry_4
      run132_3.clean_1 run132_3.clean_2 run132_3.labels_tested run132_3.labels_ok [1, 0, 0, 2, 1, 2]
      2 0 1

/-- The line `10o*0212` on the host 0. -/
def line133_0 : List (Word.Point 4) := [.photon 1, .photon 0, .unit, .external, .photon 0, .photon 2, .photon 1, .photon 2]
/-- **The value of this line in the factor `pauli [1, 0, 0, 2, 1, 2] place 2 j 1 k 0`**, from its run. -/
theorem value133_0 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2]
        (lineNos Host0.num (line133_0.map toLinePoint) ++ run133_0.par_0.ls)) : HostLabels) *
        labelValue d run133_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [1, 0, 0, 2, 1, 2] 2
        1 0) line133_0 :=
  pauli_line (M := Host0.products) (P := run133_0.par_0) (T := run133_0.table)
      (ps := run133_0.parts) (i := 1) (j := 2) (e := 4) (FY := run133_0.FY) (FX := run133_0.FX)
      (qs := run133_0.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run133_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run133_0.reg_zero
      run133_0.tested (by decide +kernel) run133_0.entry_1 run133_0.entry_2 run133_0.entry_4
      run133_0.clean_1 run133_0.clean_2 run133_0.labels_tested run133_0.labels_ok [1, 0, 0, 2, 1, 2]
      2 1 0

/-- The line `1o0*0212` on the host 0. -/
def line133_1 : List (Word.Point 4) := [.photon 1, .unit, .photon 0, .external, .photon 0, .photon 2, .photon 1, .photon 2]
/-- **The value of this line in the factor `pauli [1, 0, 0, 2, 1, 2] place 2 j 1 k 0`**, from its run. -/
theorem value133_1 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2]
        (lineNos Host0.num (line133_1.map toLinePoint) ++ run133_1.par_0.ls)) : HostLabels) *
        labelValue d run133_1.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [1, 0, 0, 2, 1, 2] 2
        1 0) line133_1 :=
  pauli_line (M := Host0.products) (P := run133_1.par_0) (T := run133_1.table)
      (ps := run133_1.parts) (i := 1) (j := 2) (e := 4) (FY := run133_1.FY) (FX := run133_1.FX)
      (qs := run133_1.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run133_1.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run133_1.reg_zero
      run133_1.tested (by decide +kernel) run133_1.entry_1 run133_1.entry_2 run133_1.entry_4
      run133_1.clean_1 run133_1.clean_2 run133_1.labels_tested run133_1.labels_ok [1, 0, 0, 2, 1, 2]
      2 1 0

/-- The line `1002*1o2` on the host 0. -/
def line136_0 : List (Word.Point 4) := [.photon 1, .photon 0, .photon 0, .photon 2, .external, .photon 1, .unit, .photon 2]
/-- **The value of this line in the factor `pauli [1, 0, 0, 2, 1, 2] place 4 j 0 k 1`**, from its run. -/
theorem value136_0 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2]
        (lineNos Host0.num (line136_0.map toLinePoint) ++ run136_0.par_0.ls)) : HostLabels) *
        labelValue d run136_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [1, 0, 0, 2, 1, 2] 4
        0 1) line136_0 :=
  pauli_line (M := Host0.products) (P := run136_0.par_0) (T := run136_0.table)
      (ps := run136_0.parts) (i := 1) (j := 2) (e := 4) (FY := run136_0.FY) (FX := run136_0.FX)
      (qs := run136_0.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run136_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run136_0.reg_zero
      run136_0.tested (by decide +kernel) run136_0.entry_1 run136_0.entry_2 run136_0.entry_4
      run136_0.clean_1 run136_0.clean_2 run136_0.labels_tested run136_0.labels_ok [1, 0, 0, 2, 1, 2]
      4 0 1

/-- The line `1002*o12` on the host 0. -/
def line136_1 : List (Word.Point 4) := [.photon 1, .photon 0, .photon 0, .photon 2, .external, .unit, .photon 1, .photon 2]
/-- **The value of this line in the factor `pauli [1, 0, 0, 2, 1, 2] place 4 j 0 k 1`**, from its run. -/
theorem value136_1 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2]
        (lineNos Host0.num (line136_1.map toLinePoint) ++ run136_1.par_0.ls)) : HostLabels) *
        labelValue d run136_1.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [1, 0, 0, 2, 1, 2] 4
        0 1) line136_1 :=
  pauli_line (M := Host0.products) (P := run136_1.par_0) (T := run136_1.table)
      (ps := run136_1.parts) (i := 1) (j := 2) (e := 4) (FY := run136_1.FY) (FX := run136_1.FX)
      (qs := run136_1.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run136_1.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run136_1.reg_zero
      run136_1.tested (by decide +kernel) run136_1.entry_1 run136_1.entry_2 run136_1.entry_4
      run136_1.clean_1 run136_1.clean_2 run136_1.labels_tested run136_1.labels_ok [1, 0, 0, 2, 1, 2]
      4 0 1

end QED.FourLoop.GroupV.FactorRuns
