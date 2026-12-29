/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.TraceLabels.HostData
public import QED.FourLoop.GroupV.TraceLabels.FactorLines
public import QED.FourLoop.GroupV.FactorRuns.Runs06

/-!
# Values of the lines of factors from their runs, part 06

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

/-- The line `1002o*12` on the host 0. -/
def line137_0 : List (Word.Point 4) := [.photon 1, .photon 0, .photon 0, .photon 2, .unit, .external, .photon 1, .photon 2]
/-- **The value of this line in the factor `pauli [1, 0, 0, 2, 1, 2] place 4 j 1 k 0`**, from its run. -/
theorem value137_0 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2]
        (lineNos Host0.num (line137_0.map toLinePoint) ++ run137_0.par_0.ls)) : HostLabels) *
        labelValue d run137_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [1, 0, 0, 2, 1, 2] 4
        1 0) line137_0 :=
  pauli_line (M := Host0.products) (P := run137_0.par_0) (T := run137_0.table)
      (ps := run137_0.parts) (i := 1) (j := 2) (e := 4) (FY := run137_0.FY) (FX := run137_0.FX)
      (qs := run137_0.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run137_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run137_0.reg_zero
      run137_0.tested (by decide +kernel) run137_0.entry_1 run137_0.entry_2 run137_0.entry_4
      run137_0.clean_1 run137_0.clean_2 run137_0.labels_tested run137_0.labels_ok [1, 0, 0, 2, 1, 2]
      4 1 0

/-- The line `100o2*12` on the host 0. -/
def line137_1 : List (Word.Point 4) := [.photon 1, .photon 0, .photon 0, .unit, .photon 2, .external, .photon 1, .photon 2]
/-- **The value of this line in the factor `pauli [1, 0, 0, 2, 1, 2] place 4 j 1 k 0`**, from its run. -/
theorem value137_1 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2]
        (lineNos Host0.num (line137_1.map toLinePoint) ++ run137_1.par_0.ls)) : HostLabels) *
        labelValue d run137_1.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [1, 0, 0, 2, 1, 2] 4
        1 0) line137_1 :=
  pauli_line (M := Host0.products) (P := run137_1.par_0) (T := run137_1.table)
      (ps := run137_1.parts) (i := 1) (j := 2) (e := 4) (FY := run137_1.FY) (FX := run137_1.FX)
      (qs := run137_1.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run137_1.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run137_1.reg_zero
      run137_1.tested (by decide +kernel) run137_1.entry_1 run137_1.entry_2 run137_1.entry_4
      run137_1.clean_1 run137_1.clean_2 run137_1.labels_tested run137_1.labels_ok [1, 0, 0, 2, 1, 2]
      4 1 0

/-- The line `10o02*12` on the host 0. -/
def line137_2 : List (Word.Point 4) := [.photon 1, .photon 0, .unit, .photon 0, .photon 2, .external, .photon 1, .photon 2]
/-- **The value of this line in the factor `pauli [1, 0, 0, 2, 1, 2] place 4 j 1 k 0`**, from its run. -/
theorem value137_2 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2]
        (lineNos Host0.num (line137_2.map toLinePoint) ++ run137_2.par_0.ls)) : HostLabels) *
        labelValue d run137_2.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [1, 0, 0, 2, 1, 2] 4
        1 0) line137_2 :=
  pauli_line (M := Host0.products) (P := run137_2.par_0) (T := run137_2.table)
      (ps := run137_2.parts) (i := 1) (j := 2) (e := 4) (FY := run137_2.FY) (FX := run137_2.FX)
      (qs := run137_2.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run137_2.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run137_2.reg_zero
      run137_2.tested (by decide +kernel) run137_2.entry_1 run137_2.entry_2 run137_2.entry_4
      run137_2.clean_1 run137_2.clean_2 run137_2.labels_tested run137_2.labels_ok [1, 0, 0, 2, 1, 2]
      4 1 0

/-- The line `1o002*12` on the host 0. -/
def line137_3 : List (Word.Point 4) := [.photon 1, .unit, .photon 0, .photon 0, .photon 2, .external, .photon 1, .photon 2]
/-- **The value of this line in the factor `pauli [1, 0, 0, 2, 1, 2] place 4 j 1 k 0`**, from its run. -/
theorem value137_3 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2]
        (lineNos Host0.num (line137_3.map toLinePoint) ++ run137_3.par_0.ls)) : HostLabels) *
        labelValue d run137_3.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [1, 0, 0, 2, 1, 2] 4
        1 0) line137_3 :=
  pauli_line (M := Host0.products) (P := run137_3.par_0) (T := run137_3.table)
      (ps := run137_3.parts) (i := 1) (j := 2) (e := 4) (FY := run137_3.FY) (FX := run137_3.FX)
      (qs := run137_3.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run137_3.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run137_3.reg_zero
      run137_3.tested (by decide +kernel) run137_3.entry_1 run137_3.entry_2 run137_3.entry_4
      run137_3.clean_1 run137_3.clean_2 run137_3.labels_tested run137_3.labels_ok [1, 0, 0, 2, 1, 2]
      4 1 0

/-- The line `10021o*2` on the host 0. -/
def line139_0 : List (Word.Point 4) := [.photon 1, .photon 0, .photon 0, .photon 2, .photon 1, .unit, .external, .photon 2]
/-- **The value of this line in the factor `pauli [1, 0, 0, 2, 1, 2] place 5 j 1 k 0`**, from its run. -/
theorem value139_0 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2]
        (lineNos Host0.num (line139_0.map toLinePoint) ++ run139_0.par_0.ls)) : HostLabels) *
        labelValue d run139_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [1, 0, 0, 2, 1, 2] 5
        1 0) line139_0 :=
  pauli_line (M := Host0.products) (P := run139_0.par_0) (T := run139_0.table)
      (ps := run139_0.parts) (i := 1) (j := 2) (e := 4) (FY := run139_0.FY) (FX := run139_0.FX)
      (qs := run139_0.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run139_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run139_0.reg_zero
      run139_0.tested (by decide +kernel) run139_0.entry_1 run139_0.entry_2 run139_0.entry_4
      run139_0.clean_1 run139_0.clean_2 run139_0.labels_tested run139_0.labels_ok [1, 0, 0, 2, 1, 2]
      5 1 0

/-- The line `1002o1*2` on the host 0. -/
def line139_1 : List (Word.Point 4) := [.photon 1, .photon 0, .photon 0, .photon 2, .unit, .photon 1, .external, .photon 2]
/-- **The value of this line in the factor `pauli [1, 0, 0, 2, 1, 2] place 5 j 1 k 0`**, from its run. -/
theorem value139_1 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2]
        (lineNos Host0.num (line139_1.map toLinePoint) ++ run139_1.par_0.ls)) : HostLabels) *
        labelValue d run139_1.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [1, 0, 0, 2, 1, 2] 5
        1 0) line139_1 :=
  pauli_line (M := Host0.products) (P := run139_1.par_0) (T := run139_1.table)
      (ps := run139_1.parts) (i := 1) (j := 2) (e := 4) (FY := run139_1.FY) (FX := run139_1.FX)
      (qs := run139_1.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run139_1.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run139_1.reg_zero
      run139_1.tested (by decide +kernel) run139_1.entry_1 run139_1.entry_2 run139_1.entry_4
      run139_1.clean_1 run139_1.clean_2 run139_1.labels_tested run139_1.labels_ok [1, 0, 0, 2, 1, 2]
      5 1 0

/-- The line `100o21*2` on the host 0. -/
def line139_2 : List (Word.Point 4) := [.photon 1, .photon 0, .photon 0, .unit, .photon 2, .photon 1, .external, .photon 2]
/-- **The value of this line in the factor `pauli [1, 0, 0, 2, 1, 2] place 5 j 1 k 0`**, from its run. -/
theorem value139_2 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2]
        (lineNos Host0.num (line139_2.map toLinePoint) ++ run139_2.par_0.ls)) : HostLabels) *
        labelValue d run139_2.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [1, 0, 0, 2, 1, 2] 5
        1 0) line139_2 :=
  pauli_line (M := Host0.products) (P := run139_2.par_0) (T := run139_2.table)
      (ps := run139_2.parts) (i := 1) (j := 2) (e := 4) (FY := run139_2.FY) (FX := run139_2.FX)
      (qs := run139_2.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run139_2.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run139_2.reg_zero
      run139_2.tested (by decide +kernel) run139_2.entry_1 run139_2.entry_2 run139_2.entry_4
      run139_2.clean_1 run139_2.clean_2 run139_2.labels_tested run139_2.labels_ok [1, 0, 0, 2, 1, 2]
      5 1 0

/-- The line `10o021*2` on the host 0. -/
def line139_3 : List (Word.Point 4) := [.photon 1, .photon 0, .unit, .photon 0, .photon 2, .photon 1, .external, .photon 2]
/-- **The value of this line in the factor `pauli [1, 0, 0, 2, 1, 2] place 5 j 1 k 0`**, from its run. -/
theorem value139_3 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2]
        (lineNos Host0.num (line139_3.map toLinePoint) ++ run139_3.par_0.ls)) : HostLabels) *
        labelValue d run139_3.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [1, 0, 0, 2, 1, 2] 5
        1 0) line139_3 :=
  pauli_line (M := Host0.products) (P := run139_3.par_0) (T := run139_3.table)
      (ps := run139_3.parts) (i := 1) (j := 2) (e := 4) (FY := run139_3.FY) (FX := run139_3.FX)
      (qs := run139_3.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run139_3.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run139_3.reg_zero
      run139_3.tested (by decide +kernel) run139_3.entry_1 run139_3.entry_2 run139_3.entry_4
      run139_3.clean_1 run139_3.clean_2 run139_3.labels_tested run139_3.labels_ok [1, 0, 0, 2, 1, 2]
      5 1 0

/-- The line `1o0021*2` on the host 0. -/
def line139_4 : List (Word.Point 4) := [.photon 1, .unit, .photon 0, .photon 0, .photon 2, .photon 1, .external, .photon 2]
/-- **The value of this line in the factor `pauli [1, 0, 0, 2, 1, 2] place 5 j 1 k 0`**, from its run. -/
theorem value139_4 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2]
        (lineNos Host0.num (line139_4.map toLinePoint) ++ run139_4.par_0.ls)) : HostLabels) *
        labelValue d run139_4.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [1, 0, 0, 2, 1, 2] 5
        1 0) line139_4 :=
  pauli_line (M := Host0.products) (P := run139_4.par_0) (T := run139_4.table)
      (ps := run139_4.parts) (i := 1) (j := 2) (e := 4) (FY := run139_4.FY) (FX := run139_4.FX)
      (qs := run139_4.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run139_4.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run139_4.reg_zero
      run139_4.tested (by decide +kernel) run139_4.entry_1 run139_4.entry_2 run139_4.entry_4
      run139_4.clean_1 run139_4.clean_2 run139_4.labels_tested run139_4.labels_ok [1, 0, 0, 2, 1, 2]
      5 1 0

/-- The line `1*0022o1` on the host 0. -/
def line140_0 : List (Word.Point 4) := [.photon 1, .external, .photon 0, .photon 0, .photon 2, .photon 2, .unit, .photon 1]
/-- **The value of this line in the factor `pauli [1, 0, 0, 2, 2, 1] place 1 j 0 k 1`**, from its run. -/
theorem value140_0 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2]
        (lineNos Host0.num (line140_0.map toLinePoint) ++ run140_0.par_0.ls)) : HostLabels) *
        labelValue d run140_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [1, 0, 0, 2, 2, 1] 1
        0 1) line140_0 :=
  pauli_line (M := Host0.products) (P := run140_0.par_0) (T := run140_0.table)
      (ps := run140_0.parts) (i := 1) (j := 2) (e := 4) (FY := run140_0.FY) (FX := run140_0.FX)
      (qs := run140_0.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run140_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run140_0.reg_zero
      run140_0.tested (by decide +kernel) run140_0.entry_1 run140_0.entry_2 run140_0.entry_4
      run140_0.clean_1 run140_0.clean_2 run140_0.labels_tested run140_0.labels_ok [1, 0, 0, 2, 2, 1]
      1 0 1

/-- The line `1*002o21` on the host 0. -/
def line140_1 : List (Word.Point 4) := [.photon 1, .external, .photon 0, .photon 0, .photon 2, .unit, .photon 2, .photon 1]
/-- **The value of this line in the factor `pauli [1, 0, 0, 2, 2, 1] place 1 j 0 k 1`**, from its run. -/
theorem value140_1 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2]
        (lineNos Host0.num (line140_1.map toLinePoint) ++ run140_1.par_0.ls)) : HostLabels) *
        labelValue d run140_1.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [1, 0, 0, 2, 2, 1] 1
        0 1) line140_1 :=
  pauli_line (M := Host0.products) (P := run140_1.par_0) (T := run140_1.table)
      (ps := run140_1.parts) (i := 1) (j := 2) (e := 4) (FY := run140_1.FY) (FX := run140_1.FX)
      (qs := run140_1.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run140_1.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run140_1.reg_zero
      run140_1.tested (by decide +kernel) run140_1.entry_1 run140_1.entry_2 run140_1.entry_4
      run140_1.clean_1 run140_1.clean_2 run140_1.labels_tested run140_1.labels_ok [1, 0, 0, 2, 2, 1]
      1 0 1

/-- The line `1*00o221` on the host 0. -/
def line140_2 : List (Word.Point 4) := [.photon 1, .external, .photon 0, .photon 0, .unit, .photon 2, .photon 2, .photon 1]
/-- **The value of this line in the factor `pauli [1, 0, 0, 2, 2, 1] place 1 j 0 k 1`**, from its run. -/
theorem value140_2 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2]
        (lineNos Host0.num (line140_2.map toLinePoint) ++ run140_2.par_0.ls)) : HostLabels) *
        labelValue d run140_2.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [1, 0, 0, 2, 2, 1] 1
        0 1) line140_2 :=
  pauli_line (M := Host0.products) (P := run140_2.par_0) (T := run140_2.table)
      (ps := run140_2.parts) (i := 1) (j := 2) (e := 4) (FY := run140_2.FY) (FX := run140_2.FX)
      (qs := run140_2.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run140_2.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run140_2.reg_zero
      run140_2.tested (by decide +kernel) run140_2.entry_1 run140_2.entry_2 run140_2.entry_4
      run140_2.clean_1 run140_2.clean_2 run140_2.labels_tested run140_2.labels_ok [1, 0, 0, 2, 2, 1]
      1 0 1

/-- The line `1*0o0221` on the host 0. -/
def line140_3 : List (Word.Point 4) := [.photon 1, .external, .photon 0, .unit, .photon 0, .photon 2, .photon 2, .photon 1]
/-- **The value of this line in the factor `pauli [1, 0, 0, 2, 2, 1] place 1 j 0 k 1`**, from its run. -/
theorem value140_3 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2]
        (lineNos Host0.num (line140_3.map toLinePoint) ++ run140_3.par_0.ls)) : HostLabels) *
        labelValue d run140_3.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [1, 0, 0, 2, 2, 1] 1
        0 1) line140_3 :=
  pauli_line (M := Host0.products) (P := run140_3.par_0) (T := run140_3.table)
      (ps := run140_3.parts) (i := 1) (j := 2) (e := 4) (FY := run140_3.FY) (FX := run140_3.FX)
      (qs := run140_3.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run140_3.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run140_3.reg_zero
      run140_3.tested (by decide +kernel) run140_3.entry_1 run140_3.entry_2 run140_3.entry_4
      run140_3.clean_1 run140_3.clean_2 run140_3.labels_tested run140_3.labels_ok [1, 0, 0, 2, 2, 1]
      1 0 1

/-- The line `1*o00221` on the host 0. -/
def line140_4 : List (Word.Point 4) := [.photon 1, .external, .unit, .photon 0, .photon 0, .photon 2, .photon 2, .photon 1]
/-- **The value of this line in the factor `pauli [1, 0, 0, 2, 2, 1] place 1 j 0 k 1`**, from its run. -/
theorem value140_4 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2]
        (lineNos Host0.num (line140_4.map toLinePoint) ++ run140_4.par_0.ls)) : HostLabels) *
        labelValue d run140_4.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [1, 0, 0, 2, 2, 1] 1
        0 1) line140_4 :=
  pauli_line (M := Host0.products) (P := run140_4.par_0) (T := run140_4.table)
      (ps := run140_4.parts) (i := 1) (j := 2) (e := 4) (FY := run140_4.FY) (FX := run140_4.FX)
      (qs := run140_4.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run140_4.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run140_4.reg_zero
      run140_4.tested (by decide +kernel) run140_4.entry_1 run140_4.entry_2 run140_4.entry_4
      run140_4.clean_1 run140_4.clean_2 run140_4.labels_tested run140_4.labels_ok [1, 0, 0, 2, 2, 1]
      1 0 1

end QED.FourLoop.GroupV.FactorRuns
