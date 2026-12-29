/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.TraceLabels.HostData
public import QED.FourLoop.GroupV.TraceLabels.FactorLines
public import QED.FourLoop.GroupV.FactorRuns.Runs21

/-!
# Values of the lines of factors from their runs, part 21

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

/-- The line `2*31321` on the host 2. -/
def line325_0 : List (Word.Point 4) := [.photon 2, .external, .photon 3, .photon 1, .photon 3, .photon 2, .photon 1]
/-- **The value of this line in the factor `pauli [2, 3, 1, 3, 2, 1] place 1 j 0 k 0`**, from its run. -/
theorem value325_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line325_0.map toLinePoint) ++ run325_0.par_0.ls)) : HostLabels) *
        labelValue d run325_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex true [2, 3, 1, 3, 2, 1] 1
        0 0) line325_0 :=
  pauli_line (M := Host2.products) (P := run325_0.par_0) (T := run325_0.table)
      (ps := run325_0.parts) (i := 1) (j := 2) (e := 4) (FY := run325_0.FY) (FX := run325_0.FX)
      (qs := run325_0.labels) (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) rfl
      run325_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run325_0.reg_zero
      run325_0.tested (by decide +kernel) run325_0.entry_1 run325_0.entry_2 run325_0.entry_4
      run325_0.clean_1 run325_0.clean_2 run325_0.labels_tested run325_0.labels_ok [2, 3, 1, 3, 2, 1]
      1 0 0

/-- The line `2*3132o1` on the host 2. -/
def line326_0 : List (Word.Point 4) := [.photon 2, .external, .photon 3, .photon 1, .photon 3, .photon 2, .unit, .photon 1]
/-- **The value of this line in the factor `pauli [2, 3, 1, 3, 2, 1] place 1 j 0 k 1`**, from its run. -/
theorem value326_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line326_0.map toLinePoint) ++ run326_0.par_0.ls)) : HostLabels) *
        labelValue d run326_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex true [2, 3, 1, 3, 2, 1] 1
        0 1) line326_0 :=
  pauli_line (M := Host2.products) (P := run326_0.par_0) (T := run326_0.table)
      (ps := run326_0.parts) (i := 1) (j := 2) (e := 4) (FY := run326_0.FY) (FX := run326_0.FX)
      (qs := run326_0.labels) (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) rfl
      run326_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run326_0.reg_zero
      run326_0.tested (by decide +kernel) run326_0.entry_1 run326_0.entry_2 run326_0.entry_4
      run326_0.clean_1 run326_0.clean_2 run326_0.labels_tested run326_0.labels_ok [2, 3, 1, 3, 2, 1]
      1 0 1

/-- The line `2*313o21` on the host 2. -/
def line326_1 : List (Word.Point 4) := [.photon 2, .external, .photon 3, .photon 1, .photon 3, .unit, .photon 2, .photon 1]
/-- **The value of this line in the factor `pauli [2, 3, 1, 3, 2, 1] place 1 j 0 k 1`**, from its run. -/
theorem value326_1 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line326_1.map toLinePoint) ++ run326_1.par_0.ls)) : HostLabels) *
        labelValue d run326_1.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex true [2, 3, 1, 3, 2, 1] 1
        0 1) line326_1 :=
  pauli_line (M := Host2.products) (P := run326_1.par_0) (T := run326_1.table)
      (ps := run326_1.parts) (i := 1) (j := 2) (e := 4) (FY := run326_1.FY) (FX := run326_1.FX)
      (qs := run326_1.labels) (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) rfl
      run326_1.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run326_1.reg_zero
      run326_1.tested (by decide +kernel) run326_1.entry_1 run326_1.entry_2 run326_1.entry_4
      run326_1.clean_1 run326_1.clean_2 run326_1.labels_tested run326_1.labels_ok [2, 3, 1, 3, 2, 1]
      1 0 1

/-- The line `2*31o321` on the host 2. -/
def line326_2 : List (Word.Point 4) := [.photon 2, .external, .photon 3, .photon 1, .unit, .photon 3, .photon 2, .photon 1]
/-- **The value of this line in the factor `pauli [2, 3, 1, 3, 2, 1] place 1 j 0 k 1`**, from its run. -/
theorem value326_2 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line326_2.map toLinePoint) ++ run326_2.par_0.ls)) : HostLabels) *
        labelValue d run326_2.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex true [2, 3, 1, 3, 2, 1] 1
        0 1) line326_2 :=
  pauli_line (M := Host2.products) (P := run326_2.par_0) (T := run326_2.table)
      (ps := run326_2.parts) (i := 1) (j := 2) (e := 4) (FY := run326_2.FY) (FX := run326_2.FX)
      (qs := run326_2.labels) (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) rfl
      run326_2.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run326_2.reg_zero
      run326_2.tested (by decide +kernel) run326_2.entry_1 run326_2.entry_2 run326_2.entry_4
      run326_2.clean_1 run326_2.clean_2 run326_2.labels_tested run326_2.labels_ok [2, 3, 1, 3, 2, 1]
      1 0 1

/-- The line `2*3o1321` on the host 2. -/
def line326_3 : List (Word.Point 4) := [.photon 2, .external, .photon 3, .unit, .photon 1, .photon 3, .photon 2, .photon 1]
/-- **The value of this line in the factor `pauli [2, 3, 1, 3, 2, 1] place 1 j 0 k 1`**, from its run. -/
theorem value326_3 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line326_3.map toLinePoint) ++ run326_3.par_0.ls)) : HostLabels) *
        labelValue d run326_3.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex true [2, 3, 1, 3, 2, 1] 1
        0 1) line326_3 :=
  pauli_line (M := Host2.products) (P := run326_3.par_0) (T := run326_3.table)
      (ps := run326_3.parts) (i := 1) (j := 2) (e := 4) (FY := run326_3.FY) (FX := run326_3.FX)
      (qs := run326_3.labels) (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) rfl
      run326_3.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run326_3.reg_zero
      run326_3.tested (by decide +kernel) run326_3.entry_1 run326_3.entry_2 run326_3.entry_4
      run326_3.clean_1 run326_3.clean_2 run326_3.labels_tested run326_3.labels_ok [2, 3, 1, 3, 2, 1]
      1 0 1

/-- The line `2*o31321` on the host 2. -/
def line326_4 : List (Word.Point 4) := [.photon 2, .external, .unit, .photon 3, .photon 1, .photon 3, .photon 2, .photon 1]
/-- **The value of this line in the factor `pauli [2, 3, 1, 3, 2, 1] place 1 j 0 k 1`**, from its run. -/
theorem value326_4 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line326_4.map toLinePoint) ++ run326_4.par_0.ls)) : HostLabels) *
        labelValue d run326_4.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex true [2, 3, 1, 3, 2, 1] 1
        0 1) line326_4 :=
  pauli_line (M := Host2.products) (P := run326_4.par_0) (T := run326_4.table)
      (ps := run326_4.parts) (i := 1) (j := 2) (e := 4) (FY := run326_4.FY) (FX := run326_4.FX)
      (qs := run326_4.labels) (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) rfl
      run326_4.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run326_4.reg_zero
      run326_4.tested (by decide +kernel) run326_4.entry_1 run326_4.entry_2 run326_4.entry_4
      run326_4.clean_1 run326_4.clean_2 run326_4.labels_tested run326_4.labels_ok [2, 3, 1, 3, 2, 1]
      1 0 1

/-- The line `23*1321` on the host 2. -/
def line328_0 : List (Word.Point 4) := [.photon 2, .photon 3, .external, .photon 1, .photon 3, .photon 2, .photon 1]
/-- **The value of this line in the factor `pauli [2, 3, 1, 3, 2, 1] place 2 j 0 k 0`**, from its run. -/
theorem value328_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line328_0.map toLinePoint) ++ run328_0.par_0.ls)) : HostLabels) *
        labelValue d run328_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex true [2, 3, 1, 3, 2, 1] 2
        0 0) line328_0 :=
  pauli_line (M := Host2.products) (P := run328_0.par_0) (T := run328_0.table)
      (ps := run328_0.parts) (i := 1) (j := 2) (e := 4) (FY := run328_0.FY) (FX := run328_0.FX)
      (qs := run328_0.labels) (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) rfl
      run328_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run328_0.reg_zero
      run328_0.tested (by decide +kernel) run328_0.entry_1 run328_0.entry_2 run328_0.entry_4
      run328_0.clean_1 run328_0.clean_2 run328_0.labels_tested run328_0.labels_ok [2, 3, 1, 3, 2, 1]
      2 0 0

/-- The line `23*132o1` on the host 2. -/
def line329_0 : List (Word.Point 4) := [.photon 2, .photon 3, .external, .photon 1, .photon 3, .photon 2, .unit, .photon 1]
/-- **The value of this line in the factor `pauli [2, 3, 1, 3, 2, 1] place 2 j 0 k 1`**, from its run. -/
theorem value329_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line329_0.map toLinePoint) ++ run329_0.par_0.ls)) : HostLabels) *
        labelValue d run329_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex true [2, 3, 1, 3, 2, 1] 2
        0 1) line329_0 :=
  pauli_line (M := Host2.products) (P := run329_0.par_0) (T := run329_0.table)
      (ps := run329_0.parts) (i := 1) (j := 2) (e := 4) (FY := run329_0.FY) (FX := run329_0.FX)
      (qs := run329_0.labels) (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) rfl
      run329_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run329_0.reg_zero
      run329_0.tested (by decide +kernel) run329_0.entry_1 run329_0.entry_2 run329_0.entry_4
      run329_0.clean_1 run329_0.clean_2 run329_0.labels_tested run329_0.labels_ok [2, 3, 1, 3, 2, 1]
      2 0 1

/-- The line `23*13o21` on the host 2. -/
def line329_1 : List (Word.Point 4) := [.photon 2, .photon 3, .external, .photon 1, .photon 3, .unit, .photon 2, .photon 1]
/-- **The value of this line in the factor `pauli [2, 3, 1, 3, 2, 1] place 2 j 0 k 1`**, from its run. -/
theorem value329_1 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line329_1.map toLinePoint) ++ run329_1.par_0.ls)) : HostLabels) *
        labelValue d run329_1.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex true [2, 3, 1, 3, 2, 1] 2
        0 1) line329_1 :=
  pauli_line (M := Host2.products) (P := run329_1.par_0) (T := run329_1.table)
      (ps := run329_1.parts) (i := 1) (j := 2) (e := 4) (FY := run329_1.FY) (FX := run329_1.FX)
      (qs := run329_1.labels) (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) rfl
      run329_1.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run329_1.reg_zero
      run329_1.tested (by decide +kernel) run329_1.entry_1 run329_1.entry_2 run329_1.entry_4
      run329_1.clean_1 run329_1.clean_2 run329_1.labels_tested run329_1.labels_ok [2, 3, 1, 3, 2, 1]
      2 0 1

/-- The line `23*1o321` on the host 2. -/
def line329_2 : List (Word.Point 4) := [.photon 2, .photon 3, .external, .photon 1, .unit, .photon 3, .photon 2, .photon 1]
/-- **The value of this line in the factor `pauli [2, 3, 1, 3, 2, 1] place 2 j 0 k 1`**, from its run. -/
theorem value329_2 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line329_2.map toLinePoint) ++ run329_2.par_0.ls)) : HostLabels) *
        labelValue d run329_2.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex true [2, 3, 1, 3, 2, 1] 2
        0 1) line329_2 :=
  pauli_line (M := Host2.products) (P := run329_2.par_0) (T := run329_2.table)
      (ps := run329_2.parts) (i := 1) (j := 2) (e := 4) (FY := run329_2.FY) (FX := run329_2.FX)
      (qs := run329_2.labels) (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) rfl
      run329_2.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run329_2.reg_zero
      run329_2.tested (by decide +kernel) run329_2.entry_1 run329_2.entry_2 run329_2.entry_4
      run329_2.clean_1 run329_2.clean_2 run329_2.labels_tested run329_2.labels_ok [2, 3, 1, 3, 2, 1]
      2 0 1

/-- The line `23*o1321` on the host 2. -/
def line329_3 : List (Word.Point 4) := [.photon 2, .photon 3, .external, .unit, .photon 1, .photon 3, .photon 2, .photon 1]
/-- **The value of this line in the factor `pauli [2, 3, 1, 3, 2, 1] place 2 j 0 k 1`**, from its run. -/
theorem value329_3 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line329_3.map toLinePoint) ++ run329_3.par_0.ls)) : HostLabels) *
        labelValue d run329_3.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex true [2, 3, 1, 3, 2, 1] 2
        0 1) line329_3 :=
  pauli_line (M := Host2.products) (P := run329_3.par_0) (T := run329_3.table)
      (ps := run329_3.parts) (i := 1) (j := 2) (e := 4) (FY := run329_3.FY) (FX := run329_3.FX)
      (qs := run329_3.labels) (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) rfl
      run329_3.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run329_3.reg_zero
      run329_3.tested (by decide +kernel) run329_3.entry_1 run329_3.entry_2 run329_3.entry_4
      run329_3.clean_1 run329_3.clean_2 run329_3.labels_tested run329_3.labels_ok [2, 3, 1, 3, 2, 1]
      2 0 1

/-- The line `23o*1321` on the host 2. -/
def line330_0 : List (Word.Point 4) := [.photon 2, .photon 3, .unit, .external, .photon 1, .photon 3, .photon 2, .photon 1]
/-- **The value of this line in the factor `pauli [2, 3, 1, 3, 2, 1] place 2 j 1 k 0`**, from its run. -/
theorem value330_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line330_0.map toLinePoint) ++ run330_0.par_0.ls)) : HostLabels) *
        labelValue d run330_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex true [2, 3, 1, 3, 2, 1] 2
        1 0) line330_0 :=
  pauli_line (M := Host2.products) (P := run330_0.par_0) (T := run330_0.table)
      (ps := run330_0.parts) (i := 1) (j := 2) (e := 4) (FY := run330_0.FY) (FX := run330_0.FX)
      (qs := run330_0.labels) (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) rfl
      run330_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run330_0.reg_zero
      run330_0.tested (by decide +kernel) run330_0.entry_1 run330_0.entry_2 run330_0.entry_4
      run330_0.clean_1 run330_0.clean_2 run330_0.labels_tested run330_0.labels_ok [2, 3, 1, 3, 2, 1]
      2 1 0

/-- The line `2o3*1321` on the host 2. -/
def line330_1 : List (Word.Point 4) := [.photon 2, .unit, .photon 3, .external, .photon 1, .photon 3, .photon 2, .photon 1]
/-- **The value of this line in the factor `pauli [2, 3, 1, 3, 2, 1] place 2 j 1 k 0`**, from its run. -/
theorem value330_1 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line330_1.map toLinePoint) ++ run330_1.par_0.ls)) : HostLabels) *
        labelValue d run330_1.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex true [2, 3, 1, 3, 2, 1] 2
        1 0) line330_1 :=
  pauli_line (M := Host2.products) (P := run330_1.par_0) (T := run330_1.table)
      (ps := run330_1.parts) (i := 1) (j := 2) (e := 4) (FY := run330_1.FY) (FX := run330_1.FX)
      (qs := run330_1.labels) (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) rfl
      run330_1.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run330_1.reg_zero
      run330_1.tested (by decide +kernel) run330_1.entry_1 run330_1.entry_2 run330_1.entry_4
      run330_1.clean_1 run330_1.clean_2 run330_1.labels_tested run330_1.labels_ok [2, 3, 1, 3, 2, 1]
      2 1 0

/-- The line `231*321` on the host 2. -/
def line331_0 : List (Word.Point 4) := [.photon 2, .photon 3, .photon 1, .external, .photon 3, .photon 2, .photon 1]
/-- **The value of this line in the factor `pauli [2, 3, 1, 3, 2, 1] place 3 j 0 k 0`**, from its run. -/
theorem value331_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line331_0.map toLinePoint) ++ run331_0.par_0.ls)) : HostLabels) *
        labelValue d run331_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex true [2, 3, 1, 3, 2, 1] 3
        0 0) line331_0 :=
  pauli_line (M := Host2.products) (P := run331_0.par_0) (T := run331_0.table)
      (ps := run331_0.parts) (i := 1) (j := 2) (e := 4) (FY := run331_0.FY) (FX := run331_0.FX)
      (qs := run331_0.labels) (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) rfl
      run331_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run331_0.reg_zero
      run331_0.tested (by decide +kernel) run331_0.entry_1 run331_0.entry_2 run331_0.entry_4
      run331_0.clean_1 run331_0.clean_2 run331_0.labels_tested run331_0.labels_ok [2, 3, 1, 3, 2, 1]
      3 0 0

end QED.FourLoop.GroupV.FactorRuns
