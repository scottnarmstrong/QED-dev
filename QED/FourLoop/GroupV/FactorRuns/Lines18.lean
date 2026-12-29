/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.TraceLabels.HostData
public import QED.FourLoop.GroupV.TraceLabels.FactorLines
public import QED.FourLoop.GroupV.FactorRuns.Runs18

/-!
# Values of the lines of factors from their runs, part 18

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

/-- The line `1233*1o2` on the host 2. -/
def line305_0 : List (Word.Point 4) := [.photon 1, .photon 2, .photon 3, .photon 3, .external, .photon 1, .unit, .photon 2]
/-- **The value of this line in the factor `pauli [1, 2, 3, 3, 1, 2] place 4 j 0 k 1`**, from its run. -/
theorem value305_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line305_0.map toLinePoint) ++ run305_0.par_0.ls)) : HostLabels) *
        labelValue d run305_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex true [1, 2, 3, 3, 1, 2] 4
        0 1) line305_0 :=
  pauli_line (M := Host2.products) (P := run305_0.par_0) (T := run305_0.table)
      (ps := run305_0.parts) (i := 1) (j := 2) (e := 4) (FY := run305_0.FY) (FX := run305_0.FX)
      (qs := run305_0.labels) (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) rfl
      run305_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run305_0.reg_zero
      run305_0.tested (by decide +kernel) run305_0.entry_1 run305_0.entry_2 run305_0.entry_4
      run305_0.clean_1 run305_0.clean_2 run305_0.labels_tested run305_0.labels_ok [1, 2, 3, 3, 1, 2]
      4 0 1

/-- The line `1233*o12` on the host 2. -/
def line305_1 : List (Word.Point 4) := [.photon 1, .photon 2, .photon 3, .photon 3, .external, .unit, .photon 1, .photon 2]
/-- **The value of this line in the factor `pauli [1, 2, 3, 3, 1, 2] place 4 j 0 k 1`**, from its run. -/
theorem value305_1 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line305_1.map toLinePoint) ++ run305_1.par_0.ls)) : HostLabels) *
        labelValue d run305_1.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex true [1, 2, 3, 3, 1, 2] 4
        0 1) line305_1 :=
  pauli_line (M := Host2.products) (P := run305_1.par_0) (T := run305_1.table)
      (ps := run305_1.parts) (i := 1) (j := 2) (e := 4) (FY := run305_1.FY) (FX := run305_1.FX)
      (qs := run305_1.labels) (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) rfl
      run305_1.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run305_1.reg_zero
      run305_1.tested (by decide +kernel) run305_1.entry_1 run305_1.entry_2 run305_1.entry_4
      run305_1.clean_1 run305_1.clean_2 run305_1.labels_tested run305_1.labels_ok [1, 2, 3, 3, 1, 2]
      4 0 1

/-- The line `1233o*12` on the host 2. -/
def line306_0 : List (Word.Point 4) := [.photon 1, .photon 2, .photon 3, .photon 3, .unit, .external, .photon 1, .photon 2]
/-- **The value of this line in the factor `pauli [1, 2, 3, 3, 1, 2] place 4 j 1 k 0`**, from its run. -/
theorem value306_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line306_0.map toLinePoint) ++ run306_0.par_0.ls)) : HostLabels) *
        labelValue d run306_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex true [1, 2, 3, 3, 1, 2] 4
        1 0) line306_0 :=
  pauli_line (M := Host2.products) (P := run306_0.par_0) (T := run306_0.table)
      (ps := run306_0.parts) (i := 1) (j := 2) (e := 4) (FY := run306_0.FY) (FX := run306_0.FX)
      (qs := run306_0.labels) (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) rfl
      run306_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run306_0.reg_zero
      run306_0.tested (by decide +kernel) run306_0.entry_1 run306_0.entry_2 run306_0.entry_4
      run306_0.clean_1 run306_0.clean_2 run306_0.labels_tested run306_0.labels_ok [1, 2, 3, 3, 1, 2]
      4 1 0

/-- The line `123o3*12` on the host 2. -/
def line306_1 : List (Word.Point 4) := [.photon 1, .photon 2, .photon 3, .unit, .photon 3, .external, .photon 1, .photon 2]
/-- **The value of this line in the factor `pauli [1, 2, 3, 3, 1, 2] place 4 j 1 k 0`**, from its run. -/
theorem value306_1 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line306_1.map toLinePoint) ++ run306_1.par_0.ls)) : HostLabels) *
        labelValue d run306_1.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex true [1, 2, 3, 3, 1, 2] 4
        1 0) line306_1 :=
  pauli_line (M := Host2.products) (P := run306_1.par_0) (T := run306_1.table)
      (ps := run306_1.parts) (i := 1) (j := 2) (e := 4) (FY := run306_1.FY) (FX := run306_1.FX)
      (qs := run306_1.labels) (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) rfl
      run306_1.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run306_1.reg_zero
      run306_1.tested (by decide +kernel) run306_1.entry_1 run306_1.entry_2 run306_1.entry_4
      run306_1.clean_1 run306_1.clean_2 run306_1.labels_tested run306_1.labels_ok [1, 2, 3, 3, 1, 2]
      4 1 0

/-- The line `12o33*12` on the host 2. -/
def line306_2 : List (Word.Point 4) := [.photon 1, .photon 2, .unit, .photon 3, .photon 3, .external, .photon 1, .photon 2]
/-- **The value of this line in the factor `pauli [1, 2, 3, 3, 1, 2] place 4 j 1 k 0`**, from its run. -/
theorem value306_2 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line306_2.map toLinePoint) ++ run306_2.par_0.ls)) : HostLabels) *
        labelValue d run306_2.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex true [1, 2, 3, 3, 1, 2] 4
        1 0) line306_2 :=
  pauli_line (M := Host2.products) (P := run306_2.par_0) (T := run306_2.table)
      (ps := run306_2.parts) (i := 1) (j := 2) (e := 4) (FY := run306_2.FY) (FX := run306_2.FX)
      (qs := run306_2.labels) (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) rfl
      run306_2.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run306_2.reg_zero
      run306_2.tested (by decide +kernel) run306_2.entry_1 run306_2.entry_2 run306_2.entry_4
      run306_2.clean_1 run306_2.clean_2 run306_2.labels_tested run306_2.labels_ok [1, 2, 3, 3, 1, 2]
      4 1 0

/-- The line `1o233*12` on the host 2. -/
def line306_3 : List (Word.Point 4) := [.photon 1, .unit, .photon 2, .photon 3, .photon 3, .external, .photon 1, .photon 2]
/-- **The value of this line in the factor `pauli [1, 2, 3, 3, 1, 2] place 4 j 1 k 0`**, from its run. -/
theorem value306_3 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line306_3.map toLinePoint) ++ run306_3.par_0.ls)) : HostLabels) *
        labelValue d run306_3.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex true [1, 2, 3, 3, 1, 2] 4
        1 0) line306_3 :=
  pauli_line (M := Host2.products) (P := run306_3.par_0) (T := run306_3.table)
      (ps := run306_3.parts) (i := 1) (j := 2) (e := 4) (FY := run306_3.FY) (FX := run306_3.FX)
      (qs := run306_3.labels) (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) rfl
      run306_3.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run306_3.reg_zero
      run306_3.tested (by decide +kernel) run306_3.entry_1 run306_3.entry_2 run306_3.entry_4
      run306_3.clean_1 run306_3.clean_2 run306_3.labels_tested run306_3.labels_ok [1, 2, 3, 3, 1, 2]
      4 1 0

/-- The line `12331*2` on the host 2. -/
def line307_0 : List (Word.Point 4) := [.photon 1, .photon 2, .photon 3, .photon 3, .photon 1, .external, .photon 2]
/-- **The value of this line in the factor `pauli [1, 2, 3, 3, 1, 2] place 5 j 0 k 0`**, from its run. -/
theorem value307_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line307_0.map toLinePoint) ++ run307_0.par_0.ls)) : HostLabels) *
        labelValue d run307_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex true [1, 2, 3, 3, 1, 2] 5
        0 0) line307_0 :=
  pauli_line (M := Host2.products) (P := run307_0.par_0) (T := run307_0.table)
      (ps := run307_0.parts) (i := 1) (j := 2) (e := 4) (FY := run307_0.FY) (FX := run307_0.FX)
      (qs := run307_0.labels) (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) rfl
      run307_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run307_0.reg_zero
      run307_0.tested (by decide +kernel) run307_0.entry_1 run307_0.entry_2 run307_0.entry_4
      run307_0.clean_1 run307_0.clean_2 run307_0.labels_tested run307_0.labels_ok [1, 2, 3, 3, 1, 2]
      5 0 0

/-- The line `12331o*2` on the host 2. -/
def line309_0 : List (Word.Point 4) := [.photon 1, .photon 2, .photon 3, .photon 3, .photon 1, .unit, .external, .photon 2]
/-- **The value of this line in the factor `pauli [1, 2, 3, 3, 1, 2] place 5 j 1 k 0`**, from its run. -/
theorem value309_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line309_0.map toLinePoint) ++ run309_0.par_0.ls)) : HostLabels) *
        labelValue d run309_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex true [1, 2, 3, 3, 1, 2] 5
        1 0) line309_0 :=
  pauli_line (M := Host2.products) (P := run309_0.par_0) (T := run309_0.table)
      (ps := run309_0.parts) (i := 1) (j := 2) (e := 4) (FY := run309_0.FY) (FX := run309_0.FX)
      (qs := run309_0.labels) (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) rfl
      run309_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run309_0.reg_zero
      run309_0.tested (by decide +kernel) run309_0.entry_1 run309_0.entry_2 run309_0.entry_4
      run309_0.clean_1 run309_0.clean_2 run309_0.labels_tested run309_0.labels_ok [1, 2, 3, 3, 1, 2]
      5 1 0

/-- The line `1233o1*2` on the host 2. -/
def line309_1 : List (Word.Point 4) := [.photon 1, .photon 2, .photon 3, .photon 3, .unit, .photon 1, .external, .photon 2]
/-- **The value of this line in the factor `pauli [1, 2, 3, 3, 1, 2] place 5 j 1 k 0`**, from its run. -/
theorem value309_1 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line309_1.map toLinePoint) ++ run309_1.par_0.ls)) : HostLabels) *
        labelValue d run309_1.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex true [1, 2, 3, 3, 1, 2] 5
        1 0) line309_1 :=
  pauli_line (M := Host2.products) (P := run309_1.par_0) (T := run309_1.table)
      (ps := run309_1.parts) (i := 1) (j := 2) (e := 4) (FY := run309_1.FY) (FX := run309_1.FX)
      (qs := run309_1.labels) (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) rfl
      run309_1.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run309_1.reg_zero
      run309_1.tested (by decide +kernel) run309_1.entry_1 run309_1.entry_2 run309_1.entry_4
      run309_1.clean_1 run309_1.clean_2 run309_1.labels_tested run309_1.labels_ok [1, 2, 3, 3, 1, 2]
      5 1 0

/-- The line `123o31*2` on the host 2. -/
def line309_2 : List (Word.Point 4) := [.photon 1, .photon 2, .photon 3, .unit, .photon 3, .photon 1, .external, .photon 2]
/-- **The value of this line in the factor `pauli [1, 2, 3, 3, 1, 2] place 5 j 1 k 0`**, from its run. -/
theorem value309_2 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line309_2.map toLinePoint) ++ run309_2.par_0.ls)) : HostLabels) *
        labelValue d run309_2.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex true [1, 2, 3, 3, 1, 2] 5
        1 0) line309_2 :=
  pauli_line (M := Host2.products) (P := run309_2.par_0) (T := run309_2.table)
      (ps := run309_2.parts) (i := 1) (j := 2) (e := 4) (FY := run309_2.FY) (FX := run309_2.FX)
      (qs := run309_2.labels) (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) rfl
      run309_2.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run309_2.reg_zero
      run309_2.tested (by decide +kernel) run309_2.entry_1 run309_2.entry_2 run309_2.entry_4
      run309_2.clean_1 run309_2.clean_2 run309_2.labels_tested run309_2.labels_ok [1, 2, 3, 3, 1, 2]
      5 1 0

/-- The line `12o331*2` on the host 2. -/
def line309_3 : List (Word.Point 4) := [.photon 1, .photon 2, .unit, .photon 3, .photon 3, .photon 1, .external, .photon 2]
/-- **The value of this line in the factor `pauli [1, 2, 3, 3, 1, 2] place 5 j 1 k 0`**, from its run. -/
theorem value309_3 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line309_3.map toLinePoint) ++ run309_3.par_0.ls)) : HostLabels) *
        labelValue d run309_3.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex true [1, 2, 3, 3, 1, 2] 5
        1 0) line309_3 :=
  pauli_line (M := Host2.products) (P := run309_3.par_0) (T := run309_3.table)
      (ps := run309_3.parts) (i := 1) (j := 2) (e := 4) (FY := run309_3.FY) (FX := run309_3.FX)
      (qs := run309_3.labels) (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) rfl
      run309_3.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run309_3.reg_zero
      run309_3.tested (by decide +kernel) run309_3.entry_1 run309_3.entry_2 run309_3.entry_4
      run309_3.clean_1 run309_3.clean_2 run309_3.labels_tested run309_3.labels_ok [1, 2, 3, 3, 1, 2]
      5 1 0

/-- The line `1o2331*2` on the host 2. -/
def line309_4 : List (Word.Point 4) := [.photon 1, .unit, .photon 2, .photon 3, .photon 3, .photon 1, .external, .photon 2]
/-- **The value of this line in the factor `pauli [1, 2, 3, 3, 1, 2] place 5 j 1 k 0`**, from its run. -/
theorem value309_4 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line309_4.map toLinePoint) ++ run309_4.par_0.ls)) : HostLabels) *
        labelValue d run309_4.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex true [1, 2, 3, 3, 1, 2] 5
        1 0) line309_4 :=
  pauli_line (M := Host2.products) (P := run309_4.par_0) (T := run309_4.table)
      (ps := run309_4.parts) (i := 1) (j := 2) (e := 4) (FY := run309_4.FY) (FX := run309_4.FX)
      (qs := run309_4.labels) (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) rfl
      run309_4.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run309_4.reg_zero
      run309_4.tested (by decide +kernel) run309_4.entry_1 run309_4.entry_2 run309_4.entry_4
      run309_4.clean_1 run309_4.clean_2 run309_4.labels_tested run309_4.labels_ok [1, 2, 3, 3, 1, 2]
      5 1 0

/-- The line `2*13132` on the host 2. -/
def line310_0 : List (Word.Point 4) := [.photon 2, .external, .photon 1, .photon 3, .photon 1, .photon 3, .photon 2]
/-- **The value of this line in the factor `pauli [2, 1, 3, 1, 3, 2] place 1 j 0 k 0`**, from its run. -/
theorem value310_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line310_0.map toLinePoint) ++ run310_0.par_0.ls)) : HostLabels) *
        labelValue d run310_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex true [2, 1, 3, 1, 3, 2] 1
        0 0) line310_0 :=
  pauli_line (M := Host2.products) (P := run310_0.par_0) (T := run310_0.table)
      (ps := run310_0.parts) (i := 1) (j := 2) (e := 4) (FY := run310_0.FY) (FX := run310_0.FX)
      (qs := run310_0.labels) (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) rfl
      run310_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run310_0.reg_zero
      run310_0.tested (by decide +kernel) run310_0.entry_1 run310_0.entry_2 run310_0.entry_4
      run310_0.clean_1 run310_0.clean_2 run310_0.labels_tested run310_0.labels_ok [2, 1, 3, 1, 3, 2]
      1 0 0

end QED.FourLoop.GroupV.FactorRuns
