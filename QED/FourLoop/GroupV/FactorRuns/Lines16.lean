/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.TraceLabels.HostData
public import QED.FourLoop.GroupV.TraceLabels.FactorLines
public import QED.FourLoop.GroupV.FactorRuns.Runs16

/-!
# Values of the lines of factors from their runs, part 16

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

/-- The line `1231o*32` on the host 2. -/
def line291_0 : List (Word.Point 4) := [.photon 1, .photon 2, .photon 3, .photon 1, .unit, .external, .photon 3, .photon 2]
/-- **The value of this line in the factor `pauli [1, 2, 3, 1, 3, 2] place 4 j 1 k 0`**, from its run. -/
theorem value291_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line291_0.map toLinePoint) ++ run291_0.par_0.ls)) : HostLabels) *
        labelValue d run291_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex true [1, 2, 3, 1, 3, 2] 4
        1 0) line291_0 :=
  pauli_line (M := Host2.products) (P := run291_0.par_0) (T := run291_0.table)
      (ps := run291_0.parts) (i := 1) (j := 2) (e := 4) (FY := run291_0.FY) (FX := run291_0.FX)
      (qs := run291_0.labels) (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) rfl
      run291_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run291_0.reg_zero
      run291_0.tested (by decide +kernel) run291_0.entry_1 run291_0.entry_2 run291_0.entry_4
      run291_0.clean_1 run291_0.clean_2 run291_0.labels_tested run291_0.labels_ok [1, 2, 3, 1, 3, 2]
      4 1 0

/-- The line `123o1*32` on the host 2. -/
def line291_1 : List (Word.Point 4) := [.photon 1, .photon 2, .photon 3, .unit, .photon 1, .external, .photon 3, .photon 2]
/-- **The value of this line in the factor `pauli [1, 2, 3, 1, 3, 2] place 4 j 1 k 0`**, from its run. -/
theorem value291_1 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line291_1.map toLinePoint) ++ run291_1.par_0.ls)) : HostLabels) *
        labelValue d run291_1.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex true [1, 2, 3, 1, 3, 2] 4
        1 0) line291_1 :=
  pauli_line (M := Host2.products) (P := run291_1.par_0) (T := run291_1.table)
      (ps := run291_1.parts) (i := 1) (j := 2) (e := 4) (FY := run291_1.FY) (FX := run291_1.FX)
      (qs := run291_1.labels) (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) rfl
      run291_1.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run291_1.reg_zero
      run291_1.tested (by decide +kernel) run291_1.entry_1 run291_1.entry_2 run291_1.entry_4
      run291_1.clean_1 run291_1.clean_2 run291_1.labels_tested run291_1.labels_ok [1, 2, 3, 1, 3, 2]
      4 1 0

/-- The line `12o31*32` on the host 2. -/
def line291_2 : List (Word.Point 4) := [.photon 1, .photon 2, .unit, .photon 3, .photon 1, .external, .photon 3, .photon 2]
/-- **The value of this line in the factor `pauli [1, 2, 3, 1, 3, 2] place 4 j 1 k 0`**, from its run. -/
theorem value291_2 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line291_2.map toLinePoint) ++ run291_2.par_0.ls)) : HostLabels) *
        labelValue d run291_2.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex true [1, 2, 3, 1, 3, 2] 4
        1 0) line291_2 :=
  pauli_line (M := Host2.products) (P := run291_2.par_0) (T := run291_2.table)
      (ps := run291_2.parts) (i := 1) (j := 2) (e := 4) (FY := run291_2.FY) (FX := run291_2.FX)
      (qs := run291_2.labels) (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) rfl
      run291_2.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run291_2.reg_zero
      run291_2.tested (by decide +kernel) run291_2.entry_1 run291_2.entry_2 run291_2.entry_4
      run291_2.clean_1 run291_2.clean_2 run291_2.labels_tested run291_2.labels_ok [1, 2, 3, 1, 3, 2]
      4 1 0

/-- The line `1o231*32` on the host 2. -/
def line291_3 : List (Word.Point 4) := [.photon 1, .unit, .photon 2, .photon 3, .photon 1, .external, .photon 3, .photon 2]
/-- **The value of this line in the factor `pauli [1, 2, 3, 1, 3, 2] place 4 j 1 k 0`**, from its run. -/
theorem value291_3 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line291_3.map toLinePoint) ++ run291_3.par_0.ls)) : HostLabels) *
        labelValue d run291_3.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex true [1, 2, 3, 1, 3, 2] 4
        1 0) line291_3 :=
  pauli_line (M := Host2.products) (P := run291_3.par_0) (T := run291_3.table)
      (ps := run291_3.parts) (i := 1) (j := 2) (e := 4) (FY := run291_3.FY) (FX := run291_3.FX)
      (qs := run291_3.labels) (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) rfl
      run291_3.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run291_3.reg_zero
      run291_3.tested (by decide +kernel) run291_3.entry_1 run291_3.entry_2 run291_3.entry_4
      run291_3.clean_1 run291_3.clean_2 run291_3.labels_tested run291_3.labels_ok [1, 2, 3, 1, 3, 2]
      4 1 0

/-- The line `12313*2` on the host 2. -/
def line292_0 : List (Word.Point 4) := [.photon 1, .photon 2, .photon 3, .photon 1, .photon 3, .external, .photon 2]
/-- **The value of this line in the factor `pauli [1, 2, 3, 1, 3, 2] place 5 j 0 k 0`**, from its run. -/
theorem value292_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line292_0.map toLinePoint) ++ run292_0.par_0.ls)) : HostLabels) *
        labelValue d run292_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex true [1, 2, 3, 1, 3, 2] 5
        0 0) line292_0 :=
  pauli_line (M := Host2.products) (P := run292_0.par_0) (T := run292_0.table)
      (ps := run292_0.parts) (i := 1) (j := 2) (e := 4) (FY := run292_0.FY) (FX := run292_0.FX)
      (qs := run292_0.labels) (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) rfl
      run292_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run292_0.reg_zero
      run292_0.tested (by decide +kernel) run292_0.entry_1 run292_0.entry_2 run292_0.entry_4
      run292_0.clean_1 run292_0.clean_2 run292_0.labels_tested run292_0.labels_ok [1, 2, 3, 1, 3, 2]
      5 0 0

/-- The line `12313o*2` on the host 2. -/
def line294_0 : List (Word.Point 4) := [.photon 1, .photon 2, .photon 3, .photon 1, .photon 3, .unit, .external, .photon 2]
/-- **The value of this line in the factor `pauli [1, 2, 3, 1, 3, 2] place 5 j 1 k 0`**, from its run. -/
theorem value294_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line294_0.map toLinePoint) ++ run294_0.par_0.ls)) : HostLabels) *
        labelValue d run294_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex true [1, 2, 3, 1, 3, 2] 5
        1 0) line294_0 :=
  pauli_line (M := Host2.products) (P := run294_0.par_0) (T := run294_0.table)
      (ps := run294_0.parts) (i := 1) (j := 2) (e := 4) (FY := run294_0.FY) (FX := run294_0.FX)
      (qs := run294_0.labels) (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) rfl
      run294_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run294_0.reg_zero
      run294_0.tested (by decide +kernel) run294_0.entry_1 run294_0.entry_2 run294_0.entry_4
      run294_0.clean_1 run294_0.clean_2 run294_0.labels_tested run294_0.labels_ok [1, 2, 3, 1, 3, 2]
      5 1 0

/-- The line `1231o3*2` on the host 2. -/
def line294_1 : List (Word.Point 4) := [.photon 1, .photon 2, .photon 3, .photon 1, .unit, .photon 3, .external, .photon 2]
/-- **The value of this line in the factor `pauli [1, 2, 3, 1, 3, 2] place 5 j 1 k 0`**, from its run. -/
theorem value294_1 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line294_1.map toLinePoint) ++ run294_1.par_0.ls)) : HostLabels) *
        labelValue d run294_1.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex true [1, 2, 3, 1, 3, 2] 5
        1 0) line294_1 :=
  pauli_line (M := Host2.products) (P := run294_1.par_0) (T := run294_1.table)
      (ps := run294_1.parts) (i := 1) (j := 2) (e := 4) (FY := run294_1.FY) (FX := run294_1.FX)
      (qs := run294_1.labels) (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) rfl
      run294_1.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run294_1.reg_zero
      run294_1.tested (by decide +kernel) run294_1.entry_1 run294_1.entry_2 run294_1.entry_4
      run294_1.clean_1 run294_1.clean_2 run294_1.labels_tested run294_1.labels_ok [1, 2, 3, 1, 3, 2]
      5 1 0

/-- The line `123o13*2` on the host 2. -/
def line294_2 : List (Word.Point 4) := [.photon 1, .photon 2, .photon 3, .unit, .photon 1, .photon 3, .external, .photon 2]
/-- **The value of this line in the factor `pauli [1, 2, 3, 1, 3, 2] place 5 j 1 k 0`**, from its run. -/
theorem value294_2 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line294_2.map toLinePoint) ++ run294_2.par_0.ls)) : HostLabels) *
        labelValue d run294_2.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex true [1, 2, 3, 1, 3, 2] 5
        1 0) line294_2 :=
  pauli_line (M := Host2.products) (P := run294_2.par_0) (T := run294_2.table)
      (ps := run294_2.parts) (i := 1) (j := 2) (e := 4) (FY := run294_2.FY) (FX := run294_2.FX)
      (qs := run294_2.labels) (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) rfl
      run294_2.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run294_2.reg_zero
      run294_2.tested (by decide +kernel) run294_2.entry_1 run294_2.entry_2 run294_2.entry_4
      run294_2.clean_1 run294_2.clean_2 run294_2.labels_tested run294_2.labels_ok [1, 2, 3, 1, 3, 2]
      5 1 0

/-- The line `12o313*2` on the host 2. -/
def line294_3 : List (Word.Point 4) := [.photon 1, .photon 2, .unit, .photon 3, .photon 1, .photon 3, .external, .photon 2]
/-- **The value of this line in the factor `pauli [1, 2, 3, 1, 3, 2] place 5 j 1 k 0`**, from its run. -/
theorem value294_3 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line294_3.map toLinePoint) ++ run294_3.par_0.ls)) : HostLabels) *
        labelValue d run294_3.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex true [1, 2, 3, 1, 3, 2] 5
        1 0) line294_3 :=
  pauli_line (M := Host2.products) (P := run294_3.par_0) (T := run294_3.table)
      (ps := run294_3.parts) (i := 1) (j := 2) (e := 4) (FY := run294_3.FY) (FX := run294_3.FX)
      (qs := run294_3.labels) (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) rfl
      run294_3.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run294_3.reg_zero
      run294_3.tested (by decide +kernel) run294_3.entry_1 run294_3.entry_2 run294_3.entry_4
      run294_3.clean_1 run294_3.clean_2 run294_3.labels_tested run294_3.labels_ok [1, 2, 3, 1, 3, 2]
      5 1 0

/-- The line `1o2313*2` on the host 2. -/
def line294_4 : List (Word.Point 4) := [.photon 1, .unit, .photon 2, .photon 3, .photon 1, .photon 3, .external, .photon 2]
/-- **The value of this line in the factor `pauli [1, 2, 3, 1, 3, 2] place 5 j 1 k 0`**, from its run. -/
theorem value294_4 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line294_4.map toLinePoint) ++ run294_4.par_0.ls)) : HostLabels) *
        labelValue d run294_4.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex true [1, 2, 3, 1, 3, 2] 5
        1 0) line294_4 :=
  pauli_line (M := Host2.products) (P := run294_4.par_0) (T := run294_4.table)
      (ps := run294_4.parts) (i := 1) (j := 2) (e := 4) (FY := run294_4.FY) (FX := run294_4.FX)
      (qs := run294_4.labels) (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) rfl
      run294_4.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run294_4.reg_zero
      run294_4.tested (by decide +kernel) run294_4.entry_1 run294_4.entry_2 run294_4.entry_4
      run294_4.clean_1 run294_4.clean_2 run294_4.labels_tested run294_4.labels_ok [1, 2, 3, 1, 3, 2]
      5 1 0

/-- The line `1*23312` on the host 2. -/
def line295_0 : List (Word.Point 4) := [.photon 1, .external, .photon 2, .photon 3, .photon 3, .photon 1, .photon 2]
/-- **The value of this line in the factor `pauli [1, 2, 3, 3, 1, 2] place 1 j 0 k 0`**, from its run. -/
theorem value295_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line295_0.map toLinePoint) ++ run295_0.par_0.ls)) : HostLabels) *
        labelValue d run295_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex true [1, 2, 3, 3, 1, 2] 1
        0 0) line295_0 :=
  pauli_line (M := Host2.products) (P := run295_0.par_0) (T := run295_0.table)
      (ps := run295_0.parts) (i := 1) (j := 2) (e := 4) (FY := run295_0.FY) (FX := run295_0.FX)
      (qs := run295_0.labels) (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) rfl
      run295_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run295_0.reg_zero
      run295_0.tested (by decide +kernel) run295_0.entry_1 run295_0.entry_2 run295_0.entry_4
      run295_0.clean_1 run295_0.clean_2 run295_0.labels_tested run295_0.labels_ok [1, 2, 3, 3, 1, 2]
      1 0 0

/-- The line `1*2331o2` on the host 2. -/
def line296_0 : List (Word.Point 4) := [.photon 1, .external, .photon 2, .photon 3, .photon 3, .photon 1, .unit, .photon 2]
/-- **The value of this line in the factor `pauli [1, 2, 3, 3, 1, 2] place 1 j 0 k 1`**, from its run. -/
theorem value296_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line296_0.map toLinePoint) ++ run296_0.par_0.ls)) : HostLabels) *
        labelValue d run296_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex true [1, 2, 3, 3, 1, 2] 1
        0 1) line296_0 :=
  pauli_line (M := Host2.products) (P := run296_0.par_0) (T := run296_0.table)
      (ps := run296_0.parts) (i := 1) (j := 2) (e := 4) (FY := run296_0.FY) (FX := run296_0.FX)
      (qs := run296_0.labels) (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) rfl
      run296_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run296_0.reg_zero
      run296_0.tested (by decide +kernel) run296_0.entry_1 run296_0.entry_2 run296_0.entry_4
      run296_0.clean_1 run296_0.clean_2 run296_0.labels_tested run296_0.labels_ok [1, 2, 3, 3, 1, 2]
      1 0 1

/-- The line `1*233o12` on the host 2. -/
def line296_1 : List (Word.Point 4) := [.photon 1, .external, .photon 2, .photon 3, .photon 3, .unit, .photon 1, .photon 2]
/-- **The value of this line in the factor `pauli [1, 2, 3, 3, 1, 2] place 1 j 0 k 1`**, from its run. -/
theorem value296_1 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line296_1.map toLinePoint) ++ run296_1.par_0.ls)) : HostLabels) *
        labelValue d run296_1.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex true [1, 2, 3, 3, 1, 2] 1
        0 1) line296_1 :=
  pauli_line (M := Host2.products) (P := run296_1.par_0) (T := run296_1.table)
      (ps := run296_1.parts) (i := 1) (j := 2) (e := 4) (FY := run296_1.FY) (FX := run296_1.FX)
      (qs := run296_1.labels) (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) rfl
      run296_1.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run296_1.reg_zero
      run296_1.tested (by decide +kernel) run296_1.entry_1 run296_1.entry_2 run296_1.entry_4
      run296_1.clean_1 run296_1.clean_2 run296_1.labels_tested run296_1.labels_ok [1, 2, 3, 3, 1, 2]
      1 0 1

/-- The line `1*23o312` on the host 2. -/
def line296_2 : List (Word.Point 4) := [.photon 1, .external, .photon 2, .photon 3, .unit, .photon 3, .photon 1, .photon 2]
/-- **The value of this line in the factor `pauli [1, 2, 3, 3, 1, 2] place 1 j 0 k 1`**, from its run. -/
theorem value296_2 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line296_2.map toLinePoint) ++ run296_2.par_0.ls)) : HostLabels) *
        labelValue d run296_2.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex true [1, 2, 3, 3, 1, 2] 1
        0 1) line296_2 :=
  pauli_line (M := Host2.products) (P := run296_2.par_0) (T := run296_2.table)
      (ps := run296_2.parts) (i := 1) (j := 2) (e := 4) (FY := run296_2.FY) (FX := run296_2.FX)
      (qs := run296_2.labels) (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) rfl
      run296_2.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run296_2.reg_zero
      run296_2.tested (by decide +kernel) run296_2.entry_1 run296_2.entry_2 run296_2.entry_4
      run296_2.clean_1 run296_2.clean_2 run296_2.labels_tested run296_2.labels_ok [1, 2, 3, 3, 1, 2]
      1 0 1

/-- The line `1*2o3312` on the host 2. -/
def line296_3 : List (Word.Point 4) := [.photon 1, .external, .photon 2, .unit, .photon 3, .photon 3, .photon 1, .photon 2]
/-- **The value of this line in the factor `pauli [1, 2, 3, 3, 1, 2] place 1 j 0 k 1`**, from its run. -/
theorem value296_3 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line296_3.map toLinePoint) ++ run296_3.par_0.ls)) : HostLabels) *
        labelValue d run296_3.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex true [1, 2, 3, 3, 1, 2] 1
        0 1) line296_3 :=
  pauli_line (M := Host2.products) (P := run296_3.par_0) (T := run296_3.table)
      (ps := run296_3.parts) (i := 1) (j := 2) (e := 4) (FY := run296_3.FY) (FX := run296_3.FX)
      (qs := run296_3.labels) (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) rfl
      run296_3.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run296_3.reg_zero
      run296_3.tested (by decide +kernel) run296_3.entry_1 run296_3.entry_2 run296_3.entry_4
      run296_3.clean_1 run296_3.clean_2 run296_3.labels_tested run296_3.labels_ok [1, 2, 3, 3, 1, 2]
      1 0 1

/-- The line `1*o23312` on the host 2. -/
def line296_4 : List (Word.Point 4) := [.photon 1, .external, .unit, .photon 2, .photon 3, .photon 3, .photon 1, .photon 2]
/-- **The value of this line in the factor `pauli [1, 2, 3, 3, 1, 2] place 1 j 0 k 1`**, from its run. -/
theorem value296_4 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line296_4.map toLinePoint) ++ run296_4.par_0.ls)) : HostLabels) *
        labelValue d run296_4.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex true [1, 2, 3, 3, 1, 2] 1
        0 1) line296_4 :=
  pauli_line (M := Host2.products) (P := run296_4.par_0) (T := run296_4.table)
      (ps := run296_4.parts) (i := 1) (j := 2) (e := 4) (FY := run296_4.FY) (FX := run296_4.FX)
      (qs := run296_4.labels) (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) rfl
      run296_4.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run296_4.reg_zero
      run296_4.tested (by decide +kernel) run296_4.entry_1 run296_4.entry_2 run296_4.entry_4
      run296_4.clean_1 run296_4.clean_2 run296_4.labels_tested run296_4.labels_ok [1, 2, 3, 3, 1, 2]
      1 0 1

end QED.FourLoop.GroupV.FactorRuns
