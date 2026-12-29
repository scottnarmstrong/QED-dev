/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.TraceLabels.HostData
public import QED.FourLoop.GroupV.TraceLabels.FactorLines
public import QED.FourLoop.GroupV.FactorRuns.Runs08

/-!
# Values of the lines of factors from their runs, part 08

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

/-- The line `10022o*1` on the host 0. -/
def line149_0 : List (Word.Point 4) := [.photon 1, .photon 0, .photon 0, .photon 2, .photon 2, .unit, .external, .photon 1]
/-- **The value of this line in the factor `pauli [1, 0, 0, 2, 2, 1] place 5 j 1 k 0`**, from its run. -/
theorem value149_0 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2]
        (lineNos Host0.num (line149_0.map toLinePoint) ++ run149_0.par_0.ls)) : HostLabels) *
        labelValue d run149_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [1, 0, 0, 2, 2, 1] 5
        1 0) line149_0 :=
  pauli_line (M := Host0.products) (P := run149_0.par_0) (T := run149_0.table)
      (ps := run149_0.parts) (i := 1) (j := 2) (e := 4) (FY := run149_0.FY) (FX := run149_0.FX)
      (qs := run149_0.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run149_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run149_0.reg_zero
      run149_0.tested (by decide +kernel) run149_0.entry_1 run149_0.entry_2 run149_0.entry_4
      run149_0.clean_1 run149_0.clean_2 run149_0.labels_tested run149_0.labels_ok [1, 0, 0, 2, 2, 1]
      5 1 0

/-- The line `1002o2*1` on the host 0. -/
def line149_1 : List (Word.Point 4) := [.photon 1, .photon 0, .photon 0, .photon 2, .unit, .photon 2, .external, .photon 1]
/-- **The value of this line in the factor `pauli [1, 0, 0, 2, 2, 1] place 5 j 1 k 0`**, from its run. -/
theorem value149_1 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2]
        (lineNos Host0.num (line149_1.map toLinePoint) ++ run149_1.par_0.ls)) : HostLabels) *
        labelValue d run149_1.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [1, 0, 0, 2, 2, 1] 5
        1 0) line149_1 :=
  pauli_line (M := Host0.products) (P := run149_1.par_0) (T := run149_1.table)
      (ps := run149_1.parts) (i := 1) (j := 2) (e := 4) (FY := run149_1.FY) (FX := run149_1.FX)
      (qs := run149_1.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run149_1.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run149_1.reg_zero
      run149_1.tested (by decide +kernel) run149_1.entry_1 run149_1.entry_2 run149_1.entry_4
      run149_1.clean_1 run149_1.clean_2 run149_1.labels_tested run149_1.labels_ok [1, 0, 0, 2, 2, 1]
      5 1 0

/-- The line `100o22*1` on the host 0. -/
def line149_2 : List (Word.Point 4) := [.photon 1, .photon 0, .photon 0, .unit, .photon 2, .photon 2, .external, .photon 1]
/-- **The value of this line in the factor `pauli [1, 0, 0, 2, 2, 1] place 5 j 1 k 0`**, from its run. -/
theorem value149_2 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2]
        (lineNos Host0.num (line149_2.map toLinePoint) ++ run149_2.par_0.ls)) : HostLabels) *
        labelValue d run149_2.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [1, 0, 0, 2, 2, 1] 5
        1 0) line149_2 :=
  pauli_line (M := Host0.products) (P := run149_2.par_0) (T := run149_2.table)
      (ps := run149_2.parts) (i := 1) (j := 2) (e := 4) (FY := run149_2.FY) (FX := run149_2.FX)
      (qs := run149_2.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run149_2.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run149_2.reg_zero
      run149_2.tested (by decide +kernel) run149_2.entry_1 run149_2.entry_2 run149_2.entry_4
      run149_2.clean_1 run149_2.clean_2 run149_2.labels_tested run149_2.labels_ok [1, 0, 0, 2, 2, 1]
      5 1 0

/-- The line `10o022*1` on the host 0. -/
def line149_3 : List (Word.Point 4) := [.photon 1, .photon 0, .unit, .photon 0, .photon 2, .photon 2, .external, .photon 1]
/-- **The value of this line in the factor `pauli [1, 0, 0, 2, 2, 1] place 5 j 1 k 0`**, from its run. -/
theorem value149_3 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2]
        (lineNos Host0.num (line149_3.map toLinePoint) ++ run149_3.par_0.ls)) : HostLabels) *
        labelValue d run149_3.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [1, 0, 0, 2, 2, 1] 5
        1 0) line149_3 :=
  pauli_line (M := Host0.products) (P := run149_3.par_0) (T := run149_3.table)
      (ps := run149_3.parts) (i := 1) (j := 2) (e := 4) (FY := run149_3.FY) (FX := run149_3.FX)
      (qs := run149_3.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run149_3.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run149_3.reg_zero
      run149_3.tested (by decide +kernel) run149_3.entry_1 run149_3.entry_2 run149_3.entry_4
      run149_3.clean_1 run149_3.clean_2 run149_3.labels_tested run149_3.labels_ok [1, 0, 0, 2, 2, 1]
      5 1 0

/-- The line `1o0022*1` on the host 0. -/
def line149_4 : List (Word.Point 4) := [.photon 1, .unit, .photon 0, .photon 0, .photon 2, .photon 2, .external, .photon 1]
/-- **The value of this line in the factor `pauli [1, 0, 0, 2, 2, 1] place 5 j 1 k 0`**, from its run. -/
theorem value149_4 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2]
        (lineNos Host0.num (line149_4.map toLinePoint) ++ run149_4.par_0.ls)) : HostLabels) *
        labelValue d run149_4.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [1, 0, 0, 2, 2, 1] 5
        1 0) line149_4 :=
  pauli_line (M := Host0.products) (P := run149_4.par_0) (T := run149_4.table)
      (ps := run149_4.parts) (i := 1) (j := 2) (e := 4) (FY := run149_4.FY) (FX := run149_4.FX)
      (qs := run149_4.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run149_4.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run149_4.reg_zero
      run149_4.tested (by decide +kernel) run149_4.entry_1 run149_4.entry_2 run149_4.entry_4
      run149_4.clean_1 run149_4.clean_2 run149_4.labels_tested run149_4.labels_ok [1, 0, 0, 2, 2, 1]
      5 1 0

/-- The line `1*1` on the host 0. -/
def line150_0 : List (Word.Point 4) := [.photon 1, .external, .photon 1]
/-- **The value of this line in the factor `pauli [1, 1] place 1 j 0 k 0`**, from its run. -/
theorem value150_0 (d : ℝ) :
    (monomial (baseExponents [1]
        (lineNos Host0.num (line150_0.map toLinePoint) ++ run150_0.par_0.ls)) : HostLabels) *
        labelValue d run150_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [1, 1] 1 0 0)
        line150_0 :=
  pauli_line (M := Host0.products) (P := run150_0.par_0) (T := run150_0.table)
      (ps := run150_0.parts) (i := 1) (j := 2) (e := 4) (FY := run150_0.FY) (FX := run150_0.FX)
      (qs := run150_0.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run150_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run150_0.reg_zero
      run150_0.tested (by decide +kernel) run150_0.entry_1 run150_0.entry_2 run150_0.entry_4
      run150_0.clean_1 run150_0.clean_2 run150_0.labels_tested run150_0.labels_ok [1, 1] 1 0 0

/-- The line `1*o1` on the host 0. -/
def line151_0 : List (Word.Point 4) := [.photon 1, .external, .unit, .photon 1]
/-- **The value of this line in the factor `pauli [1, 1] place 1 j 0 k 1`**, from its run. -/
theorem value151_0 (d : ℝ) :
    (monomial (baseExponents [1]
        (lineNos Host0.num (line151_0.map toLinePoint) ++ run151_0.par_0.ls)) : HostLabels) *
        labelValue d run151_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [1, 1] 1 0 1)
        line151_0 :=
  pauli_line (M := Host0.products) (P := run151_0.par_0) (T := run151_0.table)
      (ps := run151_0.parts) (i := 1) (j := 2) (e := 4) (FY := run151_0.FY) (FX := run151_0.FX)
      (qs := run151_0.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run151_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run151_0.reg_zero
      run151_0.tested (by decide +kernel) run151_0.entry_1 run151_0.entry_2 run151_0.entry_4
      run151_0.clean_1 run151_0.clean_2 run151_0.labels_tested run151_0.labels_ok [1, 1] 1 0 1

/-- The line `1*oo1` on the host 0. -/
def line152_0 : List (Word.Point 4) := [.photon 1, .external, .unit, .unit, .photon 1]
/-- **The value of this line in the factor `pauli [1, 1] place 1 j 0 k 2`**, from its run. -/
theorem value152_0 (d : ℝ) :
    (monomial (baseExponents [1]
        (lineNos Host0.num (line152_0.map toLinePoint) ++ run152_0.par_0.ls)) : HostLabels) *
        labelValue d run152_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [1, 1] 1 0 2)
        line152_0 :=
  pauli_line (M := Host0.products) (P := run152_0.par_0) (T := run152_0.table)
      (ps := run152_0.parts) (i := 1) (j := 2) (e := 4) (FY := run152_0.FY) (FX := run152_0.FX)
      (qs := run152_0.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run152_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run152_0.reg_zero
      run152_0.tested (by decide +kernel) run152_0.entry_1 run152_0.entry_2 run152_0.entry_4
      run152_0.clean_1 run152_0.clean_2 run152_0.labels_tested run152_0.labels_ok [1, 1] 1 0 2

/-- The line `1o*1` on the host 0. -/
def line153_0 : List (Word.Point 4) := [.photon 1, .unit, .external, .photon 1]
/-- **The value of this line in the factor `pauli [1, 1] place 1 j 1 k 0`**, from its run. -/
theorem value153_0 (d : ℝ) :
    (monomial (baseExponents [1]
        (lineNos Host0.num (line153_0.map toLinePoint) ++ run153_0.par_0.ls)) : HostLabels) *
        labelValue d run153_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [1, 1] 1 1 0)
        line153_0 :=
  pauli_line (M := Host0.products) (P := run153_0.par_0) (T := run153_0.table)
      (ps := run153_0.parts) (i := 1) (j := 2) (e := 4) (FY := run153_0.FY) (FX := run153_0.FX)
      (qs := run153_0.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run153_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run153_0.reg_zero
      run153_0.tested (by decide +kernel) run153_0.entry_1 run153_0.entry_2 run153_0.entry_4
      run153_0.clean_1 run153_0.clean_2 run153_0.labels_tested run153_0.labels_ok [1, 1] 1 1 0

/-- The line `1o*o1` on the host 0. -/
def line154_0 : List (Word.Point 4) := [.photon 1, .unit, .external, .unit, .photon 1]
/-- **The value of this line in the factor `pauli [1, 1] place 1 j 1 k 1`**, from its run. -/
theorem value154_0 (d : ℝ) :
    (monomial (baseExponents [1]
        (lineNos Host0.num (line154_0.map toLinePoint) ++ run154_0.par_0.ls)) : HostLabels) *
        labelValue d run154_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [1, 1] 1 1 1)
        line154_0 :=
  pauli_line (M := Host0.products) (P := run154_0.par_0) (T := run154_0.table)
      (ps := run154_0.parts) (i := 1) (j := 2) (e := 4) (FY := run154_0.FY) (FX := run154_0.FX)
      (qs := run154_0.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run154_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run154_0.reg_zero
      run154_0.tested (by decide +kernel) run154_0.entry_1 run154_0.entry_2 run154_0.entry_4
      run154_0.clean_1 run154_0.clean_2 run154_0.labels_tested run154_0.labels_ok [1, 1] 1 1 1

/-- The line `1oo*1` on the host 0. -/
def line155_0 : List (Word.Point 4) := [.photon 1, .unit, .unit, .external, .photon 1]
/-- **The value of this line in the factor `pauli [1, 1] place 1 j 2 k 0`**, from its run. -/
theorem value155_0 (d : ℝ) :
    (monomial (baseExponents [1]
        (lineNos Host0.num (line155_0.map toLinePoint) ++ run155_0.par_0.ls)) : HostLabels) *
        labelValue d run155_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [1, 1] 1 2 0)
        line155_0 :=
  pauli_line (M := Host0.products) (P := run155_0.par_0) (T := run155_0.table)
      (ps := run155_0.parts) (i := 1) (j := 2) (e := 4) (FY := run155_0.FY) (FX := run155_0.FX)
      (qs := run155_0.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run155_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run155_0.reg_zero
      run155_0.tested (by decide +kernel) run155_0.entry_1 run155_0.entry_2 run155_0.entry_4
      run155_0.clean_1 run155_0.clean_2 run155_0.labels_tested run155_0.labels_ok [1, 1] 1 2 0

/-- The line `1*212` on the host 0. -/
def line156_0 : List (Word.Point 4) := [.photon 1, .external, .photon 2, .photon 1, .photon 2]
/-- **The value of this line in the factor `pauli [1, 2, 1, 2] place 1 j 0 k 0`**, from its run. -/
theorem value156_0 (d : ℝ) :
    (monomial (baseExponents [1, 2]
        (lineNos Host0.num (line156_0.map toLinePoint) ++ run156_0.par_0.ls)) : HostLabels) *
        labelValue d run156_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [1, 2, 1, 2] 1 0 0)
        line156_0 :=
  pauli_line (M := Host0.products) (P := run156_0.par_0) (T := run156_0.table)
      (ps := run156_0.parts) (i := 1) (j := 2) (e := 4) (FY := run156_0.FY) (FX := run156_0.FX)
      (qs := run156_0.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run156_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run156_0.reg_zero
      run156_0.tested (by decide +kernel) run156_0.entry_1 run156_0.entry_2 run156_0.entry_4
      run156_0.clean_1 run156_0.clean_2 run156_0.labels_tested run156_0.labels_ok [1, 2, 1, 2] 1 0 0

/-- The line `1*21o2` on the host 0. -/
def line157_0 : List (Word.Point 4) := [.photon 1, .external, .photon 2, .photon 1, .unit, .photon 2]
/-- **The value of this line in the factor `pauli [1, 2, 1, 2] place 1 j 0 k 1`**, from its run. -/
theorem value157_0 (d : ℝ) :
    (monomial (baseExponents [1, 2]
        (lineNos Host0.num (line157_0.map toLinePoint) ++ run157_0.par_0.ls)) : HostLabels) *
        labelValue d run157_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [1, 2, 1, 2] 1 0 1)
        line157_0 :=
  pauli_line (M := Host0.products) (P := run157_0.par_0) (T := run157_0.table)
      (ps := run157_0.parts) (i := 1) (j := 2) (e := 4) (FY := run157_0.FY) (FX := run157_0.FX)
      (qs := run157_0.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run157_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run157_0.reg_zero
      run157_0.tested (by decide +kernel) run157_0.entry_1 run157_0.entry_2 run157_0.entry_4
      run157_0.clean_1 run157_0.clean_2 run157_0.labels_tested run157_0.labels_ok [1, 2, 1, 2] 1 0 1

/-- The line `1*2o12` on the host 0. -/
def line157_1 : List (Word.Point 4) := [.photon 1, .external, .photon 2, .unit, .photon 1, .photon 2]
/-- **The value of this line in the factor `pauli [1, 2, 1, 2] place 1 j 0 k 1`**, from its run. -/
theorem value157_1 (d : ℝ) :
    (monomial (baseExponents [1, 2]
        (lineNos Host0.num (line157_1.map toLinePoint) ++ run157_1.par_0.ls)) : HostLabels) *
        labelValue d run157_1.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [1, 2, 1, 2] 1 0 1)
        line157_1 :=
  pauli_line (M := Host0.products) (P := run157_1.par_0) (T := run157_1.table)
      (ps := run157_1.parts) (i := 1) (j := 2) (e := 4) (FY := run157_1.FY) (FX := run157_1.FX)
      (qs := run157_1.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run157_1.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run157_1.reg_zero
      run157_1.tested (by decide +kernel) run157_1.entry_1 run157_1.entry_2 run157_1.entry_4
      run157_1.clean_1 run157_1.clean_2 run157_1.labels_tested run157_1.labels_ok [1, 2, 1, 2] 1 0 1

/-- The line `1*o212` on the host 0. -/
def line157_2 : List (Word.Point 4) := [.photon 1, .external, .unit, .photon 2, .photon 1, .photon 2]
/-- **The value of this line in the factor `pauli [1, 2, 1, 2] place 1 j 0 k 1`**, from its run. -/
theorem value157_2 (d : ℝ) :
    (monomial (baseExponents [1, 2]
        (lineNos Host0.num (line157_2.map toLinePoint) ++ run157_2.par_0.ls)) : HostLabels) *
        labelValue d run157_2.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [1, 2, 1, 2] 1 0 1)
        line157_2 :=
  pauli_line (M := Host0.products) (P := run157_2.par_0) (T := run157_2.table)
      (ps := run157_2.parts) (i := 1) (j := 2) (e := 4) (FY := run157_2.FY) (FX := run157_2.FX)
      (qs := run157_2.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run157_2.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run157_2.reg_zero
      run157_2.tested (by decide +kernel) run157_2.entry_1 run157_2.entry_2 run157_2.entry_4
      run157_2.clean_1 run157_2.clean_2 run157_2.labels_tested run157_2.labels_ok [1, 2, 1, 2] 1 0 1

/-- The line `1o*212` on the host 0. -/
def line158_0 : List (Word.Point 4) := [.photon 1, .unit, .external, .photon 2, .photon 1, .photon 2]
/-- **The value of this line in the factor `pauli [1, 2, 1, 2] place 1 j 1 k 0`**, from its run. -/
theorem value158_0 (d : ℝ) :
    (monomial (baseExponents [1, 2]
        (lineNos Host0.num (line158_0.map toLinePoint) ++ run158_0.par_0.ls)) : HostLabels) *
        labelValue d run158_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [1, 2, 1, 2] 1 1 0)
        line158_0 :=
  pauli_line (M := Host0.products) (P := run158_0.par_0) (T := run158_0.table)
      (ps := run158_0.parts) (i := 1) (j := 2) (e := 4) (FY := run158_0.FY) (FX := run158_0.FX)
      (qs := run158_0.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run158_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run158_0.reg_zero
      run158_0.tested (by decide +kernel) run158_0.entry_1 run158_0.entry_2 run158_0.entry_4
      run158_0.clean_1 run158_0.clean_2 run158_0.labels_tested run158_0.labels_ok [1, 2, 1, 2] 1 1 0

/-- The line `12*12` on the host 0. -/
def line159_0 : List (Word.Point 4) := [.photon 1, .photon 2, .external, .photon 1, .photon 2]
/-- **The value of this line in the factor `pauli [1, 2, 1, 2] place 2 j 0 k 0`**, from its run. -/
theorem value159_0 (d : ℝ) :
    (monomial (baseExponents [1, 2]
        (lineNos Host0.num (line159_0.map toLinePoint) ++ run159_0.par_0.ls)) : HostLabels) *
        labelValue d run159_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [1, 2, 1, 2] 2 0 0)
        line159_0 :=
  pauli_line (M := Host0.products) (P := run159_0.par_0) (T := run159_0.table)
      (ps := run159_0.parts) (i := 1) (j := 2) (e := 4) (FY := run159_0.FY) (FX := run159_0.FX)
      (qs := run159_0.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run159_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run159_0.reg_zero
      run159_0.tested (by decide +kernel) run159_0.entry_1 run159_0.entry_2 run159_0.entry_4
      run159_0.clean_1 run159_0.clean_2 run159_0.labels_tested run159_0.labels_ok [1, 2, 1, 2] 2 0 0

/-- The line `12*1o2` on the host 0. -/
def line160_0 : List (Word.Point 4) := [.photon 1, .photon 2, .external, .photon 1, .unit, .photon 2]
/-- **The value of this line in the factor `pauli [1, 2, 1, 2] place 2 j 0 k 1`**, from its run. -/
theorem value160_0 (d : ℝ) :
    (monomial (baseExponents [1, 2]
        (lineNos Host0.num (line160_0.map toLinePoint) ++ run160_0.par_0.ls)) : HostLabels) *
        labelValue d run160_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [1, 2, 1, 2] 2 0 1)
        line160_0 :=
  pauli_line (M := Host0.products) (P := run160_0.par_0) (T := run160_0.table)
      (ps := run160_0.parts) (i := 1) (j := 2) (e := 4) (FY := run160_0.FY) (FX := run160_0.FX)
      (qs := run160_0.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run160_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run160_0.reg_zero
      run160_0.tested (by decide +kernel) run160_0.entry_1 run160_0.entry_2 run160_0.entry_4
      run160_0.clean_1 run160_0.clean_2 run160_0.labels_tested run160_0.labels_ok [1, 2, 1, 2] 2 0 1

/-- The line `12*o12` on the host 0. -/
def line160_1 : List (Word.Point 4) := [.photon 1, .photon 2, .external, .unit, .photon 1, .photon 2]
/-- **The value of this line in the factor `pauli [1, 2, 1, 2] place 2 j 0 k 1`**, from its run. -/
theorem value160_1 (d : ℝ) :
    (monomial (baseExponents [1, 2]
        (lineNos Host0.num (line160_1.map toLinePoint) ++ run160_1.par_0.ls)) : HostLabels) *
        labelValue d run160_1.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [1, 2, 1, 2] 2 0 1)
        line160_1 :=
  pauli_line (M := Host0.products) (P := run160_1.par_0) (T := run160_1.table)
      (ps := run160_1.parts) (i := 1) (j := 2) (e := 4) (FY := run160_1.FY) (FX := run160_1.FX)
      (qs := run160_1.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run160_1.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run160_1.reg_zero
      run160_1.tested (by decide +kernel) run160_1.entry_1 run160_1.entry_2 run160_1.entry_4
      run160_1.clean_1 run160_1.clean_2 run160_1.labels_tested run160_1.labels_ok [1, 2, 1, 2] 2 0 1

/-- The line `12o*12` on the host 0. -/
def line161_0 : List (Word.Point 4) := [.photon 1, .photon 2, .unit, .external, .photon 1, .photon 2]
/-- **The value of this line in the factor `pauli [1, 2, 1, 2] place 2 j 1 k 0`**, from its run. -/
theorem value161_0 (d : ℝ) :
    (monomial (baseExponents [1, 2]
        (lineNos Host0.num (line161_0.map toLinePoint) ++ run161_0.par_0.ls)) : HostLabels) *
        labelValue d run161_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [1, 2, 1, 2] 2 1 0)
        line161_0 :=
  pauli_line (M := Host0.products) (P := run161_0.par_0) (T := run161_0.table)
      (ps := run161_0.parts) (i := 1) (j := 2) (e := 4) (FY := run161_0.FY) (FX := run161_0.FX)
      (qs := run161_0.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run161_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run161_0.reg_zero
      run161_0.tested (by decide +kernel) run161_0.entry_1 run161_0.entry_2 run161_0.entry_4
      run161_0.clean_1 run161_0.clean_2 run161_0.labels_tested run161_0.labels_ok [1, 2, 1, 2] 2 1 0

/-- The line `1o2*12` on the host 0. -/
def line161_1 : List (Word.Point 4) := [.photon 1, .unit, .photon 2, .external, .photon 1, .photon 2]
/-- **The value of this line in the factor `pauli [1, 2, 1, 2] place 2 j 1 k 0`**, from its run. -/
theorem value161_1 (d : ℝ) :
    (monomial (baseExponents [1, 2]
        (lineNos Host0.num (line161_1.map toLinePoint) ++ run161_1.par_0.ls)) : HostLabels) *
        labelValue d run161_1.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [1, 2, 1, 2] 2 1 0)
        line161_1 :=
  pauli_line (M := Host0.products) (P := run161_1.par_0) (T := run161_1.table)
      (ps := run161_1.parts) (i := 1) (j := 2) (e := 4) (FY := run161_1.FY) (FX := run161_1.FX)
      (qs := run161_1.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run161_1.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run161_1.reg_zero
      run161_1.tested (by decide +kernel) run161_1.entry_1 run161_1.entry_2 run161_1.entry_4
      run161_1.clean_1 run161_1.clean_2 run161_1.labels_tested run161_1.labels_ok [1, 2, 1, 2] 2 1 0

/-- The line `121*2` on the host 0. -/
def line162_0 : List (Word.Point 4) := [.photon 1, .photon 2, .photon 1, .external, .photon 2]
/-- **The value of this line in the factor `pauli [1, 2, 1, 2] place 3 j 0 k 0`**, from its run. -/
theorem value162_0 (d : ℝ) :
    (monomial (baseExponents [1, 2]
        (lineNos Host0.num (line162_0.map toLinePoint) ++ run162_0.par_0.ls)) : HostLabels) *
        labelValue d run162_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [1, 2, 1, 2] 3 0 0)
        line162_0 :=
  pauli_line (M := Host0.products) (P := run162_0.par_0) (T := run162_0.table)
      (ps := run162_0.parts) (i := 1) (j := 2) (e := 4) (FY := run162_0.FY) (FX := run162_0.FX)
      (qs := run162_0.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run162_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run162_0.reg_zero
      run162_0.tested (by decide +kernel) run162_0.entry_1 run162_0.entry_2 run162_0.entry_4
      run162_0.clean_1 run162_0.clean_2 run162_0.labels_tested run162_0.labels_ok [1, 2, 1, 2] 3 0 0

/-- The line `121*o2` on the host 0. -/
def line163_0 : List (Word.Point 4) := [.photon 1, .photon 2, .photon 1, .external, .unit, .photon 2]
/-- **The value of this line in the factor `pauli [1, 2, 1, 2] place 3 j 0 k 1`**, from its run. -/
theorem value163_0 (d : ℝ) :
    (monomial (baseExponents [1, 2]
        (lineNos Host0.num (line163_0.map toLinePoint) ++ run163_0.par_0.ls)) : HostLabels) *
        labelValue d run163_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [1, 2, 1, 2] 3 0 1)
        line163_0 :=
  pauli_line (M := Host0.products) (P := run163_0.par_0) (T := run163_0.table)
      (ps := run163_0.parts) (i := 1) (j := 2) (e := 4) (FY := run163_0.FY) (FX := run163_0.FX)
      (qs := run163_0.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run163_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run163_0.reg_zero
      run163_0.tested (by decide +kernel) run163_0.entry_1 run163_0.entry_2 run163_0.entry_4
      run163_0.clean_1 run163_0.clean_2 run163_0.labels_tested run163_0.labels_ok [1, 2, 1, 2] 3 0 1

/-- The line `121o*2` on the host 0. -/
def line164_0 : List (Word.Point 4) := [.photon 1, .photon 2, .photon 1, .unit, .external, .photon 2]
/-- **The value of this line in the factor `pauli [1, 2, 1, 2] place 3 j 1 k 0`**, from its run. -/
theorem value164_0 (d : ℝ) :
    (monomial (baseExponents [1, 2]
        (lineNos Host0.num (line164_0.map toLinePoint) ++ run164_0.par_0.ls)) : HostLabels) *
        labelValue d run164_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [1, 2, 1, 2] 3 1 0)
        line164_0 :=
  pauli_line (M := Host0.products) (P := run164_0.par_0) (T := run164_0.table)
      (ps := run164_0.parts) (i := 1) (j := 2) (e := 4) (FY := run164_0.FY) (FX := run164_0.FX)
      (qs := run164_0.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run164_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run164_0.reg_zero
      run164_0.tested (by decide +kernel) run164_0.entry_1 run164_0.entry_2 run164_0.entry_4
      run164_0.clean_1 run164_0.clean_2 run164_0.labels_tested run164_0.labels_ok [1, 2, 1, 2] 3 1 0

/-- The line `12o1*2` on the host 0. -/
def line164_1 : List (Word.Point 4) := [.photon 1, .photon 2, .unit, .photon 1, .external, .photon 2]
/-- **The value of this line in the factor `pauli [1, 2, 1, 2] place 3 j 1 k 0`**, from its run. -/
theorem value164_1 (d : ℝ) :
    (monomial (baseExponents [1, 2]
        (lineNos Host0.num (line164_1.map toLinePoint) ++ run164_1.par_0.ls)) : HostLabels) *
        labelValue d run164_1.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [1, 2, 1, 2] 3 1 0)
        line164_1 :=
  pauli_line (M := Host0.products) (P := run164_1.par_0) (T := run164_1.table)
      (ps := run164_1.parts) (i := 1) (j := 2) (e := 4) (FY := run164_1.FY) (FX := run164_1.FX)
      (qs := run164_1.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run164_1.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run164_1.reg_zero
      run164_1.tested (by decide +kernel) run164_1.entry_1 run164_1.entry_2 run164_1.entry_4
      run164_1.clean_1 run164_1.clean_2 run164_1.labels_tested run164_1.labels_ok [1, 2, 1, 2] 3 1 0

/-- The line `1o21*2` on the host 0. -/
def line164_2 : List (Word.Point 4) := [.photon 1, .unit, .photon 2, .photon 1, .external, .photon 2]
/-- **The value of this line in the factor `pauli [1, 2, 1, 2] place 3 j 1 k 0`**, from its run. -/
theorem value164_2 (d : ℝ) :
    (monomial (baseExponents [1, 2]
        (lineNos Host0.num (line164_2.map toLinePoint) ++ run164_2.par_0.ls)) : HostLabels) *
        labelValue d run164_2.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [1, 2, 1, 2] 3 1 0)
        line164_2 :=
  pauli_line (M := Host0.products) (P := run164_2.par_0) (T := run164_2.table)
      (ps := run164_2.parts) (i := 1) (j := 2) (e := 4) (FY := run164_2.FY) (FX := run164_2.FX)
      (qs := run164_2.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run164_2.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run164_2.reg_zero
      run164_2.tested (by decide +kernel) run164_2.entry_1 run164_2.entry_2 run164_2.entry_4
      run164_2.clean_1 run164_2.clean_2 run164_2.labels_tested run164_2.labels_ok [1, 2, 1, 2] 3 1 0

/-- The line `1*21323` on the host 0. -/
def line165_0 : List (Word.Point 4) := [.photon 1, .external, .photon 2, .photon 1, .photon 3, .photon 2, .photon 3]
/-- **The value of this line in the factor `pauli [1, 2, 1, 3, 2, 3] place 1 j 0 k 0`**, from its run. -/
theorem value165_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host0.num (line165_0.map toLinePoint) ++ run165_0.par_0.ls)) : HostLabels) *
        labelValue d run165_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [1, 2, 1, 3, 2, 3] 1
        0 0) line165_0 :=
  pauli_line (M := Host0.products) (P := run165_0.par_0) (T := run165_0.table)
      (ps := run165_0.parts) (i := 1) (j := 2) (e := 4) (FY := run165_0.FY) (FX := run165_0.FX)
      (qs := run165_0.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run165_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run165_0.reg_zero
      run165_0.tested (by decide +kernel) run165_0.entry_1 run165_0.entry_2 run165_0.entry_4
      run165_0.clean_1 run165_0.clean_2 run165_0.labels_tested run165_0.labels_ok [1, 2, 1, 3, 2, 3]
      1 0 0

/-- The line `12*1323` on the host 0. -/
def line166_0 : List (Word.Point 4) := [.photon 1, .photon 2, .external, .photon 1, .photon 3, .photon 2, .photon 3]
/-- **The value of this line in the factor `pauli [1, 2, 1, 3, 2, 3] place 2 j 0 k 0`**, from its run. -/
theorem value166_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host0.num (line166_0.map toLinePoint) ++ run166_0.par_0.ls)) : HostLabels) *
        labelValue d run166_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [1, 2, 1, 3, 2, 3] 2
        0 0) line166_0 :=
  pauli_line (M := Host0.products) (P := run166_0.par_0) (T := run166_0.table)
      (ps := run166_0.parts) (i := 1) (j := 2) (e := 4) (FY := run166_0.FY) (FX := run166_0.FX)
      (qs := run166_0.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run166_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run166_0.reg_zero
      run166_0.tested (by decide +kernel) run166_0.entry_1 run166_0.entry_2 run166_0.entry_4
      run166_0.clean_1 run166_0.clean_2 run166_0.labels_tested run166_0.labels_ok [1, 2, 1, 3, 2, 3]
      2 0 0

/-- The line `121*323` on the host 0. -/
def line167_0 : List (Word.Point 4) := [.photon 1, .photon 2, .photon 1, .external, .photon 3, .photon 2, .photon 3]
/-- **The value of this line in the factor `pauli [1, 2, 1, 3, 2, 3] place 3 j 0 k 0`**, from its run. -/
theorem value167_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host0.num (line167_0.map toLinePoint) ++ run167_0.par_0.ls)) : HostLabels) *
        labelValue d run167_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [1, 2, 1, 3, 2, 3] 3
        0 0) line167_0 :=
  pauli_line (M := Host0.products) (P := run167_0.par_0) (T := run167_0.table)
      (ps := run167_0.parts) (i := 1) (j := 2) (e := 4) (FY := run167_0.FY) (FX := run167_0.FX)
      (qs := run167_0.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run167_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run167_0.reg_zero
      run167_0.tested (by decide +kernel) run167_0.entry_1 run167_0.entry_2 run167_0.entry_4
      run167_0.clean_1 run167_0.clean_2 run167_0.labels_tested run167_0.labels_ok [1, 2, 1, 3, 2, 3]
      3 0 0

/-- The line `1213*23` on the host 0. -/
def line168_0 : List (Word.Point 4) := [.photon 1, .photon 2, .photon 1, .photon 3, .external, .photon 2, .photon 3]
/-- **The value of this line in the factor `pauli [1, 2, 1, 3, 2, 3] place 4 j 0 k 0`**, from its run. -/
theorem value168_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host0.num (line168_0.map toLinePoint) ++ run168_0.par_0.ls)) : HostLabels) *
        labelValue d run168_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [1, 2, 1, 3, 2, 3] 4
        0 0) line168_0 :=
  pauli_line (M := Host0.products) (P := run168_0.par_0) (T := run168_0.table)
      (ps := run168_0.parts) (i := 1) (j := 2) (e := 4) (FY := run168_0.FY) (FX := run168_0.FX)
      (qs := run168_0.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run168_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run168_0.reg_zero
      run168_0.tested (by decide +kernel) run168_0.entry_1 run168_0.entry_2 run168_0.entry_4
      run168_0.clean_1 run168_0.clean_2 run168_0.labels_tested run168_0.labels_ok [1, 2, 1, 3, 2, 3]
      4 0 0

/-- The line `12132*3` on the host 0. -/
def line169_0 : List (Word.Point 4) := [.photon 1, .photon 2, .photon 1, .photon 3, .photon 2, .external, .photon 3]
/-- **The value of this line in the factor `pauli [1, 2, 1, 3, 2, 3] place 5 j 0 k 0`**, from its run. -/
theorem value169_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host0.num (line169_0.map toLinePoint) ++ run169_0.par_0.ls)) : HostLabels) *
        labelValue d run169_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [1, 2, 1, 3, 2, 3] 5
        0 0) line169_0 :=
  pauli_line (M := Host0.products) (P := run169_0.par_0) (T := run169_0.table)
      (ps := run169_0.parts) (i := 1) (j := 2) (e := 4) (FY := run169_0.FY) (FX := run169_0.FX)
      (qs := run169_0.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run169_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run169_0.reg_zero
      run169_0.tested (by decide +kernel) run169_0.entry_1 run169_0.entry_2 run169_0.entry_4
      run169_0.clean_1 run169_0.clean_2 run169_0.labels_tested run169_0.labels_ok [1, 2, 1, 3, 2, 3]
      5 0 0

/-- The line `1*21332` on the host 0. -/
def line170_0 : List (Word.Point 4) := [.photon 1, .external, .photon 2, .photon 1, .photon 3, .photon 3, .photon 2]
/-- **The value of this line in the factor `pauli [1, 2, 1, 3, 3, 2] place 1 j 0 k 0`**, from its run. -/
theorem value170_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host0.num (line170_0.map toLinePoint) ++ run170_0.par_0.ls)) : HostLabels) *
        labelValue d run170_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [1, 2, 1, 3, 3, 2] 1
        0 0) line170_0 :=
  pauli_line (M := Host0.products) (P := run170_0.par_0) (T := run170_0.table)
      (ps := run170_0.parts) (i := 1) (j := 2) (e := 4) (FY := run170_0.FY) (FX := run170_0.FX)
      (qs := run170_0.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run170_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run170_0.reg_zero
      run170_0.tested (by decide +kernel) run170_0.entry_1 run170_0.entry_2 run170_0.entry_4
      run170_0.clean_1 run170_0.clean_2 run170_0.labels_tested run170_0.labels_ok [1, 2, 1, 3, 3, 2]
      1 0 0

/-- The line `12*1332` on the host 0. -/
def line171_0 : List (Word.Point 4) := [.photon 1, .photon 2, .external, .photon 1, .photon 3, .photon 3, .photon 2]
/-- **The value of this line in the factor `pauli [1, 2, 1, 3, 3, 2] place 2 j 0 k 0`**, from its run. -/
theorem value171_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host0.num (line171_0.map toLinePoint) ++ run171_0.par_0.ls)) : HostLabels) *
        labelValue d run171_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [1, 2, 1, 3, 3, 2] 2
        0 0) line171_0 :=
  pauli_line (M := Host0.products) (P := run171_0.par_0) (T := run171_0.table)
      (ps := run171_0.parts) (i := 1) (j := 2) (e := 4) (FY := run171_0.FY) (FX := run171_0.FX)
      (qs := run171_0.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run171_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run171_0.reg_zero
      run171_0.tested (by decide +kernel) run171_0.entry_1 run171_0.entry_2 run171_0.entry_4
      run171_0.clean_1 run171_0.clean_2 run171_0.labels_tested run171_0.labels_ok [1, 2, 1, 3, 3, 2]
      2 0 0

/-- The line `121*332` on the host 0. -/
def line172_0 : List (Word.Point 4) := [.photon 1, .photon 2, .photon 1, .external, .photon 3, .photon 3, .photon 2]
/-- **The value of this line in the factor `pauli [1, 2, 1, 3, 3, 2] place 3 j 0 k 0`**, from its run. -/
theorem value172_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host0.num (line172_0.map toLinePoint) ++ run172_0.par_0.ls)) : HostLabels) *
        labelValue d run172_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [1, 2, 1, 3, 3, 2] 3
        0 0) line172_0 :=
  pauli_line (M := Host0.products) (P := run172_0.par_0) (T := run172_0.table)
      (ps := run172_0.parts) (i := 1) (j := 2) (e := 4) (FY := run172_0.FY) (FX := run172_0.FX)
      (qs := run172_0.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run172_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run172_0.reg_zero
      run172_0.tested (by decide +kernel) run172_0.entry_1 run172_0.entry_2 run172_0.entry_4
      run172_0.clean_1 run172_0.clean_2 run172_0.labels_tested run172_0.labels_ok [1, 2, 1, 3, 3, 2]
      3 0 0

/-- The line `1213*32` on the host 0. -/
def line173_0 : List (Word.Point 4) := [.photon 1, .photon 2, .photon 1, .photon 3, .external, .photon 3, .photon 2]
/-- **The value of this line in the factor `pauli [1, 2, 1, 3, 3, 2] place 4 j 0 k 0`**, from its run. -/
theorem value173_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host0.num (line173_0.map toLinePoint) ++ run173_0.par_0.ls)) : HostLabels) *
        labelValue d run173_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [1, 2, 1, 3, 3, 2] 4
        0 0) line173_0 :=
  pauli_line (M := Host0.products) (P := run173_0.par_0) (T := run173_0.table)
      (ps := run173_0.parts) (i := 1) (j := 2) (e := 4) (FY := run173_0.FY) (FX := run173_0.FX)
      (qs := run173_0.labels) (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl
      run173_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run173_0.reg_zero
      run173_0.tested (by decide +kernel) run173_0.entry_1 run173_0.entry_2 run173_0.entry_4
      run173_0.clean_1 run173_0.clean_2 run173_0.labels_tested run173_0.labels_ok [1, 2, 1, 3, 3, 2]
      4 0 0

end QED.FourLoop.GroupV.FactorRuns
