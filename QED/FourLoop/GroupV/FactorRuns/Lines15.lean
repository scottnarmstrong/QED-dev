/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.TraceLabels.HostData
public import QED.FourLoop.GroupV.TraceLabels.FactorLines
public import QED.FourLoop.GroupV.FactorRuns.Runs15

/-!
# Values of the lines of factors from their runs, part 15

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

/-- The line `12*313o2` on the host 2. -/
def line284_0 : List (Word.Point 4) := [.photon 1, .photon 2, .external, .photon 3, .photon 1, .photon 3, .unit, .photon 2]
/-- **The value of this line in the factor `pauli [1, 2, 3, 1, 3, 2] place 2 j 0 k 1`**, from its run. -/
theorem value284_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line284_0.map toLinePoint) ++ run284_0.par_0.ls)) : HostLabels) *
        labelValue d run284_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex true [1, 2, 3, 1, 3, 2] 2
        0 1) line284_0 :=
  pauli_line (M := Host2.products) (P := run284_0.par_0) (T := run284_0.table)
      (ps := run284_0.parts) (i := 1) (j := 2) (e := 4) (FY := run284_0.FY) (FX := run284_0.FX)
      (qs := run284_0.labels) (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) rfl
      run284_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run284_0.reg_zero
      run284_0.tested (by decide +kernel) run284_0.entry_1 run284_0.entry_2 run284_0.entry_4
      run284_0.clean_1 run284_0.clean_2 run284_0.labels_tested run284_0.labels_ok [1, 2, 3, 1, 3, 2]
      2 0 1

/-- The line `12*31o32` on the host 2. -/
def line284_1 : List (Word.Point 4) := [.photon 1, .photon 2, .external, .photon 3, .photon 1, .unit, .photon 3, .photon 2]
/-- **The value of this line in the factor `pauli [1, 2, 3, 1, 3, 2] place 2 j 0 k 1`**, from its run. -/
theorem value284_1 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line284_1.map toLinePoint) ++ run284_1.par_0.ls)) : HostLabels) *
        labelValue d run284_1.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex true [1, 2, 3, 1, 3, 2] 2
        0 1) line284_1 :=
  pauli_line (M := Host2.products) (P := run284_1.par_0) (T := run284_1.table)
      (ps := run284_1.parts) (i := 1) (j := 2) (e := 4) (FY := run284_1.FY) (FX := run284_1.FX)
      (qs := run284_1.labels) (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) rfl
      run284_1.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run284_1.reg_zero
      run284_1.tested (by decide +kernel) run284_1.entry_1 run284_1.entry_2 run284_1.entry_4
      run284_1.clean_1 run284_1.clean_2 run284_1.labels_tested run284_1.labels_ok [1, 2, 3, 1, 3, 2]
      2 0 1

/-- The line `12*3o132` on the host 2. -/
def line284_2 : List (Word.Point 4) := [.photon 1, .photon 2, .external, .photon 3, .unit, .photon 1, .photon 3, .photon 2]
/-- **The value of this line in the factor `pauli [1, 2, 3, 1, 3, 2] place 2 j 0 k 1`**, from its run. -/
theorem value284_2 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line284_2.map toLinePoint) ++ run284_2.par_0.ls)) : HostLabels) *
        labelValue d run284_2.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex true [1, 2, 3, 1, 3, 2] 2
        0 1) line284_2 :=
  pauli_line (M := Host2.products) (P := run284_2.par_0) (T := run284_2.table)
      (ps := run284_2.parts) (i := 1) (j := 2) (e := 4) (FY := run284_2.FY) (FX := run284_2.FX)
      (qs := run284_2.labels) (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) rfl
      run284_2.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run284_2.reg_zero
      run284_2.tested (by decide +kernel) run284_2.entry_1 run284_2.entry_2 run284_2.entry_4
      run284_2.clean_1 run284_2.clean_2 run284_2.labels_tested run284_2.labels_ok [1, 2, 3, 1, 3, 2]
      2 0 1

/-- The line `12*o3132` on the host 2. -/
def line284_3 : List (Word.Point 4) := [.photon 1, .photon 2, .external, .unit, .photon 3, .photon 1, .photon 3, .photon 2]
/-- **The value of this line in the factor `pauli [1, 2, 3, 1, 3, 2] place 2 j 0 k 1`**, from its run. -/
theorem value284_3 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line284_3.map toLinePoint) ++ run284_3.par_0.ls)) : HostLabels) *
        labelValue d run284_3.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex true [1, 2, 3, 1, 3, 2] 2
        0 1) line284_3 :=
  pauli_line (M := Host2.products) (P := run284_3.par_0) (T := run284_3.table)
      (ps := run284_3.parts) (i := 1) (j := 2) (e := 4) (FY := run284_3.FY) (FX := run284_3.FX)
      (qs := run284_3.labels) (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) rfl
      run284_3.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run284_3.reg_zero
      run284_3.tested (by decide +kernel) run284_3.entry_1 run284_3.entry_2 run284_3.entry_4
      run284_3.clean_1 run284_3.clean_2 run284_3.labels_tested run284_3.labels_ok [1, 2, 3, 1, 3, 2]
      2 0 1

/-- The line `12o*3132` on the host 2. -/
def line285_0 : List (Word.Point 4) := [.photon 1, .photon 2, .unit, .external, .photon 3, .photon 1, .photon 3, .photon 2]
/-- **The value of this line in the factor `pauli [1, 2, 3, 1, 3, 2] place 2 j 1 k 0`**, from its run. -/
theorem value285_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line285_0.map toLinePoint) ++ run285_0.par_0.ls)) : HostLabels) *
        labelValue d run285_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex true [1, 2, 3, 1, 3, 2] 2
        1 0) line285_0 :=
  pauli_line (M := Host2.products) (P := run285_0.par_0) (T := run285_0.table)
      (ps := run285_0.parts) (i := 1) (j := 2) (e := 4) (FY := run285_0.FY) (FX := run285_0.FX)
      (qs := run285_0.labels) (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) rfl
      run285_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run285_0.reg_zero
      run285_0.tested (by decide +kernel) run285_0.entry_1 run285_0.entry_2 run285_0.entry_4
      run285_0.clean_1 run285_0.clean_2 run285_0.labels_tested run285_0.labels_ok [1, 2, 3, 1, 3, 2]
      2 1 0

/-- The line `1o2*3132` on the host 2. -/
def line285_1 : List (Word.Point 4) := [.photon 1, .unit, .photon 2, .external, .photon 3, .photon 1, .photon 3, .photon 2]
/-- **The value of this line in the factor `pauli [1, 2, 3, 1, 3, 2] place 2 j 1 k 0`**, from its run. -/
theorem value285_1 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line285_1.map toLinePoint) ++ run285_1.par_0.ls)) : HostLabels) *
        labelValue d run285_1.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex true [1, 2, 3, 1, 3, 2] 2
        1 0) line285_1 :=
  pauli_line (M := Host2.products) (P := run285_1.par_0) (T := run285_1.table)
      (ps := run285_1.parts) (i := 1) (j := 2) (e := 4) (FY := run285_1.FY) (FX := run285_1.FX)
      (qs := run285_1.labels) (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) rfl
      run285_1.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run285_1.reg_zero
      run285_1.tested (by decide +kernel) run285_1.entry_1 run285_1.entry_2 run285_1.entry_4
      run285_1.clean_1 run285_1.clean_2 run285_1.labels_tested run285_1.labels_ok [1, 2, 3, 1, 3, 2]
      2 1 0

/-- The line `123*132` on the host 2. -/
def line286_0 : List (Word.Point 4) := [.photon 1, .photon 2, .photon 3, .external, .photon 1, .photon 3, .photon 2]
/-- **The value of this line in the factor `pauli [1, 2, 3, 1, 3, 2] place 3 j 0 k 0`**, from its run. -/
theorem value286_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line286_0.map toLinePoint) ++ run286_0.par_0.ls)) : HostLabels) *
        labelValue d run286_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex true [1, 2, 3, 1, 3, 2] 3
        0 0) line286_0 :=
  pauli_line (M := Host2.products) (P := run286_0.par_0) (T := run286_0.table)
      (ps := run286_0.parts) (i := 1) (j := 2) (e := 4) (FY := run286_0.FY) (FX := run286_0.FX)
      (qs := run286_0.labels) (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) rfl
      run286_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run286_0.reg_zero
      run286_0.tested (by decide +kernel) run286_0.entry_1 run286_0.entry_2 run286_0.entry_4
      run286_0.clean_1 run286_0.clean_2 run286_0.labels_tested run286_0.labels_ok [1, 2, 3, 1, 3, 2]
      3 0 0

/-- The line `123*13o2` on the host 2. -/
def line287_0 : List (Word.Point 4) := [.photon 1, .photon 2, .photon 3, .external, .photon 1, .photon 3, .unit, .photon 2]
/-- **The value of this line in the factor `pauli [1, 2, 3, 1, 3, 2] place 3 j 0 k 1`**, from its run. -/
theorem value287_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line287_0.map toLinePoint) ++ run287_0.par_0.ls)) : HostLabels) *
        labelValue d run287_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex true [1, 2, 3, 1, 3, 2] 3
        0 1) line287_0 :=
  pauli_line (M := Host2.products) (P := run287_0.par_0) (T := run287_0.table)
      (ps := run287_0.parts) (i := 1) (j := 2) (e := 4) (FY := run287_0.FY) (FX := run287_0.FX)
      (qs := run287_0.labels) (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) rfl
      run287_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run287_0.reg_zero
      run287_0.tested (by decide +kernel) run287_0.entry_1 run287_0.entry_2 run287_0.entry_4
      run287_0.clean_1 run287_0.clean_2 run287_0.labels_tested run287_0.labels_ok [1, 2, 3, 1, 3, 2]
      3 0 1

/-- The line `123*1o32` on the host 2. -/
def line287_1 : List (Word.Point 4) := [.photon 1, .photon 2, .photon 3, .external, .photon 1, .unit, .photon 3, .photon 2]
/-- **The value of this line in the factor `pauli [1, 2, 3, 1, 3, 2] place 3 j 0 k 1`**, from its run. -/
theorem value287_1 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line287_1.map toLinePoint) ++ run287_1.par_0.ls)) : HostLabels) *
        labelValue d run287_1.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex true [1, 2, 3, 1, 3, 2] 3
        0 1) line287_1 :=
  pauli_line (M := Host2.products) (P := run287_1.par_0) (T := run287_1.table)
      (ps := run287_1.parts) (i := 1) (j := 2) (e := 4) (FY := run287_1.FY) (FX := run287_1.FX)
      (qs := run287_1.labels) (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) rfl
      run287_1.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run287_1.reg_zero
      run287_1.tested (by decide +kernel) run287_1.entry_1 run287_1.entry_2 run287_1.entry_4
      run287_1.clean_1 run287_1.clean_2 run287_1.labels_tested run287_1.labels_ok [1, 2, 3, 1, 3, 2]
      3 0 1

/-- The line `123*o132` on the host 2. -/
def line287_2 : List (Word.Point 4) := [.photon 1, .photon 2, .photon 3, .external, .unit, .photon 1, .photon 3, .photon 2]
/-- **The value of this line in the factor `pauli [1, 2, 3, 1, 3, 2] place 3 j 0 k 1`**, from its run. -/
theorem value287_2 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line287_2.map toLinePoint) ++ run287_2.par_0.ls)) : HostLabels) *
        labelValue d run287_2.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex true [1, 2, 3, 1, 3, 2] 3
        0 1) line287_2 :=
  pauli_line (M := Host2.products) (P := run287_2.par_0) (T := run287_2.table)
      (ps := run287_2.parts) (i := 1) (j := 2) (e := 4) (FY := run287_2.FY) (FX := run287_2.FX)
      (qs := run287_2.labels) (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) rfl
      run287_2.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run287_2.reg_zero
      run287_2.tested (by decide +kernel) run287_2.entry_1 run287_2.entry_2 run287_2.entry_4
      run287_2.clean_1 run287_2.clean_2 run287_2.labels_tested run287_2.labels_ok [1, 2, 3, 1, 3, 2]
      3 0 1

/-- The line `123o*132` on the host 2. -/
def line288_0 : List (Word.Point 4) := [.photon 1, .photon 2, .photon 3, .unit, .external, .photon 1, .photon 3, .photon 2]
/-- **The value of this line in the factor `pauli [1, 2, 3, 1, 3, 2] place 3 j 1 k 0`**, from its run. -/
theorem value288_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line288_0.map toLinePoint) ++ run288_0.par_0.ls)) : HostLabels) *
        labelValue d run288_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex true [1, 2, 3, 1, 3, 2] 3
        1 0) line288_0 :=
  pauli_line (M := Host2.products) (P := run288_0.par_0) (T := run288_0.table)
      (ps := run288_0.parts) (i := 1) (j := 2) (e := 4) (FY := run288_0.FY) (FX := run288_0.FX)
      (qs := run288_0.labels) (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) rfl
      run288_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run288_0.reg_zero
      run288_0.tested (by decide +kernel) run288_0.entry_1 run288_0.entry_2 run288_0.entry_4
      run288_0.clean_1 run288_0.clean_2 run288_0.labels_tested run288_0.labels_ok [1, 2, 3, 1, 3, 2]
      3 1 0

/-- The line `12o3*132` on the host 2. -/
def line288_1 : List (Word.Point 4) := [.photon 1, .photon 2, .unit, .photon 3, .external, .photon 1, .photon 3, .photon 2]
/-- **The value of this line in the factor `pauli [1, 2, 3, 1, 3, 2] place 3 j 1 k 0`**, from its run. -/
theorem value288_1 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line288_1.map toLinePoint) ++ run288_1.par_0.ls)) : HostLabels) *
        labelValue d run288_1.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex true [1, 2, 3, 1, 3, 2] 3
        1 0) line288_1 :=
  pauli_line (M := Host2.products) (P := run288_1.par_0) (T := run288_1.table)
      (ps := run288_1.parts) (i := 1) (j := 2) (e := 4) (FY := run288_1.FY) (FX := run288_1.FX)
      (qs := run288_1.labels) (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) rfl
      run288_1.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run288_1.reg_zero
      run288_1.tested (by decide +kernel) run288_1.entry_1 run288_1.entry_2 run288_1.entry_4
      run288_1.clean_1 run288_1.clean_2 run288_1.labels_tested run288_1.labels_ok [1, 2, 3, 1, 3, 2]
      3 1 0

/-- The line `1o23*132` on the host 2. -/
def line288_2 : List (Word.Point 4) := [.photon 1, .unit, .photon 2, .photon 3, .external, .photon 1, .photon 3, .photon 2]
/-- **The value of this line in the factor `pauli [1, 2, 3, 1, 3, 2] place 3 j 1 k 0`**, from its run. -/
theorem value288_2 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line288_2.map toLinePoint) ++ run288_2.par_0.ls)) : HostLabels) *
        labelValue d run288_2.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex true [1, 2, 3, 1, 3, 2] 3
        1 0) line288_2 :=
  pauli_line (M := Host2.products) (P := run288_2.par_0) (T := run288_2.table)
      (ps := run288_2.parts) (i := 1) (j := 2) (e := 4) (FY := run288_2.FY) (FX := run288_2.FX)
      (qs := run288_2.labels) (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) rfl
      run288_2.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run288_2.reg_zero
      run288_2.tested (by decide +kernel) run288_2.entry_1 run288_2.entry_2 run288_2.entry_4
      run288_2.clean_1 run288_2.clean_2 run288_2.labels_tested run288_2.labels_ok [1, 2, 3, 1, 3, 2]
      3 1 0

/-- The line `1231*32` on the host 2. -/
def line289_0 : List (Word.Point 4) := [.photon 1, .photon 2, .photon 3, .photon 1, .external, .photon 3, .photon 2]
/-- **The value of this line in the factor `pauli [1, 2, 3, 1, 3, 2] place 4 j 0 k 0`**, from its run. -/
theorem value289_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line289_0.map toLinePoint) ++ run289_0.par_0.ls)) : HostLabels) *
        labelValue d run289_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex true [1, 2, 3, 1, 3, 2] 4
        0 0) line289_0 :=
  pauli_line (M := Host2.products) (P := run289_0.par_0) (T := run289_0.table)
      (ps := run289_0.parts) (i := 1) (j := 2) (e := 4) (FY := run289_0.FY) (FX := run289_0.FX)
      (qs := run289_0.labels) (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) rfl
      run289_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run289_0.reg_zero
      run289_0.tested (by decide +kernel) run289_0.entry_1 run289_0.entry_2 run289_0.entry_4
      run289_0.clean_1 run289_0.clean_2 run289_0.labels_tested run289_0.labels_ok [1, 2, 3, 1, 3, 2]
      4 0 0

/-- The line `1231*3o2` on the host 2. -/
def line290_0 : List (Word.Point 4) := [.photon 1, .photon 2, .photon 3, .photon 1, .external, .photon 3, .unit, .photon 2]
/-- **The value of this line in the factor `pauli [1, 2, 3, 1, 3, 2] place 4 j 0 k 1`**, from its run. -/
theorem value290_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line290_0.map toLinePoint) ++ run290_0.par_0.ls)) : HostLabels) *
        labelValue d run290_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex true [1, 2, 3, 1, 3, 2] 4
        0 1) line290_0 :=
  pauli_line (M := Host2.products) (P := run290_0.par_0) (T := run290_0.table)
      (ps := run290_0.parts) (i := 1) (j := 2) (e := 4) (FY := run290_0.FY) (FX := run290_0.FX)
      (qs := run290_0.labels) (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) rfl
      run290_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run290_0.reg_zero
      run290_0.tested (by decide +kernel) run290_0.entry_1 run290_0.entry_2 run290_0.entry_4
      run290_0.clean_1 run290_0.clean_2 run290_0.labels_tested run290_0.labels_ok [1, 2, 3, 1, 3, 2]
      4 0 1

/-- The line `1231*o32` on the host 2. -/
def line290_1 : List (Word.Point 4) := [.photon 1, .photon 2, .photon 3, .photon 1, .external, .unit, .photon 3, .photon 2]
/-- **The value of this line in the factor `pauli [1, 2, 3, 1, 3, 2] place 4 j 0 k 1`**, from its run. -/
theorem value290_1 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line290_1.map toLinePoint) ++ run290_1.par_0.ls)) : HostLabels) *
        labelValue d run290_1.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex true [1, 2, 3, 1, 3, 2] 4
        0 1) line290_1 :=
  pauli_line (M := Host2.products) (P := run290_1.par_0) (T := run290_1.table)
      (ps := run290_1.parts) (i := 1) (j := 2) (e := 4) (FY := run290_1.FY) (FX := run290_1.FX)
      (qs := run290_1.labels) (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) rfl
      run290_1.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run290_1.reg_zero
      run290_1.tested (by decide +kernel) run290_1.entry_1 run290_1.entry_2 run290_1.entry_4
      run290_1.clean_1 run290_1.clean_2 run290_1.labels_tested run290_1.labels_ok [1, 2, 3, 1, 3, 2]
      4 0 1

end QED.FourLoop.GroupV.FactorRuns
