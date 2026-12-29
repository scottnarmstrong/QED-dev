/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.TraceLabels.HostData
public import QED.FourLoop.GroupV.TraceLabels.FactorLines
public import QED.FourLoop.GroupV.FactorRuns.Runs14

/-!
# Values of the lines of factors from their runs, part 14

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

/-- The line `12332o*1` on the host 1. -/
def line250_0 : List (Word.Point 4) := [.photon 1, .photon 2, .photon 3, .photon 3, .photon 2, .unit, .external, .photon 1]
/-- **The value of this line in the factor `pauli [1, 2, 3, 3, 2, 1] place 5 j 1 k 0`**, from its run. -/
theorem value250_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host1.num (line250_0.map toLinePoint) ++ run250_0.par_0.ls)) : HostLabels) *
        labelValue d run250_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 1) (hostDots 1) d (.vertex true [1, 2, 3, 3, 2, 1] 5
        1 0) line250_0 :=
  pauli_line (M := Host1.products) (P := run250_0.par_0) (T := run250_0.table)
      (ps := run250_0.parts) (i := 1) (j := 2) (e := 4) (FY := run250_0.FY) (FX := run250_0.FX)
      (qs := run250_0.labels) (Host1.matches_num d) (hostPhotons_spec 1).1 (by decide +kernel) rfl
      run250_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run250_0.reg_zero
      run250_0.tested (by decide +kernel) run250_0.entry_1 run250_0.entry_2 run250_0.entry_4
      run250_0.clean_1 run250_0.clean_2 run250_0.labels_tested run250_0.labels_ok [1, 2, 3, 3, 2, 1]
      5 1 0

/-- The line `1233o2*1` on the host 1. -/
def line250_1 : List (Word.Point 4) := [.photon 1, .photon 2, .photon 3, .photon 3, .unit, .photon 2, .external, .photon 1]
/-- **The value of this line in the factor `pauli [1, 2, 3, 3, 2, 1] place 5 j 1 k 0`**, from its run. -/
theorem value250_1 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host1.num (line250_1.map toLinePoint) ++ run250_1.par_0.ls)) : HostLabels) *
        labelValue d run250_1.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 1) (hostDots 1) d (.vertex true [1, 2, 3, 3, 2, 1] 5
        1 0) line250_1 :=
  pauli_line (M := Host1.products) (P := run250_1.par_0) (T := run250_1.table)
      (ps := run250_1.parts) (i := 1) (j := 2) (e := 4) (FY := run250_1.FY) (FX := run250_1.FX)
      (qs := run250_1.labels) (Host1.matches_num d) (hostPhotons_spec 1).1 (by decide +kernel) rfl
      run250_1.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run250_1.reg_zero
      run250_1.tested (by decide +kernel) run250_1.entry_1 run250_1.entry_2 run250_1.entry_4
      run250_1.clean_1 run250_1.clean_2 run250_1.labels_tested run250_1.labels_ok [1, 2, 3, 3, 2, 1]
      5 1 0

/-- The line `123o32*1` on the host 1. -/
def line250_2 : List (Word.Point 4) := [.photon 1, .photon 2, .photon 3, .unit, .photon 3, .photon 2, .external, .photon 1]
/-- **The value of this line in the factor `pauli [1, 2, 3, 3, 2, 1] place 5 j 1 k 0`**, from its run. -/
theorem value250_2 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host1.num (line250_2.map toLinePoint) ++ run250_2.par_0.ls)) : HostLabels) *
        labelValue d run250_2.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 1) (hostDots 1) d (.vertex true [1, 2, 3, 3, 2, 1] 5
        1 0) line250_2 :=
  pauli_line (M := Host1.products) (P := run250_2.par_0) (T := run250_2.table)
      (ps := run250_2.parts) (i := 1) (j := 2) (e := 4) (FY := run250_2.FY) (FX := run250_2.FX)
      (qs := run250_2.labels) (Host1.matches_num d) (hostPhotons_spec 1).1 (by decide +kernel) rfl
      run250_2.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run250_2.reg_zero
      run250_2.tested (by decide +kernel) run250_2.entry_1 run250_2.entry_2 run250_2.entry_4
      run250_2.clean_1 run250_2.clean_2 run250_2.labels_tested run250_2.labels_ok [1, 2, 3, 3, 2, 1]
      5 1 0

/-- The line `12o332*1` on the host 1. -/
def line250_3 : List (Word.Point 4) := [.photon 1, .photon 2, .unit, .photon 3, .photon 3, .photon 2, .external, .photon 1]
/-- **The value of this line in the factor `pauli [1, 2, 3, 3, 2, 1] place 5 j 1 k 0`**, from its run. -/
theorem value250_3 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host1.num (line250_3.map toLinePoint) ++ run250_3.par_0.ls)) : HostLabels) *
        labelValue d run250_3.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 1) (hostDots 1) d (.vertex true [1, 2, 3, 3, 2, 1] 5
        1 0) line250_3 :=
  pauli_line (M := Host1.products) (P := run250_3.par_0) (T := run250_3.table)
      (ps := run250_3.parts) (i := 1) (j := 2) (e := 4) (FY := run250_3.FY) (FX := run250_3.FX)
      (qs := run250_3.labels) (Host1.matches_num d) (hostPhotons_spec 1).1 (by decide +kernel) rfl
      run250_3.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run250_3.reg_zero
      run250_3.tested (by decide +kernel) run250_3.entry_1 run250_3.entry_2 run250_3.entry_4
      run250_3.clean_1 run250_3.clean_2 run250_3.labels_tested run250_3.labels_ok [1, 2, 3, 3, 2, 1]
      5 1 0

/-- The line `1o2332*1` on the host 1. -/
def line250_4 : List (Word.Point 4) := [.photon 1, .unit, .photon 2, .photon 3, .photon 3, .photon 2, .external, .photon 1]
/-- **The value of this line in the factor `pauli [1, 2, 3, 3, 2, 1] place 5 j 1 k 0`**, from its run. -/
theorem value250_4 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host1.num (line250_4.map toLinePoint) ++ run250_4.par_0.ls)) : HostLabels) *
        labelValue d run250_4.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 1) (hostDots 1) d (.vertex true [1, 2, 3, 3, 2, 1] 5
        1 0) line250_4 :=
  pauli_line (M := Host1.products) (P := run250_4.par_0) (T := run250_4.table)
      (ps := run250_4.parts) (i := 1) (j := 2) (e := 4) (FY := run250_4.FY) (FX := run250_4.FX)
      (qs := run250_4.labels) (Host1.matches_num d) (hostPhotons_spec 1).1 (by decide +kernel) rfl
      run250_4.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run250_4.reg_zero
      run250_4.tested (by decide +kernel) run250_4.entry_1 run250_4.entry_2 run250_4.entry_4
      run250_4.clean_1 run250_4.clean_2 run250_4.labels_tested run250_4.labels_ok [1, 2, 3, 3, 2, 1]
      5 1 0

/-- The line `00` on the host 2. -/
def line251_0 : List (Word.Point 4) := [.photon 0, .photon 0]
/-- **The value of this line in the factor `mass [0, 0] j 0`**, from its run. -/
theorem value251_0 (d : ℝ) :
    (monomial (baseExponents [0]
        (lineNos Host2.num (line251_0.map toLinePoint) ++ run251_0.par_0.ls)) : HostLabels) *
        labelValue d run251_0.r_2 =
      ((16 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.mass [0, 0] 0) line251_0 :=
  mass_line (M := Host2.products) (P := run251_0.par_0) (T := run251_0.table) (ps := run251_0.parts)
      (rs := [(1, run251_0.FY)]) (qs := run251_0.labels) (e := 2) (Host2.matches_num d)
      (hostPhotons_spec 2).1 (by decide +kernel) rfl run251_0.gram_ok (by decide +kernel)
      run251_0.reg_zero run251_0.tested (by decide +kernel)
      ⟨⟨_, by rw [run251_0.entry_1]; exact run251_0.clean_1⟩, trivial⟩ run251_0.labels_tested
      run251_0.labels_ok run251_0.entry_2 [0, 0] 0

/-- The line `123132` on the host 2. -/
def line252_0 : List (Word.Point 4) := [.photon 1, .photon 2, .photon 3, .photon 1, .photon 3, .photon 2]
/-- **The value of this line in the factor `mass [1, 2, 3, 1, 3, 2] j 0`**, from its run. -/
theorem value252_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line252_0.map toLinePoint) ++ run252_0.par_0.ls)) : HostLabels) *
        labelValue d run252_0.r_2 =
      ((16 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.mass [1, 2, 3, 1, 3, 2] 0)
        line252_0 :=
  mass_line (M := Host2.products) (P := run252_0.par_0) (T := run252_0.table) (ps := run252_0.parts)
      (rs := [(1, run252_0.FY)]) (qs := run252_0.labels) (e := 2) (Host2.matches_num d)
      (hostPhotons_spec 2).1 (by decide +kernel) rfl run252_0.gram_ok (by decide +kernel)
      run252_0.reg_zero run252_0.tested (by decide +kernel)
      ⟨⟨_, by rw [run252_0.entry_1]; exact run252_0.clean_1⟩, trivial⟩ run252_0.labels_tested
      run252_0.labels_ok run252_0.entry_2 [1, 2, 3, 1, 3, 2] 0

/-- The line `123312` on the host 2. -/
def line253_0 : List (Word.Point 4) := [.photon 1, .photon 2, .photon 3, .photon 3, .photon 1, .photon 2]
/-- **The value of this line in the factor `mass [1, 2, 3, 3, 1, 2] j 0`**, from its run. -/
theorem value253_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line253_0.map toLinePoint) ++ run253_0.par_0.ls)) : HostLabels) *
        labelValue d run253_0.r_2 =
      ((16 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.mass [1, 2, 3, 3, 1, 2] 0)
        line253_0 :=
  mass_line (M := Host2.products) (P := run253_0.par_0) (T := run253_0.table) (ps := run253_0.parts)
      (rs := [(1, run253_0.FY)]) (qs := run253_0.labels) (e := 2) (Host2.matches_num d)
      (hostPhotons_spec 2).1 (by decide +kernel) rfl run253_0.gram_ok (by decide +kernel)
      run253_0.reg_zero run253_0.tested (by decide +kernel)
      ⟨⟨_, by rw [run253_0.entry_1]; exact run253_0.clean_1⟩, trivial⟩ run253_0.labels_tested
      run253_0.labels_ok run253_0.entry_2 [1, 2, 3, 3, 1, 2] 0

/-- The line `213132` on the host 2. -/
def line254_0 : List (Word.Point 4) := [.photon 2, .photon 1, .photon 3, .photon 1, .photon 3, .photon 2]
/-- **The value of this line in the factor `mass [2, 1, 3, 1, 3, 2] j 0`**, from its run. -/
theorem value254_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line254_0.map toLinePoint) ++ run254_0.par_0.ls)) : HostLabels) *
        labelValue d run254_0.r_2 =
      ((16 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.mass [2, 1, 3, 1, 3, 2] 0)
        line254_0 :=
  mass_line (M := Host2.products) (P := run254_0.par_0) (T := run254_0.table) (ps := run254_0.parts)
      (rs := [(1, run254_0.FY)]) (qs := run254_0.labels) (e := 2) (Host2.matches_num d)
      (hostPhotons_spec 2).1 (by decide +kernel) rfl run254_0.gram_ok (by decide +kernel)
      run254_0.reg_zero run254_0.tested (by decide +kernel)
      ⟨⟨_, by rw [run254_0.entry_1]; exact run254_0.clean_1⟩, trivial⟩ run254_0.labels_tested
      run254_0.labels_ok run254_0.entry_2 [2, 1, 3, 1, 3, 2] 0

/-- The line `231321` on the host 2. -/
def line255_0 : List (Word.Point 4) := [.photon 2, .photon 3, .photon 1, .photon 3, .photon 2, .photon 1]
/-- **The value of this line in the factor `mass [2, 3, 1, 3, 2, 1] j 0`**, from its run. -/
theorem value255_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line255_0.map toLinePoint) ++ run255_0.par_0.ls)) : HostLabels) *
        labelValue d run255_0.r_2 =
      ((16 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.mass [2, 3, 1, 3, 2, 1] 0)
        line255_0 :=
  mass_line (M := Host2.products) (P := run255_0.par_0) (T := run255_0.table) (ps := run255_0.parts)
      (rs := [(1, run255_0.FY)]) (qs := run255_0.labels) (e := 2) (Host2.matches_num d)
      (hostPhotons_spec 2).1 (by decide +kernel) rfl run255_0.gram_ok (by decide +kernel)
      run255_0.reg_zero run255_0.tested (by decide +kernel)
      ⟨⟨_, by rw [run255_0.entry_1]; exact run255_0.clean_1⟩, trivial⟩ run255_0.labels_tested
      run255_0.labels_ok run255_0.entry_2 [2, 3, 1, 3, 2, 1] 0

/-- The line `0*0` on the host 2. -/
def line256_0 : List (Word.Point 4) := [.photon 0, .external, .photon 0]
/-- **The value of this line in the factor `charge [0, 0] place 1 j 0 k 0`**, from its run. -/
theorem value256_0 (d : ℝ) :
    (monomial (baseExponents [0]
        (lineNos Host2.num (line256_0.map toLinePoint) ++ run256_0.par_0.ls)) : HostLabels) *
        labelValue d run256_0.r_2 =
      ((16 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex false [0, 0] 1 0 0)
        line256_0 :=
  charge_line (M := Host2.products) (P := run256_0.par_0) (T := run256_0.table)
      (ps := run256_0.parts) (rs := [(1, run256_0.FY)]) (qs := run256_0.labels) (e := 2)
      (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) (by decide) rfl
      run256_0.gram_ok (by decide +kernel) run256_0.reg_zero run256_0.tested (by decide +kernel)
      ⟨⟨_, by rw [run256_0.entry_1]; exact run256_0.clean_1⟩, trivial⟩ run256_0.labels_tested
      run256_0.labels_ok run256_0.entry_2 [0, 0] 1 0 0

/-- The line `1*23132` on the host 2. -/
def line257_0 : List (Word.Point 4) := [.photon 1, .external, .photon 2, .photon 3, .photon 1, .photon 3, .photon 2]
/-- **The value of this line in the factor `charge [1, 2, 3, 1, 3, 2] place 1 j 0 k 0`**, from its run. -/
theorem value257_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line257_0.map toLinePoint) ++ run257_0.par_0.ls)) : HostLabels) *
        labelValue d run257_0.r_2 =
      ((16 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex false [1, 2, 3, 1, 3, 2] 1
        0 0) line257_0 :=
  charge_line (M := Host2.products) (P := run257_0.par_0) (T := run257_0.table)
      (ps := run257_0.parts) (rs := [(1, run257_0.FY)]) (qs := run257_0.labels) (e := 2)
      (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) (by decide) rfl
      run257_0.gram_ok (by decide +kernel) run257_0.reg_zero run257_0.tested (by decide +kernel)
      ⟨⟨_, by rw [run257_0.entry_1]; exact run257_0.clean_1⟩, trivial⟩ run257_0.labels_tested
      run257_0.labels_ok run257_0.entry_2 [1, 2, 3, 1, 3, 2] 1 0 0

/-- The line `12*3132` on the host 2. -/
def line258_0 : List (Word.Point 4) := [.photon 1, .photon 2, .external, .photon 3, .photon 1, .photon 3, .photon 2]
/-- **The value of this line in the factor `charge [1, 2, 3, 1, 3, 2] place 2 j 0 k 0`**, from its run. -/
theorem value258_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line258_0.map toLinePoint) ++ run258_0.par_0.ls)) : HostLabels) *
        labelValue d run258_0.r_2 =
      ((16 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex false [1, 2, 3, 1, 3, 2] 2
        0 0) line258_0 :=
  charge_line (M := Host2.products) (P := run258_0.par_0) (T := run258_0.table)
      (ps := run258_0.parts) (rs := [(1, run258_0.FY)]) (qs := run258_0.labels) (e := 2)
      (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) (by decide) rfl
      run258_0.gram_ok (by decide +kernel) run258_0.reg_zero run258_0.tested (by decide +kernel)
      ⟨⟨_, by rw [run258_0.entry_1]; exact run258_0.clean_1⟩, trivial⟩ run258_0.labels_tested
      run258_0.labels_ok run258_0.entry_2 [1, 2, 3, 1, 3, 2] 2 0 0

/-- The line `123*132` on the host 2. -/
def line259_0 : List (Word.Point 4) := [.photon 1, .photon 2, .photon 3, .external, .photon 1, .photon 3, .photon 2]
/-- **The value of this line in the factor `charge [1, 2, 3, 1, 3, 2] place 3 j 0 k 0`**, from its run. -/
theorem value259_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line259_0.map toLinePoint) ++ run259_0.par_0.ls)) : HostLabels) *
        labelValue d run259_0.r_2 =
      ((16 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex false [1, 2, 3, 1, 3, 2] 3
        0 0) line259_0 :=
  charge_line (M := Host2.products) (P := run259_0.par_0) (T := run259_0.table)
      (ps := run259_0.parts) (rs := [(1, run259_0.FY)]) (qs := run259_0.labels) (e := 2)
      (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) (by decide) rfl
      run259_0.gram_ok (by decide +kernel) run259_0.reg_zero run259_0.tested (by decide +kernel)
      ⟨⟨_, by rw [run259_0.entry_1]; exact run259_0.clean_1⟩, trivial⟩ run259_0.labels_tested
      run259_0.labels_ok run259_0.entry_2 [1, 2, 3, 1, 3, 2] 3 0 0

/-- The line `1231*32` on the host 2. -/
def line260_0 : List (Word.Point 4) := [.photon 1, .photon 2, .photon 3, .photon 1, .external, .photon 3, .photon 2]
/-- **The value of this line in the factor `charge [1, 2, 3, 1, 3, 2] place 4 j 0 k 0`**, from its run. -/
theorem value260_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line260_0.map toLinePoint) ++ run260_0.par_0.ls)) : HostLabels) *
        labelValue d run260_0.r_2 =
      ((16 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex false [1, 2, 3, 1, 3, 2] 4
        0 0) line260_0 :=
  charge_line (M := Host2.products) (P := run260_0.par_0) (T := run260_0.table)
      (ps := run260_0.parts) (rs := [(1, run260_0.FY)]) (qs := run260_0.labels) (e := 2)
      (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) (by decide) rfl
      run260_0.gram_ok (by decide +kernel) run260_0.reg_zero run260_0.tested (by decide +kernel)
      ⟨⟨_, by rw [run260_0.entry_1]; exact run260_0.clean_1⟩, trivial⟩ run260_0.labels_tested
      run260_0.labels_ok run260_0.entry_2 [1, 2, 3, 1, 3, 2] 4 0 0

/-- The line `12313*2` on the host 2. -/
def line261_0 : List (Word.Point 4) := [.photon 1, .photon 2, .photon 3, .photon 1, .photon 3, .external, .photon 2]
/-- **The value of this line in the factor `charge [1, 2, 3, 1, 3, 2] place 5 j 0 k 0`**, from its run. -/
theorem value261_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line261_0.map toLinePoint) ++ run261_0.par_0.ls)) : HostLabels) *
        labelValue d run261_0.r_2 =
      ((16 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex false [1, 2, 3, 1, 3, 2] 5
        0 0) line261_0 :=
  charge_line (M := Host2.products) (P := run261_0.par_0) (T := run261_0.table)
      (ps := run261_0.parts) (rs := [(1, run261_0.FY)]) (qs := run261_0.labels) (e := 2)
      (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) (by decide) rfl
      run261_0.gram_ok (by decide +kernel) run261_0.reg_zero run261_0.tested (by decide +kernel)
      ⟨⟨_, by rw [run261_0.entry_1]; exact run261_0.clean_1⟩, trivial⟩ run261_0.labels_tested
      run261_0.labels_ok run261_0.entry_2 [1, 2, 3, 1, 3, 2] 5 0 0

/-- The line `1*23312` on the host 2. -/
def line262_0 : List (Word.Point 4) := [.photon 1, .external, .photon 2, .photon 3, .photon 3, .photon 1, .photon 2]
/-- **The value of this line in the factor `charge [1, 2, 3, 3, 1, 2] place 1 j 0 k 0`**, from its run. -/
theorem value262_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line262_0.map toLinePoint) ++ run262_0.par_0.ls)) : HostLabels) *
        labelValue d run262_0.r_2 =
      ((16 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex false [1, 2, 3, 3, 1, 2] 1
        0 0) line262_0 :=
  charge_line (M := Host2.products) (P := run262_0.par_0) (T := run262_0.table)
      (ps := run262_0.parts) (rs := [(1, run262_0.FY)]) (qs := run262_0.labels) (e := 2)
      (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) (by decide) rfl
      run262_0.gram_ok (by decide +kernel) run262_0.reg_zero run262_0.tested (by decide +kernel)
      ⟨⟨_, by rw [run262_0.entry_1]; exact run262_0.clean_1⟩, trivial⟩ run262_0.labels_tested
      run262_0.labels_ok run262_0.entry_2 [1, 2, 3, 3, 1, 2] 1 0 0

/-- The line `12*3312` on the host 2. -/
def line263_0 : List (Word.Point 4) := [.photon 1, .photon 2, .external, .photon 3, .photon 3, .photon 1, .photon 2]
/-- **The value of this line in the factor `charge [1, 2, 3, 3, 1, 2] place 2 j 0 k 0`**, from its run. -/
theorem value263_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line263_0.map toLinePoint) ++ run263_0.par_0.ls)) : HostLabels) *
        labelValue d run263_0.r_2 =
      ((16 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex false [1, 2, 3, 3, 1, 2] 2
        0 0) line263_0 :=
  charge_line (M := Host2.products) (P := run263_0.par_0) (T := run263_0.table)
      (ps := run263_0.parts) (rs := [(1, run263_0.FY)]) (qs := run263_0.labels) (e := 2)
      (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) (by decide) rfl
      run263_0.gram_ok (by decide +kernel) run263_0.reg_zero run263_0.tested (by decide +kernel)
      ⟨⟨_, by rw [run263_0.entry_1]; exact run263_0.clean_1⟩, trivial⟩ run263_0.labels_tested
      run263_0.labels_ok run263_0.entry_2 [1, 2, 3, 3, 1, 2] 2 0 0

/-- The line `123*312` on the host 2. -/
def line264_0 : List (Word.Point 4) := [.photon 1, .photon 2, .photon 3, .external, .photon 3, .photon 1, .photon 2]
/-- **The value of this line in the factor `charge [1, 2, 3, 3, 1, 2] place 3 j 0 k 0`**, from its run. -/
theorem value264_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line264_0.map toLinePoint) ++ run264_0.par_0.ls)) : HostLabels) *
        labelValue d run264_0.r_2 =
      ((16 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex false [1, 2, 3, 3, 1, 2] 3
        0 0) line264_0 :=
  charge_line (M := Host2.products) (P := run264_0.par_0) (T := run264_0.table)
      (ps := run264_0.parts) (rs := [(1, run264_0.FY)]) (qs := run264_0.labels) (e := 2)
      (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) (by decide) rfl
      run264_0.gram_ok (by decide +kernel) run264_0.reg_zero run264_0.tested (by decide +kernel)
      ⟨⟨_, by rw [run264_0.entry_1]; exact run264_0.clean_1⟩, trivial⟩ run264_0.labels_tested
      run264_0.labels_ok run264_0.entry_2 [1, 2, 3, 3, 1, 2] 3 0 0

/-- The line `1233*12` on the host 2. -/
def line265_0 : List (Word.Point 4) := [.photon 1, .photon 2, .photon 3, .photon 3, .external, .photon 1, .photon 2]
/-- **The value of this line in the factor `charge [1, 2, 3, 3, 1, 2] place 4 j 0 k 0`**, from its run. -/
theorem value265_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line265_0.map toLinePoint) ++ run265_0.par_0.ls)) : HostLabels) *
        labelValue d run265_0.r_2 =
      ((16 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex false [1, 2, 3, 3, 1, 2] 4
        0 0) line265_0 :=
  charge_line (M := Host2.products) (P := run265_0.par_0) (T := run265_0.table)
      (ps := run265_0.parts) (rs := [(1, run265_0.FY)]) (qs := run265_0.labels) (e := 2)
      (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) (by decide) rfl
      run265_0.gram_ok (by decide +kernel) run265_0.reg_zero run265_0.tested (by decide +kernel)
      ⟨⟨_, by rw [run265_0.entry_1]; exact run265_0.clean_1⟩, trivial⟩ run265_0.labels_tested
      run265_0.labels_ok run265_0.entry_2 [1, 2, 3, 3, 1, 2] 4 0 0

/-- The line `12331*2` on the host 2. -/
def line266_0 : List (Word.Point 4) := [.photon 1, .photon 2, .photon 3, .photon 3, .photon 1, .external, .photon 2]
/-- **The value of this line in the factor `charge [1, 2, 3, 3, 1, 2] place 5 j 0 k 0`**, from its run. -/
theorem value266_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line266_0.map toLinePoint) ++ run266_0.par_0.ls)) : HostLabels) *
        labelValue d run266_0.r_2 =
      ((16 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex false [1, 2, 3, 3, 1, 2] 5
        0 0) line266_0 :=
  charge_line (M := Host2.products) (P := run266_0.par_0) (T := run266_0.table)
      (ps := run266_0.parts) (rs := [(1, run266_0.FY)]) (qs := run266_0.labels) (e := 2)
      (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) (by decide) rfl
      run266_0.gram_ok (by decide +kernel) run266_0.reg_zero run266_0.tested (by decide +kernel)
      ⟨⟨_, by rw [run266_0.entry_1]; exact run266_0.clean_1⟩, trivial⟩ run266_0.labels_tested
      run266_0.labels_ok run266_0.entry_2 [1, 2, 3, 3, 1, 2] 5 0 0

/-- The line `2*13132` on the host 2. -/
def line267_0 : List (Word.Point 4) := [.photon 2, .external, .photon 1, .photon 3, .photon 1, .photon 3, .photon 2]
/-- **The value of this line in the factor `charge [2, 1, 3, 1, 3, 2] place 1 j 0 k 0`**, from its run. -/
theorem value267_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line267_0.map toLinePoint) ++ run267_0.par_0.ls)) : HostLabels) *
        labelValue d run267_0.r_2 =
      ((16 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex false [2, 1, 3, 1, 3, 2] 1
        0 0) line267_0 :=
  charge_line (M := Host2.products) (P := run267_0.par_0) (T := run267_0.table)
      (ps := run267_0.parts) (rs := [(1, run267_0.FY)]) (qs := run267_0.labels) (e := 2)
      (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) (by decide) rfl
      run267_0.gram_ok (by decide +kernel) run267_0.reg_zero run267_0.tested (by decide +kernel)
      ⟨⟨_, by rw [run267_0.entry_1]; exact run267_0.clean_1⟩, trivial⟩ run267_0.labels_tested
      run267_0.labels_ok run267_0.entry_2 [2, 1, 3, 1, 3, 2] 1 0 0

/-- The line `21*3132` on the host 2. -/
def line268_0 : List (Word.Point 4) := [.photon 2, .photon 1, .external, .photon 3, .photon 1, .photon 3, .photon 2]
/-- **The value of this line in the factor `charge [2, 1, 3, 1, 3, 2] place 2 j 0 k 0`**, from its run. -/
theorem value268_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line268_0.map toLinePoint) ++ run268_0.par_0.ls)) : HostLabels) *
        labelValue d run268_0.r_2 =
      ((16 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex false [2, 1, 3, 1, 3, 2] 2
        0 0) line268_0 :=
  charge_line (M := Host2.products) (P := run268_0.par_0) (T := run268_0.table)
      (ps := run268_0.parts) (rs := [(1, run268_0.FY)]) (qs := run268_0.labels) (e := 2)
      (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) (by decide) rfl
      run268_0.gram_ok (by decide +kernel) run268_0.reg_zero run268_0.tested (by decide +kernel)
      ⟨⟨_, by rw [run268_0.entry_1]; exact run268_0.clean_1⟩, trivial⟩ run268_0.labels_tested
      run268_0.labels_ok run268_0.entry_2 [2, 1, 3, 1, 3, 2] 2 0 0

/-- The line `213*132` on the host 2. -/
def line269_0 : List (Word.Point 4) := [.photon 2, .photon 1, .photon 3, .external, .photon 1, .photon 3, .photon 2]
/-- **The value of this line in the factor `charge [2, 1, 3, 1, 3, 2] place 3 j 0 k 0`**, from its run. -/
theorem value269_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line269_0.map toLinePoint) ++ run269_0.par_0.ls)) : HostLabels) *
        labelValue d run269_0.r_2 =
      ((16 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex false [2, 1, 3, 1, 3, 2] 3
        0 0) line269_0 :=
  charge_line (M := Host2.products) (P := run269_0.par_0) (T := run269_0.table)
      (ps := run269_0.parts) (rs := [(1, run269_0.FY)]) (qs := run269_0.labels) (e := 2)
      (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) (by decide) rfl
      run269_0.gram_ok (by decide +kernel) run269_0.reg_zero run269_0.tested (by decide +kernel)
      ⟨⟨_, by rw [run269_0.entry_1]; exact run269_0.clean_1⟩, trivial⟩ run269_0.labels_tested
      run269_0.labels_ok run269_0.entry_2 [2, 1, 3, 1, 3, 2] 3 0 0

/-- The line `2131*32` on the host 2. -/
def line270_0 : List (Word.Point 4) := [.photon 2, .photon 1, .photon 3, .photon 1, .external, .photon 3, .photon 2]
/-- **The value of this line in the factor `charge [2, 1, 3, 1, 3, 2] place 4 j 0 k 0`**, from its run. -/
theorem value270_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line270_0.map toLinePoint) ++ run270_0.par_0.ls)) : HostLabels) *
        labelValue d run270_0.r_2 =
      ((16 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex false [2, 1, 3, 1, 3, 2] 4
        0 0) line270_0 :=
  charge_line (M := Host2.products) (P := run270_0.par_0) (T := run270_0.table)
      (ps := run270_0.parts) (rs := [(1, run270_0.FY)]) (qs := run270_0.labels) (e := 2)
      (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) (by decide) rfl
      run270_0.gram_ok (by decide +kernel) run270_0.reg_zero run270_0.tested (by decide +kernel)
      ⟨⟨_, by rw [run270_0.entry_1]; exact run270_0.clean_1⟩, trivial⟩ run270_0.labels_tested
      run270_0.labels_ok run270_0.entry_2 [2, 1, 3, 1, 3, 2] 4 0 0

/-- The line `21313*2` on the host 2. -/
def line271_0 : List (Word.Point 4) := [.photon 2, .photon 1, .photon 3, .photon 1, .photon 3, .external, .photon 2]
/-- **The value of this line in the factor `charge [2, 1, 3, 1, 3, 2] place 5 j 0 k 0`**, from its run. -/
theorem value271_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line271_0.map toLinePoint) ++ run271_0.par_0.ls)) : HostLabels) *
        labelValue d run271_0.r_2 =
      ((16 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex false [2, 1, 3, 1, 3, 2] 5
        0 0) line271_0 :=
  charge_line (M := Host2.products) (P := run271_0.par_0) (T := run271_0.table)
      (ps := run271_0.parts) (rs := [(1, run271_0.FY)]) (qs := run271_0.labels) (e := 2)
      (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) (by decide) rfl
      run271_0.gram_ok (by decide +kernel) run271_0.reg_zero run271_0.tested (by decide +kernel)
      ⟨⟨_, by rw [run271_0.entry_1]; exact run271_0.clean_1⟩, trivial⟩ run271_0.labels_tested
      run271_0.labels_ok run271_0.entry_2 [2, 1, 3, 1, 3, 2] 5 0 0

/-- The line `2*31321` on the host 2. -/
def line272_0 : List (Word.Point 4) := [.photon 2, .external, .photon 3, .photon 1, .photon 3, .photon 2, .photon 1]
/-- **The value of this line in the factor `charge [2, 3, 1, 3, 2, 1] place 1 j 0 k 0`**, from its run. -/
theorem value272_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line272_0.map toLinePoint) ++ run272_0.par_0.ls)) : HostLabels) *
        labelValue d run272_0.r_2 =
      ((16 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex false [2, 3, 1, 3, 2, 1] 1
        0 0) line272_0 :=
  charge_line (M := Host2.products) (P := run272_0.par_0) (T := run272_0.table)
      (ps := run272_0.parts) (rs := [(1, run272_0.FY)]) (qs := run272_0.labels) (e := 2)
      (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) (by decide) rfl
      run272_0.gram_ok (by decide +kernel) run272_0.reg_zero run272_0.tested (by decide +kernel)
      ⟨⟨_, by rw [run272_0.entry_1]; exact run272_0.clean_1⟩, trivial⟩ run272_0.labels_tested
      run272_0.labels_ok run272_0.entry_2 [2, 3, 1, 3, 2, 1] 1 0 0

/-- The line `23*1321` on the host 2. -/
def line273_0 : List (Word.Point 4) := [.photon 2, .photon 3, .external, .photon 1, .photon 3, .photon 2, .photon 1]
/-- **The value of this line in the factor `charge [2, 3, 1, 3, 2, 1] place 2 j 0 k 0`**, from its run. -/
theorem value273_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line273_0.map toLinePoint) ++ run273_0.par_0.ls)) : HostLabels) *
        labelValue d run273_0.r_2 =
      ((16 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex false [2, 3, 1, 3, 2, 1] 2
        0 0) line273_0 :=
  charge_line (M := Host2.products) (P := run273_0.par_0) (T := run273_0.table)
      (ps := run273_0.parts) (rs := [(1, run273_0.FY)]) (qs := run273_0.labels) (e := 2)
      (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) (by decide) rfl
      run273_0.gram_ok (by decide +kernel) run273_0.reg_zero run273_0.tested (by decide +kernel)
      ⟨⟨_, by rw [run273_0.entry_1]; exact run273_0.clean_1⟩, trivial⟩ run273_0.labels_tested
      run273_0.labels_ok run273_0.entry_2 [2, 3, 1, 3, 2, 1] 2 0 0

/-- The line `231*321` on the host 2. -/
def line274_0 : List (Word.Point 4) := [.photon 2, .photon 3, .photon 1, .external, .photon 3, .photon 2, .photon 1]
/-- **The value of this line in the factor `charge [2, 3, 1, 3, 2, 1] place 3 j 0 k 0`**, from its run. -/
theorem value274_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line274_0.map toLinePoint) ++ run274_0.par_0.ls)) : HostLabels) *
        labelValue d run274_0.r_2 =
      ((16 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex false [2, 3, 1, 3, 2, 1] 3
        0 0) line274_0 :=
  charge_line (M := Host2.products) (P := run274_0.par_0) (T := run274_0.table)
      (ps := run274_0.parts) (rs := [(1, run274_0.FY)]) (qs := run274_0.labels) (e := 2)
      (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) (by decide) rfl
      run274_0.gram_ok (by decide +kernel) run274_0.reg_zero run274_0.tested (by decide +kernel)
      ⟨⟨_, by rw [run274_0.entry_1]; exact run274_0.clean_1⟩, trivial⟩ run274_0.labels_tested
      run274_0.labels_ok run274_0.entry_2 [2, 3, 1, 3, 2, 1] 3 0 0

/-- The line `2313*21` on the host 2. -/
def line275_0 : List (Word.Point 4) := [.photon 2, .photon 3, .photon 1, .photon 3, .external, .photon 2, .photon 1]
/-- **The value of this line in the factor `charge [2, 3, 1, 3, 2, 1] place 4 j 0 k 0`**, from its run. -/
theorem value275_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line275_0.map toLinePoint) ++ run275_0.par_0.ls)) : HostLabels) *
        labelValue d run275_0.r_2 =
      ((16 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex false [2, 3, 1, 3, 2, 1] 4
        0 0) line275_0 :=
  charge_line (M := Host2.products) (P := run275_0.par_0) (T := run275_0.table)
      (ps := run275_0.parts) (rs := [(1, run275_0.FY)]) (qs := run275_0.labels) (e := 2)
      (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) (by decide) rfl
      run275_0.gram_ok (by decide +kernel) run275_0.reg_zero run275_0.tested (by decide +kernel)
      ⟨⟨_, by rw [run275_0.entry_1]; exact run275_0.clean_1⟩, trivial⟩ run275_0.labels_tested
      run275_0.labels_ok run275_0.entry_2 [2, 3, 1, 3, 2, 1] 4 0 0

/-- The line `23132*1` on the host 2. -/
def line276_0 : List (Word.Point 4) := [.photon 2, .photon 3, .photon 1, .photon 3, .photon 2, .external, .photon 1]
/-- **The value of this line in the factor `charge [2, 3, 1, 3, 2, 1] place 5 j 0 k 0`**, from its run. -/
theorem value276_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line276_0.map toLinePoint) ++ run276_0.par_0.ls)) : HostLabels) *
        labelValue d run276_0.r_2 =
      ((16 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex false [2, 3, 1, 3, 2, 1] 5
        0 0) line276_0 :=
  charge_line (M := Host2.products) (P := run276_0.par_0) (T := run276_0.table)
      (ps := run276_0.parts) (rs := [(1, run276_0.FY)]) (qs := run276_0.labels) (e := 2)
      (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) (by decide) rfl
      run276_0.gram_ok (by decide +kernel) run276_0.reg_zero run276_0.tested (by decide +kernel)
      ⟨⟨_, by rw [run276_0.entry_1]; exact run276_0.clean_1⟩, trivial⟩ run276_0.labels_tested
      run276_0.labels_ok run276_0.entry_2 [2, 3, 1, 3, 2, 1] 5 0 0

/-- The line `0*0` on the host 2. -/
def line277_0 : List (Word.Point 4) := [.photon 0, .external, .photon 0]
/-- **The value of this line in the factor `pauli [0, 0] place 1 j 0 k 0`**, from its run. -/
theorem value277_0 (d : ℝ) :
    (monomial (baseExponents [0]
        (lineNos Host2.num (line277_0.map toLinePoint) ++ run277_0.par_0.ls)) : HostLabels) *
        labelValue d run277_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex true [0, 0] 1 0 0)
        line277_0 :=
  pauli_line (M := Host2.products) (P := run277_0.par_0) (T := run277_0.table)
      (ps := run277_0.parts) (i := 1) (j := 2) (e := 4) (FY := run277_0.FY) (FX := run277_0.FX)
      (qs := run277_0.labels) (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) rfl
      run277_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run277_0.reg_zero
      run277_0.tested (by decide +kernel) run277_0.entry_1 run277_0.entry_2 run277_0.entry_4
      run277_0.clean_1 run277_0.clean_2 run277_0.labels_tested run277_0.labels_ok [0, 0] 1 0 0

/-- The line `0*o0` on the host 2. -/
def line278_0 : List (Word.Point 4) := [.photon 0, .external, .unit, .photon 0]
/-- **The value of this line in the factor `pauli [0, 0] place 1 j 0 k 1`**, from its run. -/
theorem value278_0 (d : ℝ) :
    (monomial (baseExponents [0]
        (lineNos Host2.num (line278_0.map toLinePoint) ++ run278_0.par_0.ls)) : HostLabels) *
        labelValue d run278_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex true [0, 0] 1 0 1)
        line278_0 :=
  pauli_line (M := Host2.products) (P := run278_0.par_0) (T := run278_0.table)
      (ps := run278_0.parts) (i := 1) (j := 2) (e := 4) (FY := run278_0.FY) (FX := run278_0.FX)
      (qs := run278_0.labels) (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) rfl
      run278_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run278_0.reg_zero
      run278_0.tested (by decide +kernel) run278_0.entry_1 run278_0.entry_2 run278_0.entry_4
      run278_0.clean_1 run278_0.clean_2 run278_0.labels_tested run278_0.labels_ok [0, 0] 1 0 1

/-- The line `0o*0` on the host 2. -/
def line279_0 : List (Word.Point 4) := [.photon 0, .unit, .external, .photon 0]
/-- **The value of this line in the factor `pauli [0, 0] place 1 j 1 k 0`**, from its run. -/
theorem value279_0 (d : ℝ) :
    (monomial (baseExponents [0]
        (lineNos Host2.num (line279_0.map toLinePoint) ++ run279_0.par_0.ls)) : HostLabels) *
        labelValue d run279_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex true [0, 0] 1 1 0)
        line279_0 :=
  pauli_line (M := Host2.products) (P := run279_0.par_0) (T := run279_0.table)
      (ps := run279_0.parts) (i := 1) (j := 2) (e := 4) (FY := run279_0.FY) (FX := run279_0.FX)
      (qs := run279_0.labels) (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) rfl
      run279_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run279_0.reg_zero
      run279_0.tested (by decide +kernel) run279_0.entry_1 run279_0.entry_2 run279_0.entry_4
      run279_0.clean_1 run279_0.clean_2 run279_0.labels_tested run279_0.labels_ok [0, 0] 1 1 0

/-- The line `1*23132` on the host 2. -/
def line280_0 : List (Word.Point 4) := [.photon 1, .external, .photon 2, .photon 3, .photon 1, .photon 3, .photon 2]
/-- **The value of this line in the factor `pauli [1, 2, 3, 1, 3, 2] place 1 j 0 k 0`**, from its run. -/
theorem value280_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line280_0.map toLinePoint) ++ run280_0.par_0.ls)) : HostLabels) *
        labelValue d run280_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex true [1, 2, 3, 1, 3, 2] 1
        0 0) line280_0 :=
  pauli_line (M := Host2.products) (P := run280_0.par_0) (T := run280_0.table)
      (ps := run280_0.parts) (i := 1) (j := 2) (e := 4) (FY := run280_0.FY) (FX := run280_0.FX)
      (qs := run280_0.labels) (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) rfl
      run280_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run280_0.reg_zero
      run280_0.tested (by decide +kernel) run280_0.entry_1 run280_0.entry_2 run280_0.entry_4
      run280_0.clean_1 run280_0.clean_2 run280_0.labels_tested run280_0.labels_ok [1, 2, 3, 1, 3, 2]
      1 0 0

/-- The line `1*2313o2` on the host 2. -/
def line281_0 : List (Word.Point 4) := [.photon 1, .external, .photon 2, .photon 3, .photon 1, .photon 3, .unit, .photon 2]
/-- **The value of this line in the factor `pauli [1, 2, 3, 1, 3, 2] place 1 j 0 k 1`**, from its run. -/
theorem value281_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line281_0.map toLinePoint) ++ run281_0.par_0.ls)) : HostLabels) *
        labelValue d run281_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex true [1, 2, 3, 1, 3, 2] 1
        0 1) line281_0 :=
  pauli_line (M := Host2.products) (P := run281_0.par_0) (T := run281_0.table)
      (ps := run281_0.parts) (i := 1) (j := 2) (e := 4) (FY := run281_0.FY) (FX := run281_0.FX)
      (qs := run281_0.labels) (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) rfl
      run281_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run281_0.reg_zero
      run281_0.tested (by decide +kernel) run281_0.entry_1 run281_0.entry_2 run281_0.entry_4
      run281_0.clean_1 run281_0.clean_2 run281_0.labels_tested run281_0.labels_ok [1, 2, 3, 1, 3, 2]
      1 0 1

/-- The line `1*231o32` on the host 2. -/
def line281_1 : List (Word.Point 4) := [.photon 1, .external, .photon 2, .photon 3, .photon 1, .unit, .photon 3, .photon 2]
/-- **The value of this line in the factor `pauli [1, 2, 3, 1, 3, 2] place 1 j 0 k 1`**, from its run. -/
theorem value281_1 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line281_1.map toLinePoint) ++ run281_1.par_0.ls)) : HostLabels) *
        labelValue d run281_1.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex true [1, 2, 3, 1, 3, 2] 1
        0 1) line281_1 :=
  pauli_line (M := Host2.products) (P := run281_1.par_0) (T := run281_1.table)
      (ps := run281_1.parts) (i := 1) (j := 2) (e := 4) (FY := run281_1.FY) (FX := run281_1.FX)
      (qs := run281_1.labels) (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) rfl
      run281_1.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run281_1.reg_zero
      run281_1.tested (by decide +kernel) run281_1.entry_1 run281_1.entry_2 run281_1.entry_4
      run281_1.clean_1 run281_1.clean_2 run281_1.labels_tested run281_1.labels_ok [1, 2, 3, 1, 3, 2]
      1 0 1

/-- The line `1*23o132` on the host 2. -/
def line281_2 : List (Word.Point 4) := [.photon 1, .external, .photon 2, .photon 3, .unit, .photon 1, .photon 3, .photon 2]
/-- **The value of this line in the factor `pauli [1, 2, 3, 1, 3, 2] place 1 j 0 k 1`**, from its run. -/
theorem value281_2 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line281_2.map toLinePoint) ++ run281_2.par_0.ls)) : HostLabels) *
        labelValue d run281_2.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex true [1, 2, 3, 1, 3, 2] 1
        0 1) line281_2 :=
  pauli_line (M := Host2.products) (P := run281_2.par_0) (T := run281_2.table)
      (ps := run281_2.parts) (i := 1) (j := 2) (e := 4) (FY := run281_2.FY) (FX := run281_2.FX)
      (qs := run281_2.labels) (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) rfl
      run281_2.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run281_2.reg_zero
      run281_2.tested (by decide +kernel) run281_2.entry_1 run281_2.entry_2 run281_2.entry_4
      run281_2.clean_1 run281_2.clean_2 run281_2.labels_tested run281_2.labels_ok [1, 2, 3, 1, 3, 2]
      1 0 1

/-- The line `1*2o3132` on the host 2. -/
def line281_3 : List (Word.Point 4) := [.photon 1, .external, .photon 2, .unit, .photon 3, .photon 1, .photon 3, .photon 2]
/-- **The value of this line in the factor `pauli [1, 2, 3, 1, 3, 2] place 1 j 0 k 1`**, from its run. -/
theorem value281_3 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line281_3.map toLinePoint) ++ run281_3.par_0.ls)) : HostLabels) *
        labelValue d run281_3.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex true [1, 2, 3, 1, 3, 2] 1
        0 1) line281_3 :=
  pauli_line (M := Host2.products) (P := run281_3.par_0) (T := run281_3.table)
      (ps := run281_3.parts) (i := 1) (j := 2) (e := 4) (FY := run281_3.FY) (FX := run281_3.FX)
      (qs := run281_3.labels) (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) rfl
      run281_3.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run281_3.reg_zero
      run281_3.tested (by decide +kernel) run281_3.entry_1 run281_3.entry_2 run281_3.entry_4
      run281_3.clean_1 run281_3.clean_2 run281_3.labels_tested run281_3.labels_ok [1, 2, 3, 1, 3, 2]
      1 0 1

/-- The line `1*o23132` on the host 2. -/
def line281_4 : List (Word.Point 4) := [.photon 1, .external, .unit, .photon 2, .photon 3, .photon 1, .photon 3, .photon 2]
/-- **The value of this line in the factor `pauli [1, 2, 3, 1, 3, 2] place 1 j 0 k 1`**, from its run. -/
theorem value281_4 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line281_4.map toLinePoint) ++ run281_4.par_0.ls)) : HostLabels) *
        labelValue d run281_4.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex true [1, 2, 3, 1, 3, 2] 1
        0 1) line281_4 :=
  pauli_line (M := Host2.products) (P := run281_4.par_0) (T := run281_4.table)
      (ps := run281_4.parts) (i := 1) (j := 2) (e := 4) (FY := run281_4.FY) (FX := run281_4.FX)
      (qs := run281_4.labels) (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) rfl
      run281_4.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run281_4.reg_zero
      run281_4.tested (by decide +kernel) run281_4.entry_1 run281_4.entry_2 run281_4.entry_4
      run281_4.clean_1 run281_4.clean_2 run281_4.labels_tested run281_4.labels_ok [1, 2, 3, 1, 3, 2]
      1 0 1

/-- The line `12*3132` on the host 2. -/
def line283_0 : List (Word.Point 4) := [.photon 1, .photon 2, .external, .photon 3, .photon 1, .photon 3, .photon 2]
/-- **The value of this line in the factor `pauli [1, 2, 3, 1, 3, 2] place 2 j 0 k 0`**, from its run. -/
theorem value283_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host2.num (line283_0.map toLinePoint) ++ run283_0.par_0.ls)) : HostLabels) *
        labelValue d run283_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 2) (hostDots 2) d (.vertex true [1, 2, 3, 1, 3, 2] 2
        0 0) line283_0 :=
  pauli_line (M := Host2.products) (P := run283_0.par_0) (T := run283_0.table)
      (ps := run283_0.parts) (i := 1) (j := 2) (e := 4) (FY := run283_0.FY) (FX := run283_0.FX)
      (qs := run283_0.labels) (Host2.matches_num d) (hostPhotons_spec 2).1 (by decide +kernel) rfl
      run283_0.gram_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) run283_0.reg_zero
      run283_0.tested (by decide +kernel) run283_0.entry_1 run283_0.entry_2 run283_0.entry_4
      run283_0.clean_1 run283_0.clean_2 run283_0.labels_tested run283_0.labels_ok [1, 2, 3, 1, 3, 2]
      2 0 0

end QED.FourLoop.GroupV.FactorRuns
