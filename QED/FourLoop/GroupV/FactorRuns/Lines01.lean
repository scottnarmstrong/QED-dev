/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.TraceLabels.HostData
public import QED.FourLoop.GroupV.TraceLabels.FactorLines
public import QED.FourLoop.GroupV.FactorRuns.Runs01

/-!
# Values of the lines of factors from their runs, part 01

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

/-- The line `11` on the host 0. -/
def line0_0 : List (Word.Point 4) := [.photon 1, .photon 1]
/-- **The value of this line in the factor `mass [1, 1] j 0`**, from its run. -/
theorem value0_0 (d : ℝ) :
    (monomial (baseExponents [1]
        (lineNos Host0.num (line0_0.map toLinePoint) ++ run0_0.par_0.ls)) : HostLabels) *
        labelValue d run0_0.r_2 =
      ((16 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.mass [1, 1] 0) line0_0 :=
  mass_line (M := Host0.products) (P := run0_0.par_0) (T := run0_0.table) (ps := run0_0.parts)
      (rs := [(1, run0_0.FY)]) (qs := run0_0.labels) (e := 2) (Host0.matches_num d)
      (hostPhotons_spec 0).1 (by decide +kernel) rfl run0_0.gram_ok (by decide +kernel)
      run0_0.reg_zero run0_0.tested (by decide +kernel)
      ⟨⟨_, by rw [run0_0.entry_1]; exact run0_0.clean_1⟩, trivial⟩ run0_0.labels_tested
      run0_0.labels_ok run0_0.entry_2 [1, 1] 0

/-- The line `1o1` on the host 0. -/
def line1_0 : List (Word.Point 4) := [.photon 1, .unit, .photon 1]
/-- **The value of this line in the factor `mass [1, 1] j 1`**, from its run. -/
theorem value1_0 (d : ℝ) :
    (monomial (baseExponents [1]
        (lineNos Host0.num (line1_0.map toLinePoint) ++ run1_0.par_0.ls)) : HostLabels) *
        labelValue d run1_0.r_2 =
      ((16 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.mass [1, 1] 1) line1_0 :=
  mass_line (M := Host0.products) (P := run1_0.par_0) (T := run1_0.table) (ps := run1_0.parts)
      (rs := [(1, run1_0.FY)]) (qs := run1_0.labels) (e := 2) (Host0.matches_num d)
      (hostPhotons_spec 0).1 (by decide +kernel) rfl run1_0.gram_ok (by decide +kernel)
      run1_0.reg_zero run1_0.tested (by decide +kernel)
      ⟨⟨_, by rw [run1_0.entry_1]; exact run1_0.clean_1⟩, trivial⟩ run1_0.labels_tested
      run1_0.labels_ok run1_0.entry_2 [1, 1] 1

/-- The line `121323` on the host 0. -/
def line3_0 : List (Word.Point 4) := [.photon 1, .photon 2, .photon 1, .photon 3, .photon 2, .photon 3]
/-- **The value of this line in the factor `mass [1, 2, 1, 3, 2, 3] j 0`**, from its run. -/
theorem value3_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host0.num (line3_0.map toLinePoint) ++ run3_0.par_0.ls)) : HostLabels) *
        labelValue d run3_0.r_2 =
      ((16 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.mass [1, 2, 1, 3, 2, 3] 0)
        line3_0 :=
  mass_line (M := Host0.products) (P := run3_0.par_0) (T := run3_0.table) (ps := run3_0.parts)
      (rs := [(1, run3_0.FY)]) (qs := run3_0.labels) (e := 2) (Host0.matches_num d)
      (hostPhotons_spec 0).1 (by decide +kernel) rfl run3_0.gram_ok (by decide +kernel)
      run3_0.reg_zero run3_0.tested (by decide +kernel)
      ⟨⟨_, by rw [run3_0.entry_1]; exact run3_0.clean_1⟩, trivial⟩ run3_0.labels_tested
      run3_0.labels_ok run3_0.entry_2 [1, 2, 1, 3, 2, 3] 0

/-- The line `121332` on the host 0. -/
def line4_0 : List (Word.Point 4) := [.photon 1, .photon 2, .photon 1, .photon 3, .photon 3, .photon 2]
/-- **The value of this line in the factor `mass [1, 2, 1, 3, 3, 2] j 0`**, from its run. -/
theorem value4_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host0.num (line4_0.map toLinePoint) ++ run4_0.par_0.ls)) : HostLabels) *
        labelValue d run4_0.r_2 =
      ((16 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.mass [1, 2, 1, 3, 3, 2] 0)
        line4_0 :=
  mass_line (M := Host0.products) (P := run4_0.par_0) (T := run4_0.table) (ps := run4_0.parts)
      (rs := [(1, run4_0.FY)]) (qs := run4_0.labels) (e := 2) (Host0.matches_num d)
      (hostPhotons_spec 0).1 (by decide +kernel) rfl run4_0.gram_ok (by decide +kernel)
      run4_0.reg_zero run4_0.tested (by decide +kernel)
      ⟨⟨_, by rw [run4_0.entry_1]; exact run4_0.clean_1⟩, trivial⟩ run4_0.labels_tested
      run4_0.labels_ok run4_0.entry_2 [1, 2, 1, 3, 3, 2] 0

/-- The line `211323` on the host 0. -/
def line6_0 : List (Word.Point 4) := [.photon 2, .photon 1, .photon 1, .photon 3, .photon 2, .photon 3]
/-- **The value of this line in the factor `mass [2, 1, 1, 3, 2, 3] j 0`**, from its run. -/
theorem value6_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host0.num (line6_0.map toLinePoint) ++ run6_0.par_0.ls)) : HostLabels) *
        labelValue d run6_0.r_2 =
      ((16 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.mass [2, 1, 1, 3, 2, 3] 0)
        line6_0 :=
  mass_line (M := Host0.products) (P := run6_0.par_0) (T := run6_0.table) (ps := run6_0.parts)
      (rs := [(1, run6_0.FY)]) (qs := run6_0.labels) (e := 2) (Host0.matches_num d)
      (hostPhotons_spec 0).1 (by decide +kernel) rfl run6_0.gram_ok (by decide +kernel)
      run6_0.reg_zero run6_0.tested (by decide +kernel)
      ⟨⟨_, by rw [run6_0.entry_1]; exact run6_0.clean_1⟩, trivial⟩ run6_0.labels_tested
      run6_0.labels_ok run6_0.entry_2 [2, 1, 1, 3, 2, 3] 0

/-- The line `211332` on the host 0. -/
def line7_0 : List (Word.Point 4) := [.photon 2, .photon 1, .photon 1, .photon 3, .photon 3, .photon 2]
/-- **The value of this line in the factor `mass [2, 1, 1, 3, 3, 2] j 0`**, from its run. -/
theorem value7_0 (d : ℝ) :
    (monomial (baseExponents [1, 2, 3]
        (lineNos Host0.num (line7_0.map toLinePoint) ++ run7_0.par_0.ls)) : HostLabels) *
        labelValue d run7_0.r_2 =
      ((16 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.mass [2, 1, 1, 3, 3, 2] 0)
        line7_0 :=
  mass_line (M := Host0.products) (P := run7_0.par_0) (T := run7_0.table) (ps := run7_0.parts)
      (rs := [(1, run7_0.FY)]) (qs := run7_0.labels) (e := 2) (Host0.matches_num d)
      (hostPhotons_spec 0).1 (by decide +kernel) rfl run7_0.gram_ok (by decide +kernel)
      run7_0.reg_zero run7_0.tested (by decide +kernel)
      ⟨⟨_, by rw [run7_0.entry_1]; exact run7_0.clean_1⟩, trivial⟩ run7_0.labels_tested
      run7_0.labels_ok run7_0.entry_2 [2, 1, 1, 3, 3, 2] 0

/-- The line `22` on the host 0. -/
def line8_0 : List (Word.Point 4) := [.photon 2, .photon 2]
/-- **The value of this line in the factor `mass [2, 2] j 0`**, from its run. -/
theorem value8_0 (d : ℝ) :
    (monomial (baseExponents [2]
        (lineNos Host0.num (line8_0.map toLinePoint) ++ run8_0.par_0.ls)) : HostLabels) *
        labelValue d run8_0.r_2 =
      ((16 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.mass [2, 2] 0) line8_0 :=
  mass_line (M := Host0.products) (P := run8_0.par_0) (T := run8_0.table) (ps := run8_0.parts)
      (rs := [(1, run8_0.FY)]) (qs := run8_0.labels) (e := 2) (Host0.matches_num d)
      (hostPhotons_spec 0).1 (by decide +kernel) rfl run8_0.gram_ok (by decide +kernel)
      run8_0.reg_zero run8_0.tested (by decide +kernel)
      ⟨⟨_, by rw [run8_0.entry_1]; exact run8_0.clean_1⟩, trivial⟩ run8_0.labels_tested
      run8_0.labels_ok run8_0.entry_2 [2, 2] 0

/-- The line `2o2` on the host 0. -/
def line9_0 : List (Word.Point 4) := [.photon 2, .unit, .photon 2]
/-- **The value of this line in the factor `mass [2, 2] j 1`**, from its run. -/
theorem value9_0 (d : ℝ) :
    (monomial (baseExponents [2]
        (lineNos Host0.num (line9_0.map toLinePoint) ++ run9_0.par_0.ls)) : HostLabels) *
        labelValue d run9_0.r_2 =
      ((16 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.mass [2, 2] 1) line9_0 :=
  mass_line (M := Host0.products) (P := run9_0.par_0) (T := run9_0.table) (ps := run9_0.parts)
      (rs := [(1, run9_0.FY)]) (qs := run9_0.labels) (e := 2) (Host0.matches_num d)
      (hostPhotons_spec 0).1 (by decide +kernel) rfl run9_0.gram_ok (by decide +kernel)
      run9_0.reg_zero run9_0.tested (by decide +kernel)
      ⟨⟨_, by rw [run9_0.entry_1]; exact run9_0.clean_1⟩, trivial⟩ run9_0.labels_tested
      run9_0.labels_ok run9_0.entry_2 [2, 2] 1

/-- The line `2323` on the host 0. -/
def line10_0 : List (Word.Point 4) := [.photon 2, .photon 3, .photon 2, .photon 3]
/-- **The value of this line in the factor `mass [2, 3, 2, 3] j 0`**, from its run. -/
theorem value10_0 (d : ℝ) :
    (monomial (baseExponents [2, 3]
        (lineNos Host0.num (line10_0.map toLinePoint) ++ run10_0.par_0.ls)) : HostLabels) *
        labelValue d run10_0.r_2 =
      ((16 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.mass [2, 3, 2, 3] 0) line10_0 :=
  mass_line (M := Host0.products) (P := run10_0.par_0) (T := run10_0.table) (ps := run10_0.parts)
      (rs := [(1, run10_0.FY)]) (qs := run10_0.labels) (e := 2) (Host0.matches_num d)
      (hostPhotons_spec 0).1 (by decide +kernel) rfl run10_0.gram_ok (by decide +kernel)
      run10_0.reg_zero run10_0.tested (by decide +kernel)
      ⟨⟨_, by rw [run10_0.entry_1]; exact run10_0.clean_1⟩, trivial⟩ run10_0.labels_tested
      run10_0.labels_ok run10_0.entry_2 [2, 3, 2, 3] 0

/-- The line `232o3` on the host 0. -/
def line11_0 : List (Word.Point 4) := [.photon 2, .photon 3, .photon 2, .unit, .photon 3]
/-- **The value of this line in the factor `mass [2, 3, 2, 3] j 1`**, from its run. -/
theorem value11_0 (d : ℝ) :
    (monomial (baseExponents [2, 3]
        (lineNos Host0.num (line11_0.map toLinePoint) ++ run11_0.par_0.ls)) : HostLabels) *
        labelValue d run11_0.r_2 =
      ((16 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.mass [2, 3, 2, 3] 1) line11_0 :=
  mass_line (M := Host0.products) (P := run11_0.par_0) (T := run11_0.table) (ps := run11_0.parts)
      (rs := [(1, run11_0.FY)]) (qs := run11_0.labels) (e := 2) (Host0.matches_num d)
      (hostPhotons_spec 0).1 (by decide +kernel) rfl run11_0.gram_ok (by decide +kernel)
      run11_0.reg_zero run11_0.tested (by decide +kernel)
      ⟨⟨_, by rw [run11_0.entry_1]; exact run11_0.clean_1⟩, trivial⟩ run11_0.labels_tested
      run11_0.labels_ok run11_0.entry_2 [2, 3, 2, 3] 1

/-- The line `23o23` on the host 0. -/
def line11_1 : List (Word.Point 4) := [.photon 2, .photon 3, .unit, .photon 2, .photon 3]
/-- **The value of this line in the factor `mass [2, 3, 2, 3] j 1`**, from its run. -/
theorem value11_1 (d : ℝ) :
    (monomial (baseExponents [2, 3]
        (lineNos Host0.num (line11_1.map toLinePoint) ++ run11_1.par_0.ls)) : HostLabels) *
        labelValue d run11_1.r_2 =
      ((16 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.mass [2, 3, 2, 3] 1) line11_1 :=
  mass_line (M := Host0.products) (P := run11_1.par_0) (T := run11_1.table) (ps := run11_1.parts)
      (rs := [(1, run11_1.FY)]) (qs := run11_1.labels) (e := 2) (Host0.matches_num d)
      (hostPhotons_spec 0).1 (by decide +kernel) rfl run11_1.gram_ok (by decide +kernel)
      run11_1.reg_zero run11_1.tested (by decide +kernel)
      ⟨⟨_, by rw [run11_1.entry_1]; exact run11_1.clean_1⟩, trivial⟩ run11_1.labels_tested
      run11_1.labels_ok run11_1.entry_2 [2, 3, 2, 3] 1

/-- The line `2o323` on the host 0. -/
def line11_2 : List (Word.Point 4) := [.photon 2, .unit, .photon 3, .photon 2, .photon 3]
/-- **The value of this line in the factor `mass [2, 3, 2, 3] j 1`**, from its run. -/
theorem value11_2 (d : ℝ) :
    (monomial (baseExponents [2, 3]
        (lineNos Host0.num (line11_2.map toLinePoint) ++ run11_2.par_0.ls)) : HostLabels) *
        labelValue d run11_2.r_2 =
      ((16 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.mass [2, 3, 2, 3] 1) line11_2 :=
  mass_line (M := Host0.products) (P := run11_2.par_0) (T := run11_2.table) (ps := run11_2.parts)
      (rs := [(1, run11_2.FY)]) (qs := run11_2.labels) (e := 2) (Host0.matches_num d)
      (hostPhotons_spec 0).1 (by decide +kernel) rfl run11_2.gram_ok (by decide +kernel)
      run11_2.reg_zero run11_2.tested (by decide +kernel)
      ⟨⟨_, by rw [run11_2.entry_1]; exact run11_2.clean_1⟩, trivial⟩ run11_2.labels_tested
      run11_2.labels_ok run11_2.entry_2 [2, 3, 2, 3] 1

/-- The line `2332` on the host 0. -/
def line12_0 : List (Word.Point 4) := [.photon 2, .photon 3, .photon 3, .photon 2]
/-- **The value of this line in the factor `mass [2, 3, 3, 2] j 0`**, from its run. -/
theorem value12_0 (d : ℝ) :
    (monomial (baseExponents [2, 3]
        (lineNos Host0.num (line12_0.map toLinePoint) ++ run12_0.par_0.ls)) : HostLabels) *
        labelValue d run12_0.r_2 =
      ((16 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.mass [2, 3, 3, 2] 0) line12_0 :=
  mass_line (M := Host0.products) (P := run12_0.par_0) (T := run12_0.table) (ps := run12_0.parts)
      (rs := [(1, run12_0.FY)]) (qs := run12_0.labels) (e := 2) (Host0.matches_num d)
      (hostPhotons_spec 0).1 (by decide +kernel) rfl run12_0.gram_ok (by decide +kernel)
      run12_0.reg_zero run12_0.tested (by decide +kernel)
      ⟨⟨_, by rw [run12_0.entry_1]; exact run12_0.clean_1⟩, trivial⟩ run12_0.labels_tested
      run12_0.labels_ok run12_0.entry_2 [2, 3, 3, 2] 0

/-- The line `233o2` on the host 0. -/
def line13_0 : List (Word.Point 4) := [.photon 2, .photon 3, .photon 3, .unit, .photon 2]
/-- **The value of this line in the factor `mass [2, 3, 3, 2] j 1`**, from its run. -/
theorem value13_0 (d : ℝ) :
    (monomial (baseExponents [2, 3]
        (lineNos Host0.num (line13_0.map toLinePoint) ++ run13_0.par_0.ls)) : HostLabels) *
        labelValue d run13_0.r_2 =
      ((16 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.mass [2, 3, 3, 2] 1) line13_0 :=
  mass_line (M := Host0.products) (P := run13_0.par_0) (T := run13_0.table) (ps := run13_0.parts)
      (rs := [(1, run13_0.FY)]) (qs := run13_0.labels) (e := 2) (Host0.matches_num d)
      (hostPhotons_spec 0).1 (by decide +kernel) rfl run13_0.gram_ok (by decide +kernel)
      run13_0.reg_zero run13_0.tested (by decide +kernel)
      ⟨⟨_, by rw [run13_0.entry_1]; exact run13_0.clean_1⟩, trivial⟩ run13_0.labels_tested
      run13_0.labels_ok run13_0.entry_2 [2, 3, 3, 2] 1

/-- The line `23o32` on the host 0. -/
def line13_1 : List (Word.Point 4) := [.photon 2, .photon 3, .unit, .photon 3, .photon 2]
/-- **The value of this line in the factor `mass [2, 3, 3, 2] j 1`**, from its run. -/
theorem value13_1 (d : ℝ) :
    (monomial (baseExponents [2, 3]
        (lineNos Host0.num (line13_1.map toLinePoint) ++ run13_1.par_0.ls)) : HostLabels) *
        labelValue d run13_1.r_2 =
      ((16 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.mass [2, 3, 3, 2] 1) line13_1 :=
  mass_line (M := Host0.products) (P := run13_1.par_0) (T := run13_1.table) (ps := run13_1.parts)
      (rs := [(1, run13_1.FY)]) (qs := run13_1.labels) (e := 2) (Host0.matches_num d)
      (hostPhotons_spec 0).1 (by decide +kernel) rfl run13_1.gram_ok (by decide +kernel)
      run13_1.reg_zero run13_1.tested (by decide +kernel)
      ⟨⟨_, by rw [run13_1.entry_1]; exact run13_1.clean_1⟩, trivial⟩ run13_1.labels_tested
      run13_1.labels_ok run13_1.entry_2 [2, 3, 3, 2] 1

/-- The line `2o332` on the host 0. -/
def line13_2 : List (Word.Point 4) := [.photon 2, .unit, .photon 3, .photon 3, .photon 2]
/-- **The value of this line in the factor `mass [2, 3, 3, 2] j 1`**, from its run. -/
theorem value13_2 (d : ℝ) :
    (monomial (baseExponents [2, 3]
        (lineNos Host0.num (line13_2.map toLinePoint) ++ run13_2.par_0.ls)) : HostLabels) *
        labelValue d run13_2.r_2 =
      ((16 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.mass [2, 3, 3, 2] 1) line13_2 :=
  mass_line (M := Host0.products) (P := run13_2.par_0) (T := run13_2.table) (ps := run13_2.parts)
      (rs := [(1, run13_2.FY)]) (qs := run13_2.labels) (e := 2) (Host0.matches_num d)
      (hostPhotons_spec 0).1 (by decide +kernel) rfl run13_2.gram_ok (by decide +kernel)
      run13_2.reg_zero run13_2.tested (by decide +kernel)
      ⟨⟨_, by rw [run13_2.entry_1]; exact run13_2.clean_1⟩, trivial⟩ run13_2.labels_tested
      run13_2.labels_ok run13_2.entry_2 [2, 3, 3, 2] 1

/-- The line `33` on the host 0. -/
def line14_0 : List (Word.Point 4) := [.photon 3, .photon 3]
/-- **The value of this line in the factor `mass [3, 3] j 0`**, from its run. -/
theorem value14_0 (d : ℝ) :
    (monomial (baseExponents [3]
        (lineNos Host0.num (line14_0.map toLinePoint) ++ run14_0.par_0.ls)) : HostLabels) *
        labelValue d run14_0.r_2 =
      ((16 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.mass [3, 3] 0) line14_0 :=
  mass_line (M := Host0.products) (P := run14_0.par_0) (T := run14_0.table) (ps := run14_0.parts)
      (rs := [(1, run14_0.FY)]) (qs := run14_0.labels) (e := 2) (Host0.matches_num d)
      (hostPhotons_spec 0).1 (by decide +kernel) rfl run14_0.gram_ok (by decide +kernel)
      run14_0.reg_zero run14_0.tested (by decide +kernel)
      ⟨⟨_, by rw [run14_0.entry_1]; exact run14_0.clean_1⟩, trivial⟩ run14_0.labels_tested
      run14_0.labels_ok run14_0.entry_2 [3, 3] 0

/-- The line `3o3` on the host 0. -/
def line15_0 : List (Word.Point 4) := [.photon 3, .unit, .photon 3]
/-- **The value of this line in the factor `mass [3, 3] j 1`**, from its run. -/
theorem value15_0 (d : ℝ) :
    (monomial (baseExponents [3]
        (lineNos Host0.num (line15_0.map toLinePoint) ++ run15_0.par_0.ls)) : HostLabels) *
        labelValue d run15_0.r_2 =
      ((16 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.mass [3, 3] 1) line15_0 :=
  mass_line (M := Host0.products) (P := run15_0.par_0) (T := run15_0.table) (ps := run15_0.parts)
      (rs := [(1, run15_0.FY)]) (qs := run15_0.labels) (e := 2) (Host0.matches_num d)
      (hostPhotons_spec 0).1 (by decide +kernel) rfl run15_0.gram_ok (by decide +kernel)
      run15_0.reg_zero run15_0.tested (by decide +kernel)
      ⟨⟨_, by rw [run15_0.entry_1]; exact run15_0.clean_1⟩, trivial⟩ run15_0.labels_tested
      run15_0.labels_ok run15_0.entry_2 [3, 3] 1

/-- The line `3oo3` on the host 0. -/
def line16_0 : List (Word.Point 4) := [.photon 3, .unit, .unit, .photon 3]
/-- **The value of this line in the factor `mass [3, 3] j 2`**, from its run. -/
theorem value16_0 (d : ℝ) :
    (monomial (baseExponents [3]
        (lineNos Host0.num (line16_0.map toLinePoint) ++ run16_0.par_0.ls)) : HostLabels) *
        labelValue d run16_0.r_2 =
      ((16 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.mass [3, 3] 2) line16_0 :=
  mass_line (M := Host0.products) (P := run16_0.par_0) (T := run16_0.table) (ps := run16_0.parts)
      (rs := [(1, run16_0.FY)]) (qs := run16_0.labels) (e := 2) (Host0.matches_num d)
      (hostPhotons_spec 0).1 (by decide +kernel) rfl run16_0.gram_ok (by decide +kernel)
      run16_0.reg_zero run16_0.tested (by decide +kernel)
      ⟨⟨_, by rw [run16_0.entry_1]; exact run16_0.clean_1⟩, trivial⟩ run16_0.labels_tested
      run16_0.labels_ok run16_0.entry_2 [3, 3] 2

/-- The line `0*0` on the host 0. -/
def line17_0 : List (Word.Point 4) := [.photon 0, .external, .photon 0]
/-- **The value of this line in the factor `charge [0, 0] place 1 j 0 k 0`**, from its run. -/
theorem value17_0 (d : ℝ) :
    (monomial (baseExponents [0]
        (lineNos Host0.num (line17_0.map toLinePoint) ++ run17_0.par_0.ls)) : HostLabels) *
        labelValue d run17_0.r_2 =
      ((16 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex false [0, 0] 1 0 0)
        line17_0 :=
  charge_line (M := Host0.products) (P := run17_0.par_0) (T := run17_0.table) (ps := run17_0.parts)
      (rs := [(1, run17_0.FY)]) (qs := run17_0.labels) (e := 2) (Host0.matches_num d)
      (hostPhotons_spec 0).1 (by decide +kernel) (by decide) rfl run17_0.gram_ok (by decide +kernel)
      run17_0.reg_zero run17_0.tested (by decide +kernel)
      ⟨⟨_, by rw [run17_0.entry_1]; exact run17_0.clean_1⟩, trivial⟩ run17_0.labels_tested
      run17_0.labels_ok run17_0.entry_2 [0, 0] 1 0 0

/-- The line `0*o0` on the host 0. -/
def line18_0 : List (Word.Point 4) := [.photon 0, .external, .unit, .photon 0]
/-- **The value of this line in the factor `charge [0, 0] place 1 j 0 k 1`**, from its run. -/
theorem value18_0 (d : ℝ) :
    (monomial (baseExponents [0]
        (lineNos Host0.num (line18_0.map toLinePoint) ++ run18_0.par_0.ls)) : HostLabels) *
        labelValue d run18_0.r_2 =
      ((16 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex false [0, 0] 1 0 1)
        line18_0 :=
  charge_line (M := Host0.products) (P := run18_0.par_0) (T := run18_0.table) (ps := run18_0.parts)
      (rs := [(1, run18_0.FY)]) (qs := run18_0.labels) (e := 2) (Host0.matches_num d)
      (hostPhotons_spec 0).1 (by decide +kernel) (by decide) rfl run18_0.gram_ok (by decide +kernel)
      run18_0.reg_zero run18_0.tested (by decide +kernel)
      ⟨⟨_, by rw [run18_0.entry_1]; exact run18_0.clean_1⟩, trivial⟩ run18_0.labels_tested
      run18_0.labels_ok run18_0.entry_2 [0, 0] 1 0 1

/-- The line `0*oo0` on the host 0. -/
def line19_0 : List (Word.Point 4) := [.photon 0, .external, .unit, .unit, .photon 0]
/-- **The value of this line in the factor `charge [0, 0] place 1 j 0 k 2`**, from its run. -/
theorem value19_0 (d : ℝ) :
    (monomial (baseExponents [0]
        (lineNos Host0.num (line19_0.map toLinePoint) ++ run19_0.par_0.ls)) : HostLabels) *
        labelValue d run19_0.r_2 =
      ((16 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex false [0, 0] 1 0 2)
        line19_0 :=
  charge_line (M := Host0.products) (P := run19_0.par_0) (T := run19_0.table) (ps := run19_0.parts)
      (rs := [(1, run19_0.FY)]) (qs := run19_0.labels) (e := 2) (Host0.matches_num d)
      (hostPhotons_spec 0).1 (by decide +kernel) (by decide) rfl run19_0.gram_ok (by decide +kernel)
      run19_0.reg_zero run19_0.tested (by decide +kernel)
      ⟨⟨_, by rw [run19_0.entry_1]; exact run19_0.clean_1⟩, trivial⟩ run19_0.labels_tested
      run19_0.labels_ok run19_0.entry_2 [0, 0] 1 0 2

/-- The line `0o*0` on the host 0. -/
def line20_0 : List (Word.Point 4) := [.photon 0, .unit, .external, .photon 0]
/-- **The value of this line in the factor `charge [0, 0] place 1 j 1 k 0`**, from its run. -/
theorem value20_0 (d : ℝ) :
    (monomial (baseExponents [0]
        (lineNos Host0.num (line20_0.map toLinePoint) ++ run20_0.par_0.ls)) : HostLabels) *
        labelValue d run20_0.r_2 =
      ((16 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex false [0, 0] 1 1 0)
        line20_0 :=
  charge_line (M := Host0.products) (P := run20_0.par_0) (T := run20_0.table) (ps := run20_0.parts)
      (rs := [(1, run20_0.FY)]) (qs := run20_0.labels) (e := 2) (Host0.matches_num d)
      (hostPhotons_spec 0).1 (by decide +kernel) (by decide) rfl run20_0.gram_ok (by decide +kernel)
      run20_0.reg_zero run20_0.tested (by decide +kernel)
      ⟨⟨_, by rw [run20_0.entry_1]; exact run20_0.clean_1⟩, trivial⟩ run20_0.labels_tested
      run20_0.labels_ok run20_0.entry_2 [0, 0] 1 1 0

/-- The line `0o*o0` on the host 0. -/
def line21_0 : List (Word.Point 4) := [.photon 0, .unit, .external, .unit, .photon 0]
/-- **The value of this line in the factor `charge [0, 0] place 1 j 1 k 1`**, from its run. -/
theorem value21_0 (d : ℝ) :
    (monomial (baseExponents [0]
        (lineNos Host0.num (line21_0.map toLinePoint) ++ run21_0.par_0.ls)) : HostLabels) *
        labelValue d run21_0.r_2 =
      ((16 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex false [0, 0] 1 1 1)
        line21_0 :=
  charge_line (M := Host0.products) (P := run21_0.par_0) (T := run21_0.table) (ps := run21_0.parts)
      (rs := [(1, run21_0.FY)]) (qs := run21_0.labels) (e := 2) (Host0.matches_num d)
      (hostPhotons_spec 0).1 (by decide +kernel) (by decide) rfl run21_0.gram_ok (by decide +kernel)
      run21_0.reg_zero run21_0.tested (by decide +kernel)
      ⟨⟨_, by rw [run21_0.entry_1]; exact run21_0.clean_1⟩, trivial⟩ run21_0.labels_tested
      run21_0.labels_ok run21_0.entry_2 [0, 0] 1 1 1

/-- The line `0oo*0` on the host 0. -/
def line22_0 : List (Word.Point 4) := [.photon 0, .unit, .unit, .external, .photon 0]
/-- **The value of this line in the factor `charge [0, 0] place 1 j 2 k 0`**, from its run. -/
theorem value22_0 (d : ℝ) :
    (monomial (baseExponents [0]
        (lineNos Host0.num (line22_0.map toLinePoint) ++ run22_0.par_0.ls)) : HostLabels) *
        labelValue d run22_0.r_2 =
      ((16 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex false [0, 0] 1 2 0)
        line22_0 :=
  charge_line (M := Host0.products) (P := run22_0.par_0) (T := run22_0.table) (ps := run22_0.parts)
      (rs := [(1, run22_0.FY)]) (qs := run22_0.labels) (e := 2) (Host0.matches_num d)
      (hostPhotons_spec 0).1 (by decide +kernel) (by decide) rfl run22_0.gram_ok (by decide +kernel)
      run22_0.reg_zero run22_0.tested (by decide +kernel)
      ⟨⟨_, by rw [run22_0.entry_1]; exact run22_0.clean_1⟩, trivial⟩ run22_0.labels_tested
      run22_0.labels_ok run22_0.entry_2 [0, 0] 1 2 0

/-- The line `0*101` on the host 0. -/
def line23_0 : List (Word.Point 4) := [.photon 0, .external, .photon 1, .photon 0, .photon 1]
/-- **The value of this line in the factor `charge [0, 1, 0, 1] place 1 j 0 k 0`**, from its run. -/
theorem value23_0 (d : ℝ) :
    (monomial (baseExponents [0, 1]
        (lineNos Host0.num (line23_0.map toLinePoint) ++ run23_0.par_0.ls)) : HostLabels) *
        labelValue d run23_0.r_2 =
      ((16 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex false [0, 1, 0, 1] 1 0 0)
        line23_0 :=
  charge_line (M := Host0.products) (P := run23_0.par_0) (T := run23_0.table) (ps := run23_0.parts)
      (rs := [(1, run23_0.FY)]) (qs := run23_0.labels) (e := 2) (Host0.matches_num d)
      (hostPhotons_spec 0).1 (by decide +kernel) (by decide) rfl run23_0.gram_ok (by decide +kernel)
      run23_0.reg_zero run23_0.tested (by decide +kernel)
      ⟨⟨_, by rw [run23_0.entry_1]; exact run23_0.clean_1⟩, trivial⟩ run23_0.labels_tested
      run23_0.labels_ok run23_0.entry_2 [0, 1, 0, 1] 1 0 0

/-- The line `0*10o1` on the host 0. -/
def line24_0 : List (Word.Point 4) := [.photon 0, .external, .photon 1, .photon 0, .unit, .photon 1]
/-- **The value of this line in the factor `charge [0, 1, 0, 1] place 1 j 0 k 1`**, from its run. -/
theorem value24_0 (d : ℝ) :
    (monomial (baseExponents [0, 1]
        (lineNos Host0.num (line24_0.map toLinePoint) ++ run24_0.par_0.ls)) : HostLabels) *
        labelValue d run24_0.r_2 =
      ((16 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex false [0, 1, 0, 1] 1 0 1)
        line24_0 :=
  charge_line (M := Host0.products) (P := run24_0.par_0) (T := run24_0.table) (ps := run24_0.parts)
      (rs := [(1, run24_0.FY)]) (qs := run24_0.labels) (e := 2) (Host0.matches_num d)
      (hostPhotons_spec 0).1 (by decide +kernel) (by decide) rfl run24_0.gram_ok (by decide +kernel)
      run24_0.reg_zero run24_0.tested (by decide +kernel)
      ⟨⟨_, by rw [run24_0.entry_1]; exact run24_0.clean_1⟩, trivial⟩ run24_0.labels_tested
      run24_0.labels_ok run24_0.entry_2 [0, 1, 0, 1] 1 0 1

/-- The line `0*1o01` on the host 0. -/
def line24_1 : List (Word.Point 4) := [.photon 0, .external, .photon 1, .unit, .photon 0, .photon 1]
/-- **The value of this line in the factor `charge [0, 1, 0, 1] place 1 j 0 k 1`**, from its run. -/
theorem value24_1 (d : ℝ) :
    (monomial (baseExponents [0, 1]
        (lineNos Host0.num (line24_1.map toLinePoint) ++ run24_1.par_0.ls)) : HostLabels) *
        labelValue d run24_1.r_2 =
      ((16 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex false [0, 1, 0, 1] 1 0 1)
        line24_1 :=
  charge_line (M := Host0.products) (P := run24_1.par_0) (T := run24_1.table) (ps := run24_1.parts)
      (rs := [(1, run24_1.FY)]) (qs := run24_1.labels) (e := 2) (Host0.matches_num d)
      (hostPhotons_spec 0).1 (by decide +kernel) (by decide) rfl run24_1.gram_ok (by decide +kernel)
      run24_1.reg_zero run24_1.tested (by decide +kernel)
      ⟨⟨_, by rw [run24_1.entry_1]; exact run24_1.clean_1⟩, trivial⟩ run24_1.labels_tested
      run24_1.labels_ok run24_1.entry_2 [0, 1, 0, 1] 1 0 1

/-- The line `0*o101` on the host 0. -/
def line24_2 : List (Word.Point 4) := [.photon 0, .external, .unit, .photon 1, .photon 0, .photon 1]
/-- **The value of this line in the factor `charge [0, 1, 0, 1] place 1 j 0 k 1`**, from its run. -/
theorem value24_2 (d : ℝ) :
    (monomial (baseExponents [0, 1]
        (lineNos Host0.num (line24_2.map toLinePoint) ++ run24_2.par_0.ls)) : HostLabels) *
        labelValue d run24_2.r_2 =
      ((16 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex false [0, 1, 0, 1] 1 0 1)
        line24_2 :=
  charge_line (M := Host0.products) (P := run24_2.par_0) (T := run24_2.table) (ps := run24_2.parts)
      (rs := [(1, run24_2.FY)]) (qs := run24_2.labels) (e := 2) (Host0.matches_num d)
      (hostPhotons_spec 0).1 (by decide +kernel) (by decide) rfl run24_2.gram_ok (by decide +kernel)
      run24_2.reg_zero run24_2.tested (by decide +kernel)
      ⟨⟨_, by rw [run24_2.entry_1]; exact run24_2.clean_1⟩, trivial⟩ run24_2.labels_tested
      run24_2.labels_ok run24_2.entry_2 [0, 1, 0, 1] 1 0 1

/-- The line `0o*101` on the host 0. -/
def line25_0 : List (Word.Point 4) := [.photon 0, .unit, .external, .photon 1, .photon 0, .photon 1]
/-- **The value of this line in the factor `charge [0, 1, 0, 1] place 1 j 1 k 0`**, from its run. -/
theorem value25_0 (d : ℝ) :
    (monomial (baseExponents [0, 1]
        (lineNos Host0.num (line25_0.map toLinePoint) ++ run25_0.par_0.ls)) : HostLabels) *
        labelValue d run25_0.r_2 =
      ((16 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex false [0, 1, 0, 1] 1 1 0)
        line25_0 :=
  charge_line (M := Host0.products) (P := run25_0.par_0) (T := run25_0.table) (ps := run25_0.parts)
      (rs := [(1, run25_0.FY)]) (qs := run25_0.labels) (e := 2) (Host0.matches_num d)
      (hostPhotons_spec 0).1 (by decide +kernel) (by decide) rfl run25_0.gram_ok (by decide +kernel)
      run25_0.reg_zero run25_0.tested (by decide +kernel)
      ⟨⟨_, by rw [run25_0.entry_1]; exact run25_0.clean_1⟩, trivial⟩ run25_0.labels_tested
      run25_0.labels_ok run25_0.entry_2 [0, 1, 0, 1] 1 1 0

/-- The line `01*01` on the host 0. -/
def line26_0 : List (Word.Point 4) := [.photon 0, .photon 1, .external, .photon 0, .photon 1]
/-- **The value of this line in the factor `charge [0, 1, 0, 1] place 2 j 0 k 0`**, from its run. -/
theorem value26_0 (d : ℝ) :
    (monomial (baseExponents [0, 1]
        (lineNos Host0.num (line26_0.map toLinePoint) ++ run26_0.par_0.ls)) : HostLabels) *
        labelValue d run26_0.r_2 =
      ((16 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex false [0, 1, 0, 1] 2 0 0)
        line26_0 :=
  charge_line (M := Host0.products) (P := run26_0.par_0) (T := run26_0.table) (ps := run26_0.parts)
      (rs := [(1, run26_0.FY)]) (qs := run26_0.labels) (e := 2) (Host0.matches_num d)
      (hostPhotons_spec 0).1 (by decide +kernel) (by decide) rfl run26_0.gram_ok (by decide +kernel)
      run26_0.reg_zero run26_0.tested (by decide +kernel)
      ⟨⟨_, by rw [run26_0.entry_1]; exact run26_0.clean_1⟩, trivial⟩ run26_0.labels_tested
      run26_0.labels_ok run26_0.entry_2 [0, 1, 0, 1] 2 0 0

/-- The line `01*0o1` on the host 0. -/
def line27_0 : List (Word.Point 4) := [.photon 0, .photon 1, .external, .photon 0, .unit, .photon 1]
/-- **The value of this line in the factor `charge [0, 1, 0, 1] place 2 j 0 k 1`**, from its run. -/
theorem value27_0 (d : ℝ) :
    (monomial (baseExponents [0, 1]
        (lineNos Host0.num (line27_0.map toLinePoint) ++ run27_0.par_0.ls)) : HostLabels) *
        labelValue d run27_0.r_2 =
      ((16 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex false [0, 1, 0, 1] 2 0 1)
        line27_0 :=
  charge_line (M := Host0.products) (P := run27_0.par_0) (T := run27_0.table) (ps := run27_0.parts)
      (rs := [(1, run27_0.FY)]) (qs := run27_0.labels) (e := 2) (Host0.matches_num d)
      (hostPhotons_spec 0).1 (by decide +kernel) (by decide) rfl run27_0.gram_ok (by decide +kernel)
      run27_0.reg_zero run27_0.tested (by decide +kernel)
      ⟨⟨_, by rw [run27_0.entry_1]; exact run27_0.clean_1⟩, trivial⟩ run27_0.labels_tested
      run27_0.labels_ok run27_0.entry_2 [0, 1, 0, 1] 2 0 1

/-- The line `01*o01` on the host 0. -/
def line27_1 : List (Word.Point 4) := [.photon 0, .photon 1, .external, .unit, .photon 0, .photon 1]
/-- **The value of this line in the factor `charge [0, 1, 0, 1] place 2 j 0 k 1`**, from its run. -/
theorem value27_1 (d : ℝ) :
    (monomial (baseExponents [0, 1]
        (lineNos Host0.num (line27_1.map toLinePoint) ++ run27_1.par_0.ls)) : HostLabels) *
        labelValue d run27_1.r_2 =
      ((16 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex false [0, 1, 0, 1] 2 0 1)
        line27_1 :=
  charge_line (M := Host0.products) (P := run27_1.par_0) (T := run27_1.table) (ps := run27_1.parts)
      (rs := [(1, run27_1.FY)]) (qs := run27_1.labels) (e := 2) (Host0.matches_num d)
      (hostPhotons_spec 0).1 (by decide +kernel) (by decide) rfl run27_1.gram_ok (by decide +kernel)
      run27_1.reg_zero run27_1.tested (by decide +kernel)
      ⟨⟨_, by rw [run27_1.entry_1]; exact run27_1.clean_1⟩, trivial⟩ run27_1.labels_tested
      run27_1.labels_ok run27_1.entry_2 [0, 1, 0, 1] 2 0 1

/-- The line `01o*01` on the host 0. -/
def line28_0 : List (Word.Point 4) := [.photon 0, .photon 1, .unit, .external, .photon 0, .photon 1]
/-- **The value of this line in the factor `charge [0, 1, 0, 1] place 2 j 1 k 0`**, from its run. -/
theorem value28_0 (d : ℝ) :
    (monomial (baseExponents [0, 1]
        (lineNos Host0.num (line28_0.map toLinePoint) ++ run28_0.par_0.ls)) : HostLabels) *
        labelValue d run28_0.r_2 =
      ((16 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex false [0, 1, 0, 1] 2 1 0)
        line28_0 :=
  charge_line (M := Host0.products) (P := run28_0.par_0) (T := run28_0.table) (ps := run28_0.parts)
      (rs := [(1, run28_0.FY)]) (qs := run28_0.labels) (e := 2) (Host0.matches_num d)
      (hostPhotons_spec 0).1 (by decide +kernel) (by decide) rfl run28_0.gram_ok (by decide +kernel)
      run28_0.reg_zero run28_0.tested (by decide +kernel)
      ⟨⟨_, by rw [run28_0.entry_1]; exact run28_0.clean_1⟩, trivial⟩ run28_0.labels_tested
      run28_0.labels_ok run28_0.entry_2 [0, 1, 0, 1] 2 1 0

/-- The line `0o1*01` on the host 0. -/
def line28_1 : List (Word.Point 4) := [.photon 0, .unit, .photon 1, .external, .photon 0, .photon 1]
/-- **The value of this line in the factor `charge [0, 1, 0, 1] place 2 j 1 k 0`**, from its run. -/
theorem value28_1 (d : ℝ) :
    (monomial (baseExponents [0, 1]
        (lineNos Host0.num (line28_1.map toLinePoint) ++ run28_1.par_0.ls)) : HostLabels) *
        labelValue d run28_1.r_2 =
      ((16 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex false [0, 1, 0, 1] 2 1 0)
        line28_1 :=
  charge_line (M := Host0.products) (P := run28_1.par_0) (T := run28_1.table) (ps := run28_1.parts)
      (rs := [(1, run28_1.FY)]) (qs := run28_1.labels) (e := 2) (Host0.matches_num d)
      (hostPhotons_spec 0).1 (by decide +kernel) (by decide) rfl run28_1.gram_ok (by decide +kernel)
      run28_1.reg_zero run28_1.tested (by decide +kernel)
      ⟨⟨_, by rw [run28_1.entry_1]; exact run28_1.clean_1⟩, trivial⟩ run28_1.labels_tested
      run28_1.labels_ok run28_1.entry_2 [0, 1, 0, 1] 2 1 0

/-- The line `010*1` on the host 0. -/
def line29_0 : List (Word.Point 4) := [.photon 0, .photon 1, .photon 0, .external, .photon 1]
/-- **The value of this line in the factor `charge [0, 1, 0, 1] place 3 j 0 k 0`**, from its run. -/
theorem value29_0 (d : ℝ) :
    (monomial (baseExponents [0, 1]
        (lineNos Host0.num (line29_0.map toLinePoint) ++ run29_0.par_0.ls)) : HostLabels) *
        labelValue d run29_0.r_2 =
      ((16 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex false [0, 1, 0, 1] 3 0 0)
        line29_0 :=
  charge_line (M := Host0.products) (P := run29_0.par_0) (T := run29_0.table) (ps := run29_0.parts)
      (rs := [(1, run29_0.FY)]) (qs := run29_0.labels) (e := 2) (Host0.matches_num d)
      (hostPhotons_spec 0).1 (by decide +kernel) (by decide) rfl run29_0.gram_ok (by decide +kernel)
      run29_0.reg_zero run29_0.tested (by decide +kernel)
      ⟨⟨_, by rw [run29_0.entry_1]; exact run29_0.clean_1⟩, trivial⟩ run29_0.labels_tested
      run29_0.labels_ok run29_0.entry_2 [0, 1, 0, 1] 3 0 0

/-- The line `010*o1` on the host 0. -/
def line30_0 : List (Word.Point 4) := [.photon 0, .photon 1, .photon 0, .external, .unit, .photon 1]
/-- **The value of this line in the factor `charge [0, 1, 0, 1] place 3 j 0 k 1`**, from its run. -/
theorem value30_0 (d : ℝ) :
    (monomial (baseExponents [0, 1]
        (lineNos Host0.num (line30_0.map toLinePoint) ++ run30_0.par_0.ls)) : HostLabels) *
        labelValue d run30_0.r_2 =
      ((16 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex false [0, 1, 0, 1] 3 0 1)
        line30_0 :=
  charge_line (M := Host0.products) (P := run30_0.par_0) (T := run30_0.table) (ps := run30_0.parts)
      (rs := [(1, run30_0.FY)]) (qs := run30_0.labels) (e := 2) (Host0.matches_num d)
      (hostPhotons_spec 0).1 (by decide +kernel) (by decide) rfl run30_0.gram_ok (by decide +kernel)
      run30_0.reg_zero run30_0.tested (by decide +kernel)
      ⟨⟨_, by rw [run30_0.entry_1]; exact run30_0.clean_1⟩, trivial⟩ run30_0.labels_tested
      run30_0.labels_ok run30_0.entry_2 [0, 1, 0, 1] 3 0 1

/-- The line `010o*1` on the host 0. -/
def line31_0 : List (Word.Point 4) := [.photon 0, .photon 1, .photon 0, .unit, .external, .photon 1]
/-- **The value of this line in the factor `charge [0, 1, 0, 1] place 3 j 1 k 0`**, from its run. -/
theorem value31_0 (d : ℝ) :
    (monomial (baseExponents [0, 1]
        (lineNos Host0.num (line31_0.map toLinePoint) ++ run31_0.par_0.ls)) : HostLabels) *
        labelValue d run31_0.r_2 =
      ((16 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex false [0, 1, 0, 1] 3 1 0)
        line31_0 :=
  charge_line (M := Host0.products) (P := run31_0.par_0) (T := run31_0.table) (ps := run31_0.parts)
      (rs := [(1, run31_0.FY)]) (qs := run31_0.labels) (e := 2) (Host0.matches_num d)
      (hostPhotons_spec 0).1 (by decide +kernel) (by decide) rfl run31_0.gram_ok (by decide +kernel)
      run31_0.reg_zero run31_0.tested (by decide +kernel)
      ⟨⟨_, by rw [run31_0.entry_1]; exact run31_0.clean_1⟩, trivial⟩ run31_0.labels_tested
      run31_0.labels_ok run31_0.entry_2 [0, 1, 0, 1] 3 1 0

/-- The line `01o0*1` on the host 0. -/
def line31_1 : List (Word.Point 4) := [.photon 0, .photon 1, .unit, .photon 0, .external, .photon 1]
/-- **The value of this line in the factor `charge [0, 1, 0, 1] place 3 j 1 k 0`**, from its run. -/
theorem value31_1 (d : ℝ) :
    (monomial (baseExponents [0, 1]
        (lineNos Host0.num (line31_1.map toLinePoint) ++ run31_1.par_0.ls)) : HostLabels) *
        labelValue d run31_1.r_2 =
      ((16 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex false [0, 1, 0, 1] 3 1 0)
        line31_1 :=
  charge_line (M := Host0.products) (P := run31_1.par_0) (T := run31_1.table) (ps := run31_1.parts)
      (rs := [(1, run31_1.FY)]) (qs := run31_1.labels) (e := 2) (Host0.matches_num d)
      (hostPhotons_spec 0).1 (by decide +kernel) (by decide) rfl run31_1.gram_ok (by decide +kernel)
      run31_1.reg_zero run31_1.tested (by decide +kernel)
      ⟨⟨_, by rw [run31_1.entry_1]; exact run31_1.clean_1⟩, trivial⟩ run31_1.labels_tested
      run31_1.labels_ok run31_1.entry_2 [0, 1, 0, 1] 3 1 0

/-- The line `0o10*1` on the host 0. -/
def line31_2 : List (Word.Point 4) := [.photon 0, .unit, .photon 1, .photon 0, .external, .photon 1]
/-- **The value of this line in the factor `charge [0, 1, 0, 1] place 3 j 1 k 0`**, from its run. -/
theorem value31_2 (d : ℝ) :
    (monomial (baseExponents [0, 1]
        (lineNos Host0.num (line31_2.map toLinePoint) ++ run31_2.par_0.ls)) : HostLabels) *
        labelValue d run31_2.r_2 =
      ((16 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex false [0, 1, 0, 1] 3 1 0)
        line31_2 :=
  charge_line (M := Host0.products) (P := run31_2.par_0) (T := run31_2.table) (ps := run31_2.parts)
      (rs := [(1, run31_2.FY)]) (qs := run31_2.labels) (e := 2) (Host0.matches_num d)
      (hostPhotons_spec 0).1 (by decide +kernel) (by decide) rfl run31_2.gram_ok (by decide +kernel)
      run31_2.reg_zero run31_2.tested (by decide +kernel)
      ⟨⟨_, by rw [run31_2.entry_1]; exact run31_2.clean_1⟩, trivial⟩ run31_2.labels_tested
      run31_2.labels_ok run31_2.entry_2 [0, 1, 0, 1] 3 1 0

/-- The line `0*10212` on the host 0. -/
def line32_0 : List (Word.Point 4) := [.photon 0, .external, .photon 1, .photon 0, .photon 2, .photon 1, .photon 2]
/-- **The value of this line in the factor `charge [0, 1, 0, 2, 1, 2] place 1 j 0 k 0`**, from its run. -/
theorem value32_0 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2]
        (lineNos Host0.num (line32_0.map toLinePoint) ++ run32_0.par_0.ls)) : HostLabels) *
        labelValue d run32_0.r_2 =
      ((16 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex false [0, 1, 0, 2, 1, 2] 1
        0 0) line32_0 :=
  charge_line (M := Host0.products) (P := run32_0.par_0) (T := run32_0.table) (ps := run32_0.parts)
      (rs := [(1, run32_0.FY)]) (qs := run32_0.labels) (e := 2) (Host0.matches_num d)
      (hostPhotons_spec 0).1 (by decide +kernel) (by decide) rfl run32_0.gram_ok (by decide +kernel)
      run32_0.reg_zero run32_0.tested (by decide +kernel)
      ⟨⟨_, by rw [run32_0.entry_1]; exact run32_0.clean_1⟩, trivial⟩ run32_0.labels_tested
      run32_0.labels_ok run32_0.entry_2 [0, 1, 0, 2, 1, 2] 1 0 0

/-- The line `01*0212` on the host 0. -/
def line33_0 : List (Word.Point 4) := [.photon 0, .photon 1, .external, .photon 0, .photon 2, .photon 1, .photon 2]
/-- **The value of this line in the factor `charge [0, 1, 0, 2, 1, 2] place 2 j 0 k 0`**, from its run. -/
theorem value33_0 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2]
        (lineNos Host0.num (line33_0.map toLinePoint) ++ run33_0.par_0.ls)) : HostLabels) *
        labelValue d run33_0.r_2 =
      ((16 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex false [0, 1, 0, 2, 1, 2] 2
        0 0) line33_0 :=
  charge_line (M := Host0.products) (P := run33_0.par_0) (T := run33_0.table) (ps := run33_0.parts)
      (rs := [(1, run33_0.FY)]) (qs := run33_0.labels) (e := 2) (Host0.matches_num d)
      (hostPhotons_spec 0).1 (by decide +kernel) (by decide) rfl run33_0.gram_ok (by decide +kernel)
      run33_0.reg_zero run33_0.tested (by decide +kernel)
      ⟨⟨_, by rw [run33_0.entry_1]; exact run33_0.clean_1⟩, trivial⟩ run33_0.labels_tested
      run33_0.labels_ok run33_0.entry_2 [0, 1, 0, 2, 1, 2] 2 0 0

/-- The line `010*212` on the host 0. -/
def line34_0 : List (Word.Point 4) := [.photon 0, .photon 1, .photon 0, .external, .photon 2, .photon 1, .photon 2]
/-- **The value of this line in the factor `charge [0, 1, 0, 2, 1, 2] place 3 j 0 k 0`**, from its run. -/
theorem value34_0 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2]
        (lineNos Host0.num (line34_0.map toLinePoint) ++ run34_0.par_0.ls)) : HostLabels) *
        labelValue d run34_0.r_2 =
      ((16 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex false [0, 1, 0, 2, 1, 2] 3
        0 0) line34_0 :=
  charge_line (M := Host0.products) (P := run34_0.par_0) (T := run34_0.table) (ps := run34_0.parts)
      (rs := [(1, run34_0.FY)]) (qs := run34_0.labels) (e := 2) (Host0.matches_num d)
      (hostPhotons_spec 0).1 (by decide +kernel) (by decide) rfl run34_0.gram_ok (by decide +kernel)
      run34_0.reg_zero run34_0.tested (by decide +kernel)
      ⟨⟨_, by rw [run34_0.entry_1]; exact run34_0.clean_1⟩, trivial⟩ run34_0.labels_tested
      run34_0.labels_ok run34_0.entry_2 [0, 1, 0, 2, 1, 2] 3 0 0

/-- The line `0102*12` on the host 0. -/
def line35_0 : List (Word.Point 4) := [.photon 0, .photon 1, .photon 0, .photon 2, .external, .photon 1, .photon 2]
/-- **The value of this line in the factor `charge [0, 1, 0, 2, 1, 2] place 4 j 0 k 0`**, from its run. -/
theorem value35_0 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2]
        (lineNos Host0.num (line35_0.map toLinePoint) ++ run35_0.par_0.ls)) : HostLabels) *
        labelValue d run35_0.r_2 =
      ((16 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex false [0, 1, 0, 2, 1, 2] 4
        0 0) line35_0 :=
  charge_line (M := Host0.products) (P := run35_0.par_0) (T := run35_0.table) (ps := run35_0.parts)
      (rs := [(1, run35_0.FY)]) (qs := run35_0.labels) (e := 2) (Host0.matches_num d)
      (hostPhotons_spec 0).1 (by decide +kernel) (by decide) rfl run35_0.gram_ok (by decide +kernel)
      run35_0.reg_zero run35_0.tested (by decide +kernel)
      ⟨⟨_, by rw [run35_0.entry_1]; exact run35_0.clean_1⟩, trivial⟩ run35_0.labels_tested
      run35_0.labels_ok run35_0.entry_2 [0, 1, 0, 2, 1, 2] 4 0 0

/-- The line `01021*2` on the host 0. -/
def line36_0 : List (Word.Point 4) := [.photon 0, .photon 1, .photon 0, .photon 2, .photon 1, .external, .photon 2]
/-- **The value of this line in the factor `charge [0, 1, 0, 2, 1, 2] place 5 j 0 k 0`**, from its run. -/
theorem value36_0 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2]
        (lineNos Host0.num (line36_0.map toLinePoint) ++ run36_0.par_0.ls)) : HostLabels) *
        labelValue d run36_0.r_2 =
      ((16 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex false [0, 1, 0, 2, 1, 2] 5
        0 0) line36_0 :=
  charge_line (M := Host0.products) (P := run36_0.par_0) (T := run36_0.table) (ps := run36_0.parts)
      (rs := [(1, run36_0.FY)]) (qs := run36_0.labels) (e := 2) (Host0.matches_num d)
      (hostPhotons_spec 0).1 (by decide +kernel) (by decide) rfl run36_0.gram_ok (by decide +kernel)
      run36_0.reg_zero run36_0.tested (by decide +kernel)
      ⟨⟨_, by rw [run36_0.entry_1]; exact run36_0.clean_1⟩, trivial⟩ run36_0.labels_tested
      run36_0.labels_ok run36_0.entry_2 [0, 1, 0, 2, 1, 2] 5 0 0

/-- The line `0*10221` on the host 0. -/
def line37_0 : List (Word.Point 4) := [.photon 0, .external, .photon 1, .photon 0, .photon 2, .photon 2, .photon 1]
/-- **The value of this line in the factor `charge [0, 1, 0, 2, 2, 1] place 1 j 0 k 0`**, from its run. -/
theorem value37_0 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2]
        (lineNos Host0.num (line37_0.map toLinePoint) ++ run37_0.par_0.ls)) : HostLabels) *
        labelValue d run37_0.r_2 =
      ((16 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex false [0, 1, 0, 2, 2, 1] 1
        0 0) line37_0 :=
  charge_line (M := Host0.products) (P := run37_0.par_0) (T := run37_0.table) (ps := run37_0.parts)
      (rs := [(1, run37_0.FY)]) (qs := run37_0.labels) (e := 2) (Host0.matches_num d)
      (hostPhotons_spec 0).1 (by decide +kernel) (by decide) rfl run37_0.gram_ok (by decide +kernel)
      run37_0.reg_zero run37_0.tested (by decide +kernel)
      ⟨⟨_, by rw [run37_0.entry_1]; exact run37_0.clean_1⟩, trivial⟩ run37_0.labels_tested
      run37_0.labels_ok run37_0.entry_2 [0, 1, 0, 2, 2, 1] 1 0 0

/-- The line `01*0221` on the host 0. -/
def line38_0 : List (Word.Point 4) := [.photon 0, .photon 1, .external, .photon 0, .photon 2, .photon 2, .photon 1]
/-- **The value of this line in the factor `charge [0, 1, 0, 2, 2, 1] place 2 j 0 k 0`**, from its run. -/
theorem value38_0 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2]
        (lineNos Host0.num (line38_0.map toLinePoint) ++ run38_0.par_0.ls)) : HostLabels) *
        labelValue d run38_0.r_2 =
      ((16 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex false [0, 1, 0, 2, 2, 1] 2
        0 0) line38_0 :=
  charge_line (M := Host0.products) (P := run38_0.par_0) (T := run38_0.table) (ps := run38_0.parts)
      (rs := [(1, run38_0.FY)]) (qs := run38_0.labels) (e := 2) (Host0.matches_num d)
      (hostPhotons_spec 0).1 (by decide +kernel) (by decide) rfl run38_0.gram_ok (by decide +kernel)
      run38_0.reg_zero run38_0.tested (by decide +kernel)
      ⟨⟨_, by rw [run38_0.entry_1]; exact run38_0.clean_1⟩, trivial⟩ run38_0.labels_tested
      run38_0.labels_ok run38_0.entry_2 [0, 1, 0, 2, 2, 1] 2 0 0

/-- The line `010*221` on the host 0. -/
def line39_0 : List (Word.Point 4) := [.photon 0, .photon 1, .photon 0, .external, .photon 2, .photon 2, .photon 1]
/-- **The value of this line in the factor `charge [0, 1, 0, 2, 2, 1] place 3 j 0 k 0`**, from its run. -/
theorem value39_0 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2]
        (lineNos Host0.num (line39_0.map toLinePoint) ++ run39_0.par_0.ls)) : HostLabels) *
        labelValue d run39_0.r_2 =
      ((16 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex false [0, 1, 0, 2, 2, 1] 3
        0 0) line39_0 :=
  charge_line (M := Host0.products) (P := run39_0.par_0) (T := run39_0.table) (ps := run39_0.parts)
      (rs := [(1, run39_0.FY)]) (qs := run39_0.labels) (e := 2) (Host0.matches_num d)
      (hostPhotons_spec 0).1 (by decide +kernel) (by decide) rfl run39_0.gram_ok (by decide +kernel)
      run39_0.reg_zero run39_0.tested (by decide +kernel)
      ⟨⟨_, by rw [run39_0.entry_1]; exact run39_0.clean_1⟩, trivial⟩ run39_0.labels_tested
      run39_0.labels_ok run39_0.entry_2 [0, 1, 0, 2, 2, 1] 3 0 0

/-- The line `0102*21` on the host 0. -/
def line40_0 : List (Word.Point 4) := [.photon 0, .photon 1, .photon 0, .photon 2, .external, .photon 2, .photon 1]
/-- **The value of this line in the factor `charge [0, 1, 0, 2, 2, 1] place 4 j 0 k 0`**, from its run. -/
theorem value40_0 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2]
        (lineNos Host0.num (line40_0.map toLinePoint) ++ run40_0.par_0.ls)) : HostLabels) *
        labelValue d run40_0.r_2 =
      ((16 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex false [0, 1, 0, 2, 2, 1] 4
        0 0) line40_0 :=
  charge_line (M := Host0.products) (P := run40_0.par_0) (T := run40_0.table) (ps := run40_0.parts)
      (rs := [(1, run40_0.FY)]) (qs := run40_0.labels) (e := 2) (Host0.matches_num d)
      (hostPhotons_spec 0).1 (by decide +kernel) (by decide) rfl run40_0.gram_ok (by decide +kernel)
      run40_0.reg_zero run40_0.tested (by decide +kernel)
      ⟨⟨_, by rw [run40_0.entry_1]; exact run40_0.clean_1⟩, trivial⟩ run40_0.labels_tested
      run40_0.labels_ok run40_0.entry_2 [0, 1, 0, 2, 2, 1] 4 0 0

/-- The line `01022*1` on the host 0. -/
def line41_0 : List (Word.Point 4) := [.photon 0, .photon 1, .photon 0, .photon 2, .photon 2, .external, .photon 1]
/-- **The value of this line in the factor `charge [0, 1, 0, 2, 2, 1] place 5 j 0 k 0`**, from its run. -/
theorem value41_0 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2]
        (lineNos Host0.num (line41_0.map toLinePoint) ++ run41_0.par_0.ls)) : HostLabels) *
        labelValue d run41_0.r_2 =
      ((16 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex false [0, 1, 0, 2, 2, 1] 5
        0 0) line41_0 :=
  charge_line (M := Host0.products) (P := run41_0.par_0) (T := run41_0.table) (ps := run41_0.parts)
      (rs := [(1, run41_0.FY)]) (qs := run41_0.labels) (e := 2) (Host0.matches_num d)
      (hostPhotons_spec 0).1 (by decide +kernel) (by decide) rfl run41_0.gram_ok (by decide +kernel)
      run41_0.reg_zero run41_0.tested (by decide +kernel)
      ⟨⟨_, by rw [run41_0.entry_1]; exact run41_0.clean_1⟩, trivial⟩ run41_0.labels_tested
      run41_0.labels_ok run41_0.entry_2 [0, 1, 0, 2, 2, 1] 5 0 0

/-- The line `0*110` on the host 0. -/
def line42_0 : List (Word.Point 4) := [.photon 0, .external, .photon 1, .photon 1, .photon 0]
/-- **The value of this line in the factor `charge [0, 1, 1, 0] place 1 j 0 k 0`**, from its run. -/
theorem value42_0 (d : ℝ) :
    (monomial (baseExponents [0, 1]
        (lineNos Host0.num (line42_0.map toLinePoint) ++ run42_0.par_0.ls)) : HostLabels) *
        labelValue d run42_0.r_2 =
      ((16 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex false [0, 1, 1, 0] 1 0 0)
        line42_0 :=
  charge_line (M := Host0.products) (P := run42_0.par_0) (T := run42_0.table) (ps := run42_0.parts)
      (rs := [(1, run42_0.FY)]) (qs := run42_0.labels) (e := 2) (Host0.matches_num d)
      (hostPhotons_spec 0).1 (by decide +kernel) (by decide) rfl run42_0.gram_ok (by decide +kernel)
      run42_0.reg_zero run42_0.tested (by decide +kernel)
      ⟨⟨_, by rw [run42_0.entry_1]; exact run42_0.clean_1⟩, trivial⟩ run42_0.labels_tested
      run42_0.labels_ok run42_0.entry_2 [0, 1, 1, 0] 1 0 0

/-- The line `0*11o0` on the host 0. -/
def line43_0 : List (Word.Point 4) := [.photon 0, .external, .photon 1, .photon 1, .unit, .photon 0]
/-- **The value of this line in the factor `charge [0, 1, 1, 0] place 1 j 0 k 1`**, from its run. -/
theorem value43_0 (d : ℝ) :
    (monomial (baseExponents [0, 1]
        (lineNos Host0.num (line43_0.map toLinePoint) ++ run43_0.par_0.ls)) : HostLabels) *
        labelValue d run43_0.r_2 =
      ((16 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex false [0, 1, 1, 0] 1 0 1)
        line43_0 :=
  charge_line (M := Host0.products) (P := run43_0.par_0) (T := run43_0.table) (ps := run43_0.parts)
      (rs := [(1, run43_0.FY)]) (qs := run43_0.labels) (e := 2) (Host0.matches_num d)
      (hostPhotons_spec 0).1 (by decide +kernel) (by decide) rfl run43_0.gram_ok (by decide +kernel)
      run43_0.reg_zero run43_0.tested (by decide +kernel)
      ⟨⟨_, by rw [run43_0.entry_1]; exact run43_0.clean_1⟩, trivial⟩ run43_0.labels_tested
      run43_0.labels_ok run43_0.entry_2 [0, 1, 1, 0] 1 0 1

/-- The line `0*1o10` on the host 0. -/
def line43_1 : List (Word.Point 4) := [.photon 0, .external, .photon 1, .unit, .photon 1, .photon 0]
/-- **The value of this line in the factor `charge [0, 1, 1, 0] place 1 j 0 k 1`**, from its run. -/
theorem value43_1 (d : ℝ) :
    (monomial (baseExponents [0, 1]
        (lineNos Host0.num (line43_1.map toLinePoint) ++ run43_1.par_0.ls)) : HostLabels) *
        labelValue d run43_1.r_2 =
      ((16 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex false [0, 1, 1, 0] 1 0 1)
        line43_1 :=
  charge_line (M := Host0.products) (P := run43_1.par_0) (T := run43_1.table) (ps := run43_1.parts)
      (rs := [(1, run43_1.FY)]) (qs := run43_1.labels) (e := 2) (Host0.matches_num d)
      (hostPhotons_spec 0).1 (by decide +kernel) (by decide) rfl run43_1.gram_ok (by decide +kernel)
      run43_1.reg_zero run43_1.tested (by decide +kernel)
      ⟨⟨_, by rw [run43_1.entry_1]; exact run43_1.clean_1⟩, trivial⟩ run43_1.labels_tested
      run43_1.labels_ok run43_1.entry_2 [0, 1, 1, 0] 1 0 1

/-- The line `0*o110` on the host 0. -/
def line43_2 : List (Word.Point 4) := [.photon 0, .external, .unit, .photon 1, .photon 1, .photon 0]
/-- **The value of this line in the factor `charge [0, 1, 1, 0] place 1 j 0 k 1`**, from its run. -/
theorem value43_2 (d : ℝ) :
    (monomial (baseExponents [0, 1]
        (lineNos Host0.num (line43_2.map toLinePoint) ++ run43_2.par_0.ls)) : HostLabels) *
        labelValue d run43_2.r_2 =
      ((16 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex false [0, 1, 1, 0] 1 0 1)
        line43_2 :=
  charge_line (M := Host0.products) (P := run43_2.par_0) (T := run43_2.table) (ps := run43_2.parts)
      (rs := [(1, run43_2.FY)]) (qs := run43_2.labels) (e := 2) (Host0.matches_num d)
      (hostPhotons_spec 0).1 (by decide +kernel) (by decide) rfl run43_2.gram_ok (by decide +kernel)
      run43_2.reg_zero run43_2.tested (by decide +kernel)
      ⟨⟨_, by rw [run43_2.entry_1]; exact run43_2.clean_1⟩, trivial⟩ run43_2.labels_tested
      run43_2.labels_ok run43_2.entry_2 [0, 1, 1, 0] 1 0 1

/-- The line `0o*110` on the host 0. -/
def line44_0 : List (Word.Point 4) := [.photon 0, .unit, .external, .photon 1, .photon 1, .photon 0]
/-- **The value of this line in the factor `charge [0, 1, 1, 0] place 1 j 1 k 0`**, from its run. -/
theorem value44_0 (d : ℝ) :
    (monomial (baseExponents [0, 1]
        (lineNos Host0.num (line44_0.map toLinePoint) ++ run44_0.par_0.ls)) : HostLabels) *
        labelValue d run44_0.r_2 =
      ((16 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex false [0, 1, 1, 0] 1 1 0)
        line44_0 :=
  charge_line (M := Host0.products) (P := run44_0.par_0) (T := run44_0.table) (ps := run44_0.parts)
      (rs := [(1, run44_0.FY)]) (qs := run44_0.labels) (e := 2) (Host0.matches_num d)
      (hostPhotons_spec 0).1 (by decide +kernel) (by decide) rfl run44_0.gram_ok (by decide +kernel)
      run44_0.reg_zero run44_0.tested (by decide +kernel)
      ⟨⟨_, by rw [run44_0.entry_1]; exact run44_0.clean_1⟩, trivial⟩ run44_0.labels_tested
      run44_0.labels_ok run44_0.entry_2 [0, 1, 1, 0] 1 1 0

/-- The line `01*10` on the host 0. -/
def line45_0 : List (Word.Point 4) := [.photon 0, .photon 1, .external, .photon 1, .photon 0]
/-- **The value of this line in the factor `charge [0, 1, 1, 0] place 2 j 0 k 0`**, from its run. -/
theorem value45_0 (d : ℝ) :
    (monomial (baseExponents [0, 1]
        (lineNos Host0.num (line45_0.map toLinePoint) ++ run45_0.par_0.ls)) : HostLabels) *
        labelValue d run45_0.r_2 =
      ((16 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex false [0, 1, 1, 0] 2 0 0)
        line45_0 :=
  charge_line (M := Host0.products) (P := run45_0.par_0) (T := run45_0.table) (ps := run45_0.parts)
      (rs := [(1, run45_0.FY)]) (qs := run45_0.labels) (e := 2) (Host0.matches_num d)
      (hostPhotons_spec 0).1 (by decide +kernel) (by decide) rfl run45_0.gram_ok (by decide +kernel)
      run45_0.reg_zero run45_0.tested (by decide +kernel)
      ⟨⟨_, by rw [run45_0.entry_1]; exact run45_0.clean_1⟩, trivial⟩ run45_0.labels_tested
      run45_0.labels_ok run45_0.entry_2 [0, 1, 1, 0] 2 0 0

/-- The line `01*1o0` on the host 0. -/
def line46_0 : List (Word.Point 4) := [.photon 0, .photon 1, .external, .photon 1, .unit, .photon 0]
/-- **The value of this line in the factor `charge [0, 1, 1, 0] place 2 j 0 k 1`**, from its run. -/
theorem value46_0 (d : ℝ) :
    (monomial (baseExponents [0, 1]
        (lineNos Host0.num (line46_0.map toLinePoint) ++ run46_0.par_0.ls)) : HostLabels) *
        labelValue d run46_0.r_2 =
      ((16 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex false [0, 1, 1, 0] 2 0 1)
        line46_0 :=
  charge_line (M := Host0.products) (P := run46_0.par_0) (T := run46_0.table) (ps := run46_0.parts)
      (rs := [(1, run46_0.FY)]) (qs := run46_0.labels) (e := 2) (Host0.matches_num d)
      (hostPhotons_spec 0).1 (by decide +kernel) (by decide) rfl run46_0.gram_ok (by decide +kernel)
      run46_0.reg_zero run46_0.tested (by decide +kernel)
      ⟨⟨_, by rw [run46_0.entry_1]; exact run46_0.clean_1⟩, trivial⟩ run46_0.labels_tested
      run46_0.labels_ok run46_0.entry_2 [0, 1, 1, 0] 2 0 1

/-- The line `01*o10` on the host 0. -/
def line46_1 : List (Word.Point 4) := [.photon 0, .photon 1, .external, .unit, .photon 1, .photon 0]
/-- **The value of this line in the factor `charge [0, 1, 1, 0] place 2 j 0 k 1`**, from its run. -/
theorem value46_1 (d : ℝ) :
    (monomial (baseExponents [0, 1]
        (lineNos Host0.num (line46_1.map toLinePoint) ++ run46_1.par_0.ls)) : HostLabels) *
        labelValue d run46_1.r_2 =
      ((16 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex false [0, 1, 1, 0] 2 0 1)
        line46_1 :=
  charge_line (M := Host0.products) (P := run46_1.par_0) (T := run46_1.table) (ps := run46_1.parts)
      (rs := [(1, run46_1.FY)]) (qs := run46_1.labels) (e := 2) (Host0.matches_num d)
      (hostPhotons_spec 0).1 (by decide +kernel) (by decide) rfl run46_1.gram_ok (by decide +kernel)
      run46_1.reg_zero run46_1.tested (by decide +kernel)
      ⟨⟨_, by rw [run46_1.entry_1]; exact run46_1.clean_1⟩, trivial⟩ run46_1.labels_tested
      run46_1.labels_ok run46_1.entry_2 [0, 1, 1, 0] 2 0 1

/-- The line `01o*10` on the host 0. -/
def line47_0 : List (Word.Point 4) := [.photon 0, .photon 1, .unit, .external, .photon 1, .photon 0]
/-- **The value of this line in the factor `charge [0, 1, 1, 0] place 2 j 1 k 0`**, from its run. -/
theorem value47_0 (d : ℝ) :
    (monomial (baseExponents [0, 1]
        (lineNos Host0.num (line47_0.map toLinePoint) ++ run47_0.par_0.ls)) : HostLabels) *
        labelValue d run47_0.r_2 =
      ((16 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex false [0, 1, 1, 0] 2 1 0)
        line47_0 :=
  charge_line (M := Host0.products) (P := run47_0.par_0) (T := run47_0.table) (ps := run47_0.parts)
      (rs := [(1, run47_0.FY)]) (qs := run47_0.labels) (e := 2) (Host0.matches_num d)
      (hostPhotons_spec 0).1 (by decide +kernel) (by decide) rfl run47_0.gram_ok (by decide +kernel)
      run47_0.reg_zero run47_0.tested (by decide +kernel)
      ⟨⟨_, by rw [run47_0.entry_1]; exact run47_0.clean_1⟩, trivial⟩ run47_0.labels_tested
      run47_0.labels_ok run47_0.entry_2 [0, 1, 1, 0] 2 1 0

/-- The line `0o1*10` on the host 0. -/
def line47_1 : List (Word.Point 4) := [.photon 0, .unit, .photon 1, .external, .photon 1, .photon 0]
/-- **The value of this line in the factor `charge [0, 1, 1, 0] place 2 j 1 k 0`**, from its run. -/
theorem value47_1 (d : ℝ) :
    (monomial (baseExponents [0, 1]
        (lineNos Host0.num (line47_1.map toLinePoint) ++ run47_1.par_0.ls)) : HostLabels) *
        labelValue d run47_1.r_2 =
      ((16 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex false [0, 1, 1, 0] 2 1 0)
        line47_1 :=
  charge_line (M := Host0.products) (P := run47_1.par_0) (T := run47_1.table) (ps := run47_1.parts)
      (rs := [(1, run47_1.FY)]) (qs := run47_1.labels) (e := 2) (Host0.matches_num d)
      (hostPhotons_spec 0).1 (by decide +kernel) (by decide) rfl run47_1.gram_ok (by decide +kernel)
      run47_1.reg_zero run47_1.tested (by decide +kernel)
      ⟨⟨_, by rw [run47_1.entry_1]; exact run47_1.clean_1⟩, trivial⟩ run47_1.labels_tested
      run47_1.labels_ok run47_1.entry_2 [0, 1, 1, 0] 2 1 0

/-- The line `011*0` on the host 0. -/
def line48_0 : List (Word.Point 4) := [.photon 0, .photon 1, .photon 1, .external, .photon 0]
/-- **The value of this line in the factor `charge [0, 1, 1, 0] place 3 j 0 k 0`**, from its run. -/
theorem value48_0 (d : ℝ) :
    (monomial (baseExponents [0, 1]
        (lineNos Host0.num (line48_0.map toLinePoint) ++ run48_0.par_0.ls)) : HostLabels) *
        labelValue d run48_0.r_2 =
      ((16 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex false [0, 1, 1, 0] 3 0 0)
        line48_0 :=
  charge_line (M := Host0.products) (P := run48_0.par_0) (T := run48_0.table) (ps := run48_0.parts)
      (rs := [(1, run48_0.FY)]) (qs := run48_0.labels) (e := 2) (Host0.matches_num d)
      (hostPhotons_spec 0).1 (by decide +kernel) (by decide) rfl run48_0.gram_ok (by decide +kernel)
      run48_0.reg_zero run48_0.tested (by decide +kernel)
      ⟨⟨_, by rw [run48_0.entry_1]; exact run48_0.clean_1⟩, trivial⟩ run48_0.labels_tested
      run48_0.labels_ok run48_0.entry_2 [0, 1, 1, 0] 3 0 0

/-- The line `011*o0` on the host 0. -/
def line49_0 : List (Word.Point 4) := [.photon 0, .photon 1, .photon 1, .external, .unit, .photon 0]
/-- **The value of this line in the factor `charge [0, 1, 1, 0] place 3 j 0 k 1`**, from its run. -/
theorem value49_0 (d : ℝ) :
    (monomial (baseExponents [0, 1]
        (lineNos Host0.num (line49_0.map toLinePoint) ++ run49_0.par_0.ls)) : HostLabels) *
        labelValue d run49_0.r_2 =
      ((16 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex false [0, 1, 1, 0] 3 0 1)
        line49_0 :=
  charge_line (M := Host0.products) (P := run49_0.par_0) (T := run49_0.table) (ps := run49_0.parts)
      (rs := [(1, run49_0.FY)]) (qs := run49_0.labels) (e := 2) (Host0.matches_num d)
      (hostPhotons_spec 0).1 (by decide +kernel) (by decide) rfl run49_0.gram_ok (by decide +kernel)
      run49_0.reg_zero run49_0.tested (by decide +kernel)
      ⟨⟨_, by rw [run49_0.entry_1]; exact run49_0.clean_1⟩, trivial⟩ run49_0.labels_tested
      run49_0.labels_ok run49_0.entry_2 [0, 1, 1, 0] 3 0 1

/-- The line `011o*0` on the host 0. -/
def line50_0 : List (Word.Point 4) := [.photon 0, .photon 1, .photon 1, .unit, .external, .photon 0]
/-- **The value of this line in the factor `charge [0, 1, 1, 0] place 3 j 1 k 0`**, from its run. -/
theorem value50_0 (d : ℝ) :
    (monomial (baseExponents [0, 1]
        (lineNos Host0.num (line50_0.map toLinePoint) ++ run50_0.par_0.ls)) : HostLabels) *
        labelValue d run50_0.r_2 =
      ((16 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex false [0, 1, 1, 0] 3 1 0)
        line50_0 :=
  charge_line (M := Host0.products) (P := run50_0.par_0) (T := run50_0.table) (ps := run50_0.parts)
      (rs := [(1, run50_0.FY)]) (qs := run50_0.labels) (e := 2) (Host0.matches_num d)
      (hostPhotons_spec 0).1 (by decide +kernel) (by decide) rfl run50_0.gram_ok (by decide +kernel)
      run50_0.reg_zero run50_0.tested (by decide +kernel)
      ⟨⟨_, by rw [run50_0.entry_1]; exact run50_0.clean_1⟩, trivial⟩ run50_0.labels_tested
      run50_0.labels_ok run50_0.entry_2 [0, 1, 1, 0] 3 1 0

/-- The line `01o1*0` on the host 0. -/
def line50_1 : List (Word.Point 4) := [.photon 0, .photon 1, .unit, .photon 1, .external, .photon 0]
/-- **The value of this line in the factor `charge [0, 1, 1, 0] place 3 j 1 k 0`**, from its run. -/
theorem value50_1 (d : ℝ) :
    (monomial (baseExponents [0, 1]
        (lineNos Host0.num (line50_1.map toLinePoint) ++ run50_1.par_0.ls)) : HostLabels) *
        labelValue d run50_1.r_2 =
      ((16 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex false [0, 1, 1, 0] 3 1 0)
        line50_1 :=
  charge_line (M := Host0.products) (P := run50_1.par_0) (T := run50_1.table) (ps := run50_1.parts)
      (rs := [(1, run50_1.FY)]) (qs := run50_1.labels) (e := 2) (Host0.matches_num d)
      (hostPhotons_spec 0).1 (by decide +kernel) (by decide) rfl run50_1.gram_ok (by decide +kernel)
      run50_1.reg_zero run50_1.tested (by decide +kernel)
      ⟨⟨_, by rw [run50_1.entry_1]; exact run50_1.clean_1⟩, trivial⟩ run50_1.labels_tested
      run50_1.labels_ok run50_1.entry_2 [0, 1, 1, 0] 3 1 0

/-- The line `0o11*0` on the host 0. -/
def line50_2 : List (Word.Point 4) := [.photon 0, .unit, .photon 1, .photon 1, .external, .photon 0]
/-- **The value of this line in the factor `charge [0, 1, 1, 0] place 3 j 1 k 0`**, from its run. -/
theorem value50_2 (d : ℝ) :
    (monomial (baseExponents [0, 1]
        (lineNos Host0.num (line50_2.map toLinePoint) ++ run50_2.par_0.ls)) : HostLabels) *
        labelValue d run50_2.r_2 =
      ((16 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex false [0, 1, 1, 0] 3 1 0)
        line50_2 :=
  charge_line (M := Host0.products) (P := run50_2.par_0) (T := run50_2.table) (ps := run50_2.parts)
      (rs := [(1, run50_2.FY)]) (qs := run50_2.labels) (e := 2) (Host0.matches_num d)
      (hostPhotons_spec 0).1 (by decide +kernel) (by decide) rfl run50_2.gram_ok (by decide +kernel)
      run50_2.reg_zero run50_2.tested (by decide +kernel)
      ⟨⟨_, by rw [run50_2.entry_1]; exact run50_2.clean_1⟩, trivial⟩ run50_2.labels_tested
      run50_2.labels_ok run50_2.entry_2 [0, 1, 1, 0] 3 1 0

/-- The line `1*00212` on the host 0. -/
def line51_0 : List (Word.Point 4) := [.photon 1, .external, .photon 0, .photon 0, .photon 2, .photon 1, .photon 2]
/-- **The value of this line in the factor `charge [1, 0, 0, 2, 1, 2] place 1 j 0 k 0`**, from its run. -/
theorem value51_0 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2]
        (lineNos Host0.num (line51_0.map toLinePoint) ++ run51_0.par_0.ls)) : HostLabels) *
        labelValue d run51_0.r_2 =
      ((16 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex false [1, 0, 0, 2, 1, 2] 1
        0 0) line51_0 :=
  charge_line (M := Host0.products) (P := run51_0.par_0) (T := run51_0.table) (ps := run51_0.parts)
      (rs := [(1, run51_0.FY)]) (qs := run51_0.labels) (e := 2) (Host0.matches_num d)
      (hostPhotons_spec 0).1 (by decide +kernel) (by decide) rfl run51_0.gram_ok (by decide +kernel)
      run51_0.reg_zero run51_0.tested (by decide +kernel)
      ⟨⟨_, by rw [run51_0.entry_1]; exact run51_0.clean_1⟩, trivial⟩ run51_0.labels_tested
      run51_0.labels_ok run51_0.entry_2 [1, 0, 0, 2, 1, 2] 1 0 0

/-- The line `10*0212` on the host 0. -/
def line52_0 : List (Word.Point 4) := [.photon 1, .photon 0, .external, .photon 0, .photon 2, .photon 1, .photon 2]
/-- **The value of this line in the factor `charge [1, 0, 0, 2, 1, 2] place 2 j 0 k 0`**, from its run. -/
theorem value52_0 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2]
        (lineNos Host0.num (line52_0.map toLinePoint) ++ run52_0.par_0.ls)) : HostLabels) *
        labelValue d run52_0.r_2 =
      ((16 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex false [1, 0, 0, 2, 1, 2] 2
        0 0) line52_0 :=
  charge_line (M := Host0.products) (P := run52_0.par_0) (T := run52_0.table) (ps := run52_0.parts)
      (rs := [(1, run52_0.FY)]) (qs := run52_0.labels) (e := 2) (Host0.matches_num d)
      (hostPhotons_spec 0).1 (by decide +kernel) (by decide) rfl run52_0.gram_ok (by decide +kernel)
      run52_0.reg_zero run52_0.tested (by decide +kernel)
      ⟨⟨_, by rw [run52_0.entry_1]; exact run52_0.clean_1⟩, trivial⟩ run52_0.labels_tested
      run52_0.labels_ok run52_0.entry_2 [1, 0, 0, 2, 1, 2] 2 0 0

/-- The line `100*212` on the host 0. -/
def line53_0 : List (Word.Point 4) := [.photon 1, .photon 0, .photon 0, .external, .photon 2, .photon 1, .photon 2]
/-- **The value of this line in the factor `charge [1, 0, 0, 2, 1, 2] place 3 j 0 k 0`**, from its run. -/
theorem value53_0 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2]
        (lineNos Host0.num (line53_0.map toLinePoint) ++ run53_0.par_0.ls)) : HostLabels) *
        labelValue d run53_0.r_2 =
      ((16 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex false [1, 0, 0, 2, 1, 2] 3
        0 0) line53_0 :=
  charge_line (M := Host0.products) (P := run53_0.par_0) (T := run53_0.table) (ps := run53_0.parts)
      (rs := [(1, run53_0.FY)]) (qs := run53_0.labels) (e := 2) (Host0.matches_num d)
      (hostPhotons_spec 0).1 (by decide +kernel) (by decide) rfl run53_0.gram_ok (by decide +kernel)
      run53_0.reg_zero run53_0.tested (by decide +kernel)
      ⟨⟨_, by rw [run53_0.entry_1]; exact run53_0.clean_1⟩, trivial⟩ run53_0.labels_tested
      run53_0.labels_ok run53_0.entry_2 [1, 0, 0, 2, 1, 2] 3 0 0

/-- The line `1002*12` on the host 0. -/
def line54_0 : List (Word.Point 4) := [.photon 1, .photon 0, .photon 0, .photon 2, .external, .photon 1, .photon 2]
/-- **The value of this line in the factor `charge [1, 0, 0, 2, 1, 2] place 4 j 0 k 0`**, from its run. -/
theorem value54_0 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2]
        (lineNos Host0.num (line54_0.map toLinePoint) ++ run54_0.par_0.ls)) : HostLabels) *
        labelValue d run54_0.r_2 =
      ((16 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex false [1, 0, 0, 2, 1, 2] 4
        0 0) line54_0 :=
  charge_line (M := Host0.products) (P := run54_0.par_0) (T := run54_0.table) (ps := run54_0.parts)
      (rs := [(1, run54_0.FY)]) (qs := run54_0.labels) (e := 2) (Host0.matches_num d)
      (hostPhotons_spec 0).1 (by decide +kernel) (by decide) rfl run54_0.gram_ok (by decide +kernel)
      run54_0.reg_zero run54_0.tested (by decide +kernel)
      ⟨⟨_, by rw [run54_0.entry_1]; exact run54_0.clean_1⟩, trivial⟩ run54_0.labels_tested
      run54_0.labels_ok run54_0.entry_2 [1, 0, 0, 2, 1, 2] 4 0 0

/-- The line `10021*2` on the host 0. -/
def line55_0 : List (Word.Point 4) := [.photon 1, .photon 0, .photon 0, .photon 2, .photon 1, .external, .photon 2]
/-- **The value of this line in the factor `charge [1, 0, 0, 2, 1, 2] place 5 j 0 k 0`**, from its run. -/
theorem value55_0 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2]
        (lineNos Host0.num (line55_0.map toLinePoint) ++ run55_0.par_0.ls)) : HostLabels) *
        labelValue d run55_0.r_2 =
      ((16 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex false [1, 0, 0, 2, 1, 2] 5
        0 0) line55_0 :=
  charge_line (M := Host0.products) (P := run55_0.par_0) (T := run55_0.table) (ps := run55_0.parts)
      (rs := [(1, run55_0.FY)]) (qs := run55_0.labels) (e := 2) (Host0.matches_num d)
      (hostPhotons_spec 0).1 (by decide +kernel) (by decide) rfl run55_0.gram_ok (by decide +kernel)
      run55_0.reg_zero run55_0.tested (by decide +kernel)
      ⟨⟨_, by rw [run55_0.entry_1]; exact run55_0.clean_1⟩, trivial⟩ run55_0.labels_tested
      run55_0.labels_ok run55_0.entry_2 [1, 0, 0, 2, 1, 2] 5 0 0

/-- The line `1*00221` on the host 0. -/
def line56_0 : List (Word.Point 4) := [.photon 1, .external, .photon 0, .photon 0, .photon 2, .photon 2, .photon 1]
/-- **The value of this line in the factor `charge [1, 0, 0, 2, 2, 1] place 1 j 0 k 0`**, from its run. -/
theorem value56_0 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2]
        (lineNos Host0.num (line56_0.map toLinePoint) ++ run56_0.par_0.ls)) : HostLabels) *
        labelValue d run56_0.r_2 =
      ((16 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex false [1, 0, 0, 2, 2, 1] 1
        0 0) line56_0 :=
  charge_line (M := Host0.products) (P := run56_0.par_0) (T := run56_0.table) (ps := run56_0.parts)
      (rs := [(1, run56_0.FY)]) (qs := run56_0.labels) (e := 2) (Host0.matches_num d)
      (hostPhotons_spec 0).1 (by decide +kernel) (by decide) rfl run56_0.gram_ok (by decide +kernel)
      run56_0.reg_zero run56_0.tested (by decide +kernel)
      ⟨⟨_, by rw [run56_0.entry_1]; exact run56_0.clean_1⟩, trivial⟩ run56_0.labels_tested
      run56_0.labels_ok run56_0.entry_2 [1, 0, 0, 2, 2, 1] 1 0 0

/-- The line `10*0221` on the host 0. -/
def line57_0 : List (Word.Point 4) := [.photon 1, .photon 0, .external, .photon 0, .photon 2, .photon 2, .photon 1]
/-- **The value of this line in the factor `charge [1, 0, 0, 2, 2, 1] place 2 j 0 k 0`**, from its run. -/
theorem value57_0 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2]
        (lineNos Host0.num (line57_0.map toLinePoint) ++ run57_0.par_0.ls)) : HostLabels) *
        labelValue d run57_0.r_2 =
      ((16 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex false [1, 0, 0, 2, 2, 1] 2
        0 0) line57_0 :=
  charge_line (M := Host0.products) (P := run57_0.par_0) (T := run57_0.table) (ps := run57_0.parts)
      (rs := [(1, run57_0.FY)]) (qs := run57_0.labels) (e := 2) (Host0.matches_num d)
      (hostPhotons_spec 0).1 (by decide +kernel) (by decide) rfl run57_0.gram_ok (by decide +kernel)
      run57_0.reg_zero run57_0.tested (by decide +kernel)
      ⟨⟨_, by rw [run57_0.entry_1]; exact run57_0.clean_1⟩, trivial⟩ run57_0.labels_tested
      run57_0.labels_ok run57_0.entry_2 [1, 0, 0, 2, 2, 1] 2 0 0

/-- The line `100*221` on the host 0. -/
def line58_0 : List (Word.Point 4) := [.photon 1, .photon 0, .photon 0, .external, .photon 2, .photon 2, .photon 1]
/-- **The value of this line in the factor `charge [1, 0, 0, 2, 2, 1] place 3 j 0 k 0`**, from its run. -/
theorem value58_0 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2]
        (lineNos Host0.num (line58_0.map toLinePoint) ++ run58_0.par_0.ls)) : HostLabels) *
        labelValue d run58_0.r_2 =
      ((16 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex false [1, 0, 0, 2, 2, 1] 3
        0 0) line58_0 :=
  charge_line (M := Host0.products) (P := run58_0.par_0) (T := run58_0.table) (ps := run58_0.parts)
      (rs := [(1, run58_0.FY)]) (qs := run58_0.labels) (e := 2) (Host0.matches_num d)
      (hostPhotons_spec 0).1 (by decide +kernel) (by decide) rfl run58_0.gram_ok (by decide +kernel)
      run58_0.reg_zero run58_0.tested (by decide +kernel)
      ⟨⟨_, by rw [run58_0.entry_1]; exact run58_0.clean_1⟩, trivial⟩ run58_0.labels_tested
      run58_0.labels_ok run58_0.entry_2 [1, 0, 0, 2, 2, 1] 3 0 0

/-- The line `1002*21` on the host 0. -/
def line59_0 : List (Word.Point 4) := [.photon 1, .photon 0, .photon 0, .photon 2, .external, .photon 2, .photon 1]
/-- **The value of this line in the factor `charge [1, 0, 0, 2, 2, 1] place 4 j 0 k 0`**, from its run. -/
theorem value59_0 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2]
        (lineNos Host0.num (line59_0.map toLinePoint) ++ run59_0.par_0.ls)) : HostLabels) *
        labelValue d run59_0.r_2 =
      ((16 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex false [1, 0, 0, 2, 2, 1] 4
        0 0) line59_0 :=
  charge_line (M := Host0.products) (P := run59_0.par_0) (T := run59_0.table) (ps := run59_0.parts)
      (rs := [(1, run59_0.FY)]) (qs := run59_0.labels) (e := 2) (Host0.matches_num d)
      (hostPhotons_spec 0).1 (by decide +kernel) (by decide) rfl run59_0.gram_ok (by decide +kernel)
      run59_0.reg_zero run59_0.tested (by decide +kernel)
      ⟨⟨_, by rw [run59_0.entry_1]; exact run59_0.clean_1⟩, trivial⟩ run59_0.labels_tested
      run59_0.labels_ok run59_0.entry_2 [1, 0, 0, 2, 2, 1] 4 0 0

/-- The line `10022*1` on the host 0. -/
def line60_0 : List (Word.Point 4) := [.photon 1, .photon 0, .photon 0, .photon 2, .photon 2, .external, .photon 1]
/-- **The value of this line in the factor `charge [1, 0, 0, 2, 2, 1] place 5 j 0 k 0`**, from its run. -/
theorem value60_0 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2]
        (lineNos Host0.num (line60_0.map toLinePoint) ++ run60_0.par_0.ls)) : HostLabels) *
        labelValue d run60_0.r_2 =
      ((16 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex false [1, 0, 0, 2, 2, 1] 5
        0 0) line60_0 :=
  charge_line (M := Host0.products) (P := run60_0.par_0) (T := run60_0.table) (ps := run60_0.parts)
      (rs := [(1, run60_0.FY)]) (qs := run60_0.labels) (e := 2) (Host0.matches_num d)
      (hostPhotons_spec 0).1 (by decide +kernel) (by decide) rfl run60_0.gram_ok (by decide +kernel)
      run60_0.reg_zero run60_0.tested (by decide +kernel)
      ⟨⟨_, by rw [run60_0.entry_1]; exact run60_0.clean_1⟩, trivial⟩ run60_0.labels_tested
      run60_0.labels_ok run60_0.entry_2 [1, 0, 0, 2, 2, 1] 5 0 0

/-- The line `1*1` on the host 0. -/
def line61_0 : List (Word.Point 4) := [.photon 1, .external, .photon 1]
/-- **The value of this line in the factor `charge [1, 1] place 1 j 0 k 0`**, from its run. -/
theorem value61_0 (d : ℝ) :
    (monomial (baseExponents [1]
        (lineNos Host0.num (line61_0.map toLinePoint) ++ run61_0.par_0.ls)) : HostLabels) *
        labelValue d run61_0.r_2 =
      ((16 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex false [1, 1] 1 0 0)
        line61_0 :=
  charge_line (M := Host0.products) (P := run61_0.par_0) (T := run61_0.table) (ps := run61_0.parts)
      (rs := [(1, run61_0.FY)]) (qs := run61_0.labels) (e := 2) (Host0.matches_num d)
      (hostPhotons_spec 0).1 (by decide +kernel) (by decide) rfl run61_0.gram_ok (by decide +kernel)
      run61_0.reg_zero run61_0.tested (by decide +kernel)
      ⟨⟨_, by rw [run61_0.entry_1]; exact run61_0.clean_1⟩, trivial⟩ run61_0.labels_tested
      run61_0.labels_ok run61_0.entry_2 [1, 1] 1 0 0

/-- The line `1*o1` on the host 0. -/
def line62_0 : List (Word.Point 4) := [.photon 1, .external, .unit, .photon 1]
/-- **The value of this line in the factor `charge [1, 1] place 1 j 0 k 1`**, from its run. -/
theorem value62_0 (d : ℝ) :
    (monomial (baseExponents [1]
        (lineNos Host0.num (line62_0.map toLinePoint) ++ run62_0.par_0.ls)) : HostLabels) *
        labelValue d run62_0.r_2 =
      ((16 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex false [1, 1] 1 0 1)
        line62_0 :=
  charge_line (M := Host0.products) (P := run62_0.par_0) (T := run62_0.table) (ps := run62_0.parts)
      (rs := [(1, run62_0.FY)]) (qs := run62_0.labels) (e := 2) (Host0.matches_num d)
      (hostPhotons_spec 0).1 (by decide +kernel) (by decide) rfl run62_0.gram_ok (by decide +kernel)
      run62_0.reg_zero run62_0.tested (by decide +kernel)
      ⟨⟨_, by rw [run62_0.entry_1]; exact run62_0.clean_1⟩, trivial⟩ run62_0.labels_tested
      run62_0.labels_ok run62_0.entry_2 [1, 1] 1 0 1

/-- The line `1o*1` on the host 0. -/
def line63_0 : List (Word.Point 4) := [.photon 1, .unit, .external, .photon 1]
/-- **The value of this line in the factor `charge [1, 1] place 1 j 1 k 0`**, from its run. -/
theorem value63_0 (d : ℝ) :
    (monomial (baseExponents [1]
        (lineNos Host0.num (line63_0.map toLinePoint) ++ run63_0.par_0.ls)) : HostLabels) *
        labelValue d run63_0.r_2 =
      ((16 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex false [1, 1] 1 1 0)
        line63_0 :=
  charge_line (M := Host0.products) (P := run63_0.par_0) (T := run63_0.table) (ps := run63_0.parts)
      (rs := [(1, run63_0.FY)]) (qs := run63_0.labels) (e := 2) (Host0.matches_num d)
      (hostPhotons_spec 0).1 (by decide +kernel) (by decide) rfl run63_0.gram_ok (by decide +kernel)
      run63_0.reg_zero run63_0.tested (by decide +kernel)
      ⟨⟨_, by rw [run63_0.entry_1]; exact run63_0.clean_1⟩, trivial⟩ run63_0.labels_tested
      run63_0.labels_ok run63_0.entry_2 [1, 1] 1 1 0

/-- The line `1*212` on the host 0. -/
def line64_0 : List (Word.Point 4) := [.photon 1, .external, .photon 2, .photon 1, .photon 2]
/-- **The value of this line in the factor `charge [1, 2, 1, 2] place 1 j 0 k 0`**, from its run. -/
theorem value64_0 (d : ℝ) :
    (monomial (baseExponents [1, 2]
        (lineNos Host0.num (line64_0.map toLinePoint) ++ run64_0.par_0.ls)) : HostLabels) *
        labelValue d run64_0.r_2 =
      ((16 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex false [1, 2, 1, 2] 1 0 0)
        line64_0 :=
  charge_line (M := Host0.products) (P := run64_0.par_0) (T := run64_0.table) (ps := run64_0.parts)
      (rs := [(1, run64_0.FY)]) (qs := run64_0.labels) (e := 2) (Host0.matches_num d)
      (hostPhotons_spec 0).1 (by decide +kernel) (by decide) rfl run64_0.gram_ok (by decide +kernel)
      run64_0.reg_zero run64_0.tested (by decide +kernel)
      ⟨⟨_, by rw [run64_0.entry_1]; exact run64_0.clean_1⟩, trivial⟩ run64_0.labels_tested
      run64_0.labels_ok run64_0.entry_2 [1, 2, 1, 2] 1 0 0

/-- The line `12*12` on the host 0. -/
def line65_0 : List (Word.Point 4) := [.photon 1, .photon 2, .external, .photon 1, .photon 2]
/-- **The value of this line in the factor `charge [1, 2, 1, 2] place 2 j 0 k 0`**, from its run. -/
theorem value65_0 (d : ℝ) :
    (monomial (baseExponents [1, 2]
        (lineNos Host0.num (line65_0.map toLinePoint) ++ run65_0.par_0.ls)) : HostLabels) *
        labelValue d run65_0.r_2 =
      ((16 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex false [1, 2, 1, 2] 2 0 0)
        line65_0 :=
  charge_line (M := Host0.products) (P := run65_0.par_0) (T := run65_0.table) (ps := run65_0.parts)
      (rs := [(1, run65_0.FY)]) (qs := run65_0.labels) (e := 2) (Host0.matches_num d)
      (hostPhotons_spec 0).1 (by decide +kernel) (by decide) rfl run65_0.gram_ok (by decide +kernel)
      run65_0.reg_zero run65_0.tested (by decide +kernel)
      ⟨⟨_, by rw [run65_0.entry_1]; exact run65_0.clean_1⟩, trivial⟩ run65_0.labels_tested
      run65_0.labels_ok run65_0.entry_2 [1, 2, 1, 2] 2 0 0

/-- The line `121*2` on the host 0. -/
def line66_0 : List (Word.Point 4) := [.photon 1, .photon 2, .photon 1, .external, .photon 2]
/-- **The value of this line in the factor `charge [1, 2, 1, 2] place 3 j 0 k 0`**, from its run. -/
theorem value66_0 (d : ℝ) :
    (monomial (baseExponents [1, 2]
        (lineNos Host0.num (line66_0.map toLinePoint) ++ run66_0.par_0.ls)) : HostLabels) *
        labelValue d run66_0.r_2 =
      ((16 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex false [1, 2, 1, 2] 3 0 0)
        line66_0 :=
  charge_line (M := Host0.products) (P := run66_0.par_0) (T := run66_0.table) (ps := run66_0.parts)
      (rs := [(1, run66_0.FY)]) (qs := run66_0.labels) (e := 2) (Host0.matches_num d)
      (hostPhotons_spec 0).1 (by decide +kernel) (by decide) rfl run66_0.gram_ok (by decide +kernel)
      run66_0.reg_zero run66_0.tested (by decide +kernel)
      ⟨⟨_, by rw [run66_0.entry_1]; exact run66_0.clean_1⟩, trivial⟩ run66_0.labels_tested
      run66_0.labels_ok run66_0.entry_2 [1, 2, 1, 2] 3 0 0

/-- The line `1*221` on the host 0. -/
def line67_0 : List (Word.Point 4) := [.photon 1, .external, .photon 2, .photon 2, .photon 1]
/-- **The value of this line in the factor `charge [1, 2, 2, 1] place 1 j 0 k 0`**, from its run. -/
theorem value67_0 (d : ℝ) :
    (monomial (baseExponents [1, 2]
        (lineNos Host0.num (line67_0.map toLinePoint) ++ run67_0.par_0.ls)) : HostLabels) *
        labelValue d run67_0.r_2 =
      ((16 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex false [1, 2, 2, 1] 1 0 0)
        line67_0 :=
  charge_line (M := Host0.products) (P := run67_0.par_0) (T := run67_0.table) (ps := run67_0.parts)
      (rs := [(1, run67_0.FY)]) (qs := run67_0.labels) (e := 2) (Host0.matches_num d)
      (hostPhotons_spec 0).1 (by decide +kernel) (by decide) rfl run67_0.gram_ok (by decide +kernel)
      run67_0.reg_zero run67_0.tested (by decide +kernel)
      ⟨⟨_, by rw [run67_0.entry_1]; exact run67_0.clean_1⟩, trivial⟩ run67_0.labels_tested
      run67_0.labels_ok run67_0.entry_2 [1, 2, 2, 1] 1 0 0

/-- The line `12*21` on the host 0. -/
def line68_0 : List (Word.Point 4) := [.photon 1, .photon 2, .external, .photon 2, .photon 1]
/-- **The value of this line in the factor `charge [1, 2, 2, 1] place 2 j 0 k 0`**, from its run. -/
theorem value68_0 (d : ℝ) :
    (monomial (baseExponents [1, 2]
        (lineNos Host0.num (line68_0.map toLinePoint) ++ run68_0.par_0.ls)) : HostLabels) *
        labelValue d run68_0.r_2 =
      ((16 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex false [1, 2, 2, 1] 2 0 0)
        line68_0 :=
  charge_line (M := Host0.products) (P := run68_0.par_0) (T := run68_0.table) (ps := run68_0.parts)
      (rs := [(1, run68_0.FY)]) (qs := run68_0.labels) (e := 2) (Host0.matches_num d)
      (hostPhotons_spec 0).1 (by decide +kernel) (by decide) rfl run68_0.gram_ok (by decide +kernel)
      run68_0.reg_zero run68_0.tested (by decide +kernel)
      ⟨⟨_, by rw [run68_0.entry_1]; exact run68_0.clean_1⟩, trivial⟩ run68_0.labels_tested
      run68_0.labels_ok run68_0.entry_2 [1, 2, 2, 1] 2 0 0

/-- The line `122*1` on the host 0. -/
def line69_0 : List (Word.Point 4) := [.photon 1, .photon 2, .photon 2, .external, .photon 1]
/-- **The value of this line in the factor `charge [1, 2, 2, 1] place 3 j 0 k 0`**, from its run. -/
theorem value69_0 (d : ℝ) :
    (monomial (baseExponents [1, 2]
        (lineNos Host0.num (line69_0.map toLinePoint) ++ run69_0.par_0.ls)) : HostLabels) *
        labelValue d run69_0.r_2 =
      ((16 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex false [1, 2, 2, 1] 3 0 0)
        line69_0 :=
  charge_line (M := Host0.products) (P := run69_0.par_0) (T := run69_0.table) (ps := run69_0.parts)
      (rs := [(1, run69_0.FY)]) (qs := run69_0.labels) (e := 2) (Host0.matches_num d)
      (hostPhotons_spec 0).1 (by decide +kernel) (by decide) rfl run69_0.gram_ok (by decide +kernel)
      run69_0.reg_zero run69_0.tested (by decide +kernel)
      ⟨⟨_, by rw [run69_0.entry_1]; exact run69_0.clean_1⟩, trivial⟩ run69_0.labels_tested
      run69_0.labels_ok run69_0.entry_2 [1, 2, 2, 1] 3 0 0

/-- The line `2*2` on the host 0. -/
def line70_0 : List (Word.Point 4) := [.photon 2, .external, .photon 2]
/-- **The value of this line in the factor `charge [2, 2] place 1 j 0 k 0`**, from its run. -/
theorem value70_0 (d : ℝ) :
    (monomial (baseExponents [2]
        (lineNos Host0.num (line70_0.map toLinePoint) ++ run70_0.par_0.ls)) : HostLabels) *
        labelValue d run70_0.r_2 =
      ((16 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex false [2, 2] 1 0 0)
        line70_0 :=
  charge_line (M := Host0.products) (P := run70_0.par_0) (T := run70_0.table) (ps := run70_0.parts)
      (rs := [(1, run70_0.FY)]) (qs := run70_0.labels) (e := 2) (Host0.matches_num d)
      (hostPhotons_spec 0).1 (by decide +kernel) (by decide) rfl run70_0.gram_ok (by decide +kernel)
      run70_0.reg_zero run70_0.tested (by decide +kernel)
      ⟨⟨_, by rw [run70_0.entry_1]; exact run70_0.clean_1⟩, trivial⟩ run70_0.labels_tested
      run70_0.labels_ok run70_0.entry_2 [2, 2] 1 0 0

/-- The line `0*o0` on the host 0. -/
def line71_0 : List (Word.Point 4) := [.photon 0, .external, .unit, .photon 0]
/-- **The value of this line in the factor `pauli [0, 0] place 1 j 0 k 1`**, from its run. -/
theorem value71_0 (d : ℝ) :
    (monomial (baseExponents [0]
        (lineNos Host0.num (line71_0.map toLinePoint) ++ run71_0.par_0.ls)) : HostLabels) *
        labelValue d run71_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [0, 0] 1 0 1)
        line71_0 :=
  pauli_line (M := Host0.products) (P := run71_0.par_0) (T := run71_0.table) (ps := run71_0.parts)
      (i := 1) (j := 2) (e := 4) (FY := run71_0.FY) (FX := run71_0.FX) (qs := run71_0.labels)
      (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl run71_0.gram_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel) run71_0.reg_zero run71_0.tested
      (by decide +kernel) run71_0.entry_1 run71_0.entry_2 run71_0.entry_4 run71_0.clean_1
      run71_0.clean_2 run71_0.labels_tested run71_0.labels_ok [0, 0] 1 0 1

/-- The line `0*oo0` on the host 0. -/
def line72_0 : List (Word.Point 4) := [.photon 0, .external, .unit, .unit, .photon 0]
/-- **The value of this line in the factor `pauli [0, 0] place 1 j 0 k 2`**, from its run. -/
theorem value72_0 (d : ℝ) :
    (monomial (baseExponents [0]
        (lineNos Host0.num (line72_0.map toLinePoint) ++ run72_0.par_0.ls)) : HostLabels) *
        labelValue d run72_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [0, 0] 1 0 2)
        line72_0 :=
  pauli_line (M := Host0.products) (P := run72_0.par_0) (T := run72_0.table) (ps := run72_0.parts)
      (i := 1) (j := 2) (e := 4) (FY := run72_0.FY) (FX := run72_0.FX) (qs := run72_0.labels)
      (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl run72_0.gram_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel) run72_0.reg_zero run72_0.tested
      (by decide +kernel) run72_0.entry_1 run72_0.entry_2 run72_0.entry_4 run72_0.clean_1
      run72_0.clean_2 run72_0.labels_tested run72_0.labels_ok [0, 0] 1 0 2

/-- The line `0*ooo0` on the host 0. -/
def line73_0 : List (Word.Point 4) := [.photon 0, .external, .unit, .unit, .unit, .photon 0]
/-- **The value of this line in the factor `pauli [0, 0] place 1 j 0 k 3`**, from its run. -/
theorem value73_0 (d : ℝ) :
    (monomial (baseExponents [0]
        (lineNos Host0.num (line73_0.map toLinePoint) ++ run73_0.par_0.ls)) : HostLabels) *
        labelValue d run73_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [0, 0] 1 0 3)
        line73_0 :=
  pauli_line (M := Host0.products) (P := run73_0.par_0) (T := run73_0.table) (ps := run73_0.parts)
      (i := 1) (j := 2) (e := 4) (FY := run73_0.FY) (FX := run73_0.FX) (qs := run73_0.labels)
      (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl run73_0.gram_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel) run73_0.reg_zero run73_0.tested
      (by decide +kernel) run73_0.entry_1 run73_0.entry_2 run73_0.entry_4 run73_0.clean_1
      run73_0.clean_2 run73_0.labels_tested run73_0.labels_ok [0, 0] 1 0 3

/-- The line `0o*0` on the host 0. -/
def line74_0 : List (Word.Point 4) := [.photon 0, .unit, .external, .photon 0]
/-- **The value of this line in the factor `pauli [0, 0] place 1 j 1 k 0`**, from its run. -/
theorem value74_0 (d : ℝ) :
    (monomial (baseExponents [0]
        (lineNos Host0.num (line74_0.map toLinePoint) ++ run74_0.par_0.ls)) : HostLabels) *
        labelValue d run74_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [0, 0] 1 1 0)
        line74_0 :=
  pauli_line (M := Host0.products) (P := run74_0.par_0) (T := run74_0.table) (ps := run74_0.parts)
      (i := 1) (j := 2) (e := 4) (FY := run74_0.FY) (FX := run74_0.FX) (qs := run74_0.labels)
      (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl run74_0.gram_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel) run74_0.reg_zero run74_0.tested
      (by decide +kernel) run74_0.entry_1 run74_0.entry_2 run74_0.entry_4 run74_0.clean_1
      run74_0.clean_2 run74_0.labels_tested run74_0.labels_ok [0, 0] 1 1 0

/-- The line `0oo*0` on the host 0. -/
def line77_0 : List (Word.Point 4) := [.photon 0, .unit, .unit, .external, .photon 0]
/-- **The value of this line in the factor `pauli [0, 0] place 1 j 2 k 0`**, from its run. -/
theorem value77_0 (d : ℝ) :
    (monomial (baseExponents [0]
        (lineNos Host0.num (line77_0.map toLinePoint) ++ run77_0.par_0.ls)) : HostLabels) *
        labelValue d run77_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [0, 0] 1 2 0)
        line77_0 :=
  pauli_line (M := Host0.products) (P := run77_0.par_0) (T := run77_0.table) (ps := run77_0.parts)
      (i := 1) (j := 2) (e := 4) (FY := run77_0.FY) (FX := run77_0.FX) (qs := run77_0.labels)
      (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl run77_0.gram_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel) run77_0.reg_zero run77_0.tested
      (by decide +kernel) run77_0.entry_1 run77_0.entry_2 run77_0.entry_4 run77_0.clean_1
      run77_0.clean_2 run77_0.labels_tested run77_0.labels_ok [0, 0] 1 2 0

/-- The line `0ooo*0` on the host 0. -/
def line79_0 : List (Word.Point 4) := [.photon 0, .unit, .unit, .unit, .external, .photon 0]
/-- **The value of this line in the factor `pauli [0, 0] place 1 j 3 k 0`**, from its run. -/
theorem value79_0 (d : ℝ) :
    (monomial (baseExponents [0]
        (lineNos Host0.num (line79_0.map toLinePoint) ++ run79_0.par_0.ls)) : HostLabels) *
        labelValue d run79_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [0, 0] 1 3 0)
        line79_0 :=
  pauli_line (M := Host0.products) (P := run79_0.par_0) (T := run79_0.table) (ps := run79_0.parts)
      (i := 1) (j := 2) (e := 4) (FY := run79_0.FY) (FX := run79_0.FX) (qs := run79_0.labels)
      (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl run79_0.gram_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel) run79_0.reg_zero run79_0.tested
      (by decide +kernel) run79_0.entry_1 run79_0.entry_2 run79_0.entry_4 run79_0.clean_1
      run79_0.clean_2 run79_0.labels_tested run79_0.labels_ok [0, 0] 1 3 0

/-- The line `0*10o1` on the host 0. -/
def line80_0 : List (Word.Point 4) := [.photon 0, .external, .photon 1, .photon 0, .unit, .photon 1]
/-- **The value of this line in the factor `pauli [0, 1, 0, 1] place 1 j 0 k 1`**, from its run. -/
theorem value80_0 (d : ℝ) :
    (monomial (baseExponents [0, 1]
        (lineNos Host0.num (line80_0.map toLinePoint) ++ run80_0.par_0.ls)) : HostLabels) *
        labelValue d run80_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [0, 1, 0, 1] 1 0 1)
        line80_0 :=
  pauli_line (M := Host0.products) (P := run80_0.par_0) (T := run80_0.table) (ps := run80_0.parts)
      (i := 1) (j := 2) (e := 4) (FY := run80_0.FY) (FX := run80_0.FX) (qs := run80_0.labels)
      (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl run80_0.gram_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel) run80_0.reg_zero run80_0.tested
      (by decide +kernel) run80_0.entry_1 run80_0.entry_2 run80_0.entry_4 run80_0.clean_1
      run80_0.clean_2 run80_0.labels_tested run80_0.labels_ok [0, 1, 0, 1] 1 0 1

/-- The line `0*1o01` on the host 0. -/
def line80_1 : List (Word.Point 4) := [.photon 0, .external, .photon 1, .unit, .photon 0, .photon 1]
/-- **The value of this line in the factor `pauli [0, 1, 0, 1] place 1 j 0 k 1`**, from its run. -/
theorem value80_1 (d : ℝ) :
    (monomial (baseExponents [0, 1]
        (lineNos Host0.num (line80_1.map toLinePoint) ++ run80_1.par_0.ls)) : HostLabels) *
        labelValue d run80_1.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [0, 1, 0, 1] 1 0 1)
        line80_1 :=
  pauli_line (M := Host0.products) (P := run80_1.par_0) (T := run80_1.table) (ps := run80_1.parts)
      (i := 1) (j := 2) (e := 4) (FY := run80_1.FY) (FX := run80_1.FX) (qs := run80_1.labels)
      (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl run80_1.gram_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel) run80_1.reg_zero run80_1.tested
      (by decide +kernel) run80_1.entry_1 run80_1.entry_2 run80_1.entry_4 run80_1.clean_1
      run80_1.clean_2 run80_1.labels_tested run80_1.labels_ok [0, 1, 0, 1] 1 0 1

/-- The line `0*o101` on the host 0. -/
def line80_2 : List (Word.Point 4) := [.photon 0, .external, .unit, .photon 1, .photon 0, .photon 1]
/-- **The value of this line in the factor `pauli [0, 1, 0, 1] place 1 j 0 k 1`**, from its run. -/
theorem value80_2 (d : ℝ) :
    (monomial (baseExponents [0, 1]
        (lineNos Host0.num (line80_2.map toLinePoint) ++ run80_2.par_0.ls)) : HostLabels) *
        labelValue d run80_2.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [0, 1, 0, 1] 1 0 1)
        line80_2 :=
  pauli_line (M := Host0.products) (P := run80_2.par_0) (T := run80_2.table) (ps := run80_2.parts)
      (i := 1) (j := 2) (e := 4) (FY := run80_2.FY) (FX := run80_2.FX) (qs := run80_2.labels)
      (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl run80_2.gram_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel) run80_2.reg_zero run80_2.tested
      (by decide +kernel) run80_2.entry_1 run80_2.entry_2 run80_2.entry_4 run80_2.clean_1
      run80_2.clean_2 run80_2.labels_tested run80_2.labels_ok [0, 1, 0, 1] 1 0 1

/-- The line `0*10oo1` on the host 0. -/
def line81_0 : List (Word.Point 4) := [.photon 0, .external, .photon 1, .photon 0, .unit, .unit, .photon 1]
/-- **The value of this line in the factor `pauli [0, 1, 0, 1] place 1 j 0 k 2`**, from its run. -/
theorem value81_0 (d : ℝ) :
    (monomial (baseExponents [0, 1]
        (lineNos Host0.num (line81_0.map toLinePoint) ++ run81_0.par_0.ls)) : HostLabels) *
        labelValue d run81_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [0, 1, 0, 1] 1 0 2)
        line81_0 :=
  pauli_line (M := Host0.products) (P := run81_0.par_0) (T := run81_0.table) (ps := run81_0.parts)
      (i := 1) (j := 2) (e := 4) (FY := run81_0.FY) (FX := run81_0.FX) (qs := run81_0.labels)
      (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl run81_0.gram_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel) run81_0.reg_zero run81_0.tested
      (by decide +kernel) run81_0.entry_1 run81_0.entry_2 run81_0.entry_4 run81_0.clean_1
      run81_0.clean_2 run81_0.labels_tested run81_0.labels_ok [0, 1, 0, 1] 1 0 2

/-- The line `0*1o0o1` on the host 0. -/
def line81_1 : List (Word.Point 4) := [.photon 0, .external, .photon 1, .unit, .photon 0, .unit, .photon 1]
/-- **The value of this line in the factor `pauli [0, 1, 0, 1] place 1 j 0 k 2`**, from its run. -/
theorem value81_1 (d : ℝ) :
    (monomial (baseExponents [0, 1]
        (lineNos Host0.num (line81_1.map toLinePoint) ++ run81_1.par_0.ls)) : HostLabels) *
        labelValue d run81_1.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [0, 1, 0, 1] 1 0 2)
        line81_1 :=
  pauli_line (M := Host0.products) (P := run81_1.par_0) (T := run81_1.table) (ps := run81_1.parts)
      (i := 1) (j := 2) (e := 4) (FY := run81_1.FY) (FX := run81_1.FX) (qs := run81_1.labels)
      (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl run81_1.gram_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel) run81_1.reg_zero run81_1.tested
      (by decide +kernel) run81_1.entry_1 run81_1.entry_2 run81_1.entry_4 run81_1.clean_1
      run81_1.clean_2 run81_1.labels_tested run81_1.labels_ok [0, 1, 0, 1] 1 0 2

/-- The line `0*1oo01` on the host 0. -/
def line81_2 : List (Word.Point 4) := [.photon 0, .external, .photon 1, .unit, .unit, .photon 0, .photon 1]
/-- **The value of this line in the factor `pauli [0, 1, 0, 1] place 1 j 0 k 2`**, from its run. -/
theorem value81_2 (d : ℝ) :
    (monomial (baseExponents [0, 1]
        (lineNos Host0.num (line81_2.map toLinePoint) ++ run81_2.par_0.ls)) : HostLabels) *
        labelValue d run81_2.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [0, 1, 0, 1] 1 0 2)
        line81_2 :=
  pauli_line (M := Host0.products) (P := run81_2.par_0) (T := run81_2.table) (ps := run81_2.parts)
      (i := 1) (j := 2) (e := 4) (FY := run81_2.FY) (FX := run81_2.FX) (qs := run81_2.labels)
      (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl run81_2.gram_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel) run81_2.reg_zero run81_2.tested
      (by decide +kernel) run81_2.entry_1 run81_2.entry_2 run81_2.entry_4 run81_2.clean_1
      run81_2.clean_2 run81_2.labels_tested run81_2.labels_ok [0, 1, 0, 1] 1 0 2

/-- The line `0*o10o1` on the host 0. -/
def line81_3 : List (Word.Point 4) := [.photon 0, .external, .unit, .photon 1, .photon 0, .unit, .photon 1]
/-- **The value of this line in the factor `pauli [0, 1, 0, 1] place 1 j 0 k 2`**, from its run. -/
theorem value81_3 (d : ℝ) :
    (monomial (baseExponents [0, 1]
        (lineNos Host0.num (line81_3.map toLinePoint) ++ run81_3.par_0.ls)) : HostLabels) *
        labelValue d run81_3.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [0, 1, 0, 1] 1 0 2)
        line81_3 :=
  pauli_line (M := Host0.products) (P := run81_3.par_0) (T := run81_3.table) (ps := run81_3.parts)
      (i := 1) (j := 2) (e := 4) (FY := run81_3.FY) (FX := run81_3.FX) (qs := run81_3.labels)
      (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl run81_3.gram_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel) run81_3.reg_zero run81_3.tested
      (by decide +kernel) run81_3.entry_1 run81_3.entry_2 run81_3.entry_4 run81_3.clean_1
      run81_3.clean_2 run81_3.labels_tested run81_3.labels_ok [0, 1, 0, 1] 1 0 2

/-- The line `0*o1o01` on the host 0. -/
def line81_4 : List (Word.Point 4) := [.photon 0, .external, .unit, .photon 1, .unit, .photon 0, .photon 1]
/-- **The value of this line in the factor `pauli [0, 1, 0, 1] place 1 j 0 k 2`**, from its run. -/
theorem value81_4 (d : ℝ) :
    (monomial (baseExponents [0, 1]
        (lineNos Host0.num (line81_4.map toLinePoint) ++ run81_4.par_0.ls)) : HostLabels) *
        labelValue d run81_4.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [0, 1, 0, 1] 1 0 2)
        line81_4 :=
  pauli_line (M := Host0.products) (P := run81_4.par_0) (T := run81_4.table) (ps := run81_4.parts)
      (i := 1) (j := 2) (e := 4) (FY := run81_4.FY) (FX := run81_4.FX) (qs := run81_4.labels)
      (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl run81_4.gram_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel) run81_4.reg_zero run81_4.tested
      (by decide +kernel) run81_4.entry_1 run81_4.entry_2 run81_4.entry_4 run81_4.clean_1
      run81_4.clean_2 run81_4.labels_tested run81_4.labels_ok [0, 1, 0, 1] 1 0 2

/-- The line `0*oo101` on the host 0. -/
def line81_5 : List (Word.Point 4) := [.photon 0, .external, .unit, .unit, .photon 1, .photon 0, .photon 1]
/-- **The value of this line in the factor `pauli [0, 1, 0, 1] place 1 j 0 k 2`**, from its run. -/
theorem value81_5 (d : ℝ) :
    (monomial (baseExponents [0, 1]
        (lineNos Host0.num (line81_5.map toLinePoint) ++ run81_5.par_0.ls)) : HostLabels) *
        labelValue d run81_5.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [0, 1, 0, 1] 1 0 2)
        line81_5 :=
  pauli_line (M := Host0.products) (P := run81_5.par_0) (T := run81_5.table) (ps := run81_5.parts)
      (i := 1) (j := 2) (e := 4) (FY := run81_5.FY) (FX := run81_5.FX) (qs := run81_5.labels)
      (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl run81_5.gram_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel) run81_5.reg_zero run81_5.tested
      (by decide +kernel) run81_5.entry_1 run81_5.entry_2 run81_5.entry_4 run81_5.clean_1
      run81_5.clean_2 run81_5.labels_tested run81_5.labels_ok [0, 1, 0, 1] 1 0 2

/-- The line `01*0o1` on the host 0. -/
def line85_0 : List (Word.Point 4) := [.photon 0, .photon 1, .external, .photon 0, .unit, .photon 1]
/-- **The value of this line in the factor `pauli [0, 1, 0, 1] place 2 j 0 k 1`**, from its run. -/
theorem value85_0 (d : ℝ) :
    (monomial (baseExponents [0, 1]
        (lineNos Host0.num (line85_0.map toLinePoint) ++ run85_0.par_0.ls)) : HostLabels) *
        labelValue d run85_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [0, 1, 0, 1] 2 0 1)
        line85_0 :=
  pauli_line (M := Host0.products) (P := run85_0.par_0) (T := run85_0.table) (ps := run85_0.parts)
      (i := 1) (j := 2) (e := 4) (FY := run85_0.FY) (FX := run85_0.FX) (qs := run85_0.labels)
      (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl run85_0.gram_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel) run85_0.reg_zero run85_0.tested
      (by decide +kernel) run85_0.entry_1 run85_0.entry_2 run85_0.entry_4 run85_0.clean_1
      run85_0.clean_2 run85_0.labels_tested run85_0.labels_ok [0, 1, 0, 1] 2 0 1

/-- The line `01*o01` on the host 0. -/
def line85_1 : List (Word.Point 4) := [.photon 0, .photon 1, .external, .unit, .photon 0, .photon 1]
/-- **The value of this line in the factor `pauli [0, 1, 0, 1] place 2 j 0 k 1`**, from its run. -/
theorem value85_1 (d : ℝ) :
    (monomial (baseExponents [0, 1]
        (lineNos Host0.num (line85_1.map toLinePoint) ++ run85_1.par_0.ls)) : HostLabels) *
        labelValue d run85_1.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [0, 1, 0, 1] 2 0 1)
        line85_1 :=
  pauli_line (M := Host0.products) (P := run85_1.par_0) (T := run85_1.table) (ps := run85_1.parts)
      (i := 1) (j := 2) (e := 4) (FY := run85_1.FY) (FX := run85_1.FX) (qs := run85_1.labels)
      (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl run85_1.gram_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel) run85_1.reg_zero run85_1.tested
      (by decide +kernel) run85_1.entry_1 run85_1.entry_2 run85_1.entry_4 run85_1.clean_1
      run85_1.clean_2 run85_1.labels_tested run85_1.labels_ok [0, 1, 0, 1] 2 0 1

/-- The line `01*0oo1` on the host 0. -/
def line86_0 : List (Word.Point 4) := [.photon 0, .photon 1, .external, .photon 0, .unit, .unit, .photon 1]
/-- **The value of this line in the factor `pauli [0, 1, 0, 1] place 2 j 0 k 2`**, from its run. -/
theorem value86_0 (d : ℝ) :
    (monomial (baseExponents [0, 1]
        (lineNos Host0.num (line86_0.map toLinePoint) ++ run86_0.par_0.ls)) : HostLabels) *
        labelValue d run86_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [0, 1, 0, 1] 2 0 2)
        line86_0 :=
  pauli_line (M := Host0.products) (P := run86_0.par_0) (T := run86_0.table) (ps := run86_0.parts)
      (i := 1) (j := 2) (e := 4) (FY := run86_0.FY) (FX := run86_0.FX) (qs := run86_0.labels)
      (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl run86_0.gram_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel) run86_0.reg_zero run86_0.tested
      (by decide +kernel) run86_0.entry_1 run86_0.entry_2 run86_0.entry_4 run86_0.clean_1
      run86_0.clean_2 run86_0.labels_tested run86_0.labels_ok [0, 1, 0, 1] 2 0 2

/-- The line `01*o0o1` on the host 0. -/
def line86_1 : List (Word.Point 4) := [.photon 0, .photon 1, .external, .unit, .photon 0, .unit, .photon 1]
/-- **The value of this line in the factor `pauli [0, 1, 0, 1] place 2 j 0 k 2`**, from its run. -/
theorem value86_1 (d : ℝ) :
    (monomial (baseExponents [0, 1]
        (lineNos Host0.num (line86_1.map toLinePoint) ++ run86_1.par_0.ls)) : HostLabels) *
        labelValue d run86_1.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [0, 1, 0, 1] 2 0 2)
        line86_1 :=
  pauli_line (M := Host0.products) (P := run86_1.par_0) (T := run86_1.table) (ps := run86_1.parts)
      (i := 1) (j := 2) (e := 4) (FY := run86_1.FY) (FX := run86_1.FX) (qs := run86_1.labels)
      (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl run86_1.gram_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel) run86_1.reg_zero run86_1.tested
      (by decide +kernel) run86_1.entry_1 run86_1.entry_2 run86_1.entry_4 run86_1.clean_1
      run86_1.clean_2 run86_1.labels_tested run86_1.labels_ok [0, 1, 0, 1] 2 0 2

/-- The line `01*oo01` on the host 0. -/
def line86_2 : List (Word.Point 4) := [.photon 0, .photon 1, .external, .unit, .unit, .photon 0, .photon 1]
/-- **The value of this line in the factor `pauli [0, 1, 0, 1] place 2 j 0 k 2`**, from its run. -/
theorem value86_2 (d : ℝ) :
    (monomial (baseExponents [0, 1]
        (lineNos Host0.num (line86_2.map toLinePoint) ++ run86_2.par_0.ls)) : HostLabels) *
        labelValue d run86_2.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [0, 1, 0, 1] 2 0 2)
        line86_2 :=
  pauli_line (M := Host0.products) (P := run86_2.par_0) (T := run86_2.table) (ps := run86_2.parts)
      (i := 1) (j := 2) (e := 4) (FY := run86_2.FY) (FX := run86_2.FX) (qs := run86_2.labels)
      (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl run86_2.gram_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel) run86_2.reg_zero run86_2.tested
      (by decide +kernel) run86_2.entry_1 run86_2.entry_2 run86_2.entry_4 run86_2.clean_1
      run86_2.clean_2 run86_2.labels_tested run86_2.labels_ok [0, 1, 0, 1] 2 0 2

/-- The line `01o*01` on the host 0. -/
def line87_0 : List (Word.Point 4) := [.photon 0, .photon 1, .unit, .external, .photon 0, .photon 1]
/-- **The value of this line in the factor `pauli [0, 1, 0, 1] place 2 j 1 k 0`**, from its run. -/
theorem value87_0 (d : ℝ) :
    (monomial (baseExponents [0, 1]
        (lineNos Host0.num (line87_0.map toLinePoint) ++ run87_0.par_0.ls)) : HostLabels) *
        labelValue d run87_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [0, 1, 0, 1] 2 1 0)
        line87_0 :=
  pauli_line (M := Host0.products) (P := run87_0.par_0) (T := run87_0.table) (ps := run87_0.parts)
      (i := 1) (j := 2) (e := 4) (FY := run87_0.FY) (FX := run87_0.FX) (qs := run87_0.labels)
      (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl run87_0.gram_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel) run87_0.reg_zero run87_0.tested
      (by decide +kernel) run87_0.entry_1 run87_0.entry_2 run87_0.entry_4 run87_0.clean_1
      run87_0.clean_2 run87_0.labels_tested run87_0.labels_ok [0, 1, 0, 1] 2 1 0

/-- The line `0o1*01` on the host 0. -/
def line87_1 : List (Word.Point 4) := [.photon 0, .unit, .photon 1, .external, .photon 0, .photon 1]
/-- **The value of this line in the factor `pauli [0, 1, 0, 1] place 2 j 1 k 0`**, from its run. -/
theorem value87_1 (d : ℝ) :
    (monomial (baseExponents [0, 1]
        (lineNos Host0.num (line87_1.map toLinePoint) ++ run87_1.par_0.ls)) : HostLabels) *
        labelValue d run87_1.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [0, 1, 0, 1] 2 1 0)
        line87_1 :=
  pauli_line (M := Host0.products) (P := run87_1.par_0) (T := run87_1.table) (ps := run87_1.parts)
      (i := 1) (j := 2) (e := 4) (FY := run87_1.FY) (FX := run87_1.FX) (qs := run87_1.labels)
      (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl run87_1.gram_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel) run87_1.reg_zero run87_1.tested
      (by decide +kernel) run87_1.entry_1 run87_1.entry_2 run87_1.entry_4 run87_1.clean_1
      run87_1.clean_2 run87_1.labels_tested run87_1.labels_ok [0, 1, 0, 1] 2 1 0

/-- The line `01o*0o1` on the host 0. -/
def line88_0 : List (Word.Point 4) := [.photon 0, .photon 1, .unit, .external, .photon 0, .unit, .photon 1]
/-- **The value of this line in the factor `pauli [0, 1, 0, 1] place 2 j 1 k 1`**, from its run. -/
theorem value88_0 (d : ℝ) :
    (monomial (baseExponents [0, 1]
        (lineNos Host0.num (line88_0.map toLinePoint) ++ run88_0.par_0.ls)) : HostLabels) *
        labelValue d run88_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [0, 1, 0, 1] 2 1 1)
        line88_0 :=
  pauli_line (M := Host0.products) (P := run88_0.par_0) (T := run88_0.table) (ps := run88_0.parts)
      (i := 1) (j := 2) (e := 4) (FY := run88_0.FY) (FX := run88_0.FX) (qs := run88_0.labels)
      (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl run88_0.gram_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel) run88_0.reg_zero run88_0.tested
      (by decide +kernel) run88_0.entry_1 run88_0.entry_2 run88_0.entry_4 run88_0.clean_1
      run88_0.clean_2 run88_0.labels_tested run88_0.labels_ok [0, 1, 0, 1] 2 1 1

/-- The line `01o*o01` on the host 0. -/
def line88_1 : List (Word.Point 4) := [.photon 0, .photon 1, .unit, .external, .unit, .photon 0, .photon 1]
/-- **The value of this line in the factor `pauli [0, 1, 0, 1] place 2 j 1 k 1`**, from its run. -/
theorem value88_1 (d : ℝ) :
    (monomial (baseExponents [0, 1]
        (lineNos Host0.num (line88_1.map toLinePoint) ++ run88_1.par_0.ls)) : HostLabels) *
        labelValue d run88_1.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [0, 1, 0, 1] 2 1 1)
        line88_1 :=
  pauli_line (M := Host0.products) (P := run88_1.par_0) (T := run88_1.table) (ps := run88_1.parts)
      (i := 1) (j := 2) (e := 4) (FY := run88_1.FY) (FX := run88_1.FX) (qs := run88_1.labels)
      (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl run88_1.gram_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel) run88_1.reg_zero run88_1.tested
      (by decide +kernel) run88_1.entry_1 run88_1.entry_2 run88_1.entry_4 run88_1.clean_1
      run88_1.clean_2 run88_1.labels_tested run88_1.labels_ok [0, 1, 0, 1] 2 1 1

/-- The line `0o1*0o1` on the host 0. -/
def line88_2 : List (Word.Point 4) := [.photon 0, .unit, .photon 1, .external, .photon 0, .unit, .photon 1]
/-- **The value of this line in the factor `pauli [0, 1, 0, 1] place 2 j 1 k 1`**, from its run. -/
theorem value88_2 (d : ℝ) :
    (monomial (baseExponents [0, 1]
        (lineNos Host0.num (line88_2.map toLinePoint) ++ run88_2.par_0.ls)) : HostLabels) *
        labelValue d run88_2.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [0, 1, 0, 1] 2 1 1)
        line88_2 :=
  pauli_line (M := Host0.products) (P := run88_2.par_0) (T := run88_2.table) (ps := run88_2.parts)
      (i := 1) (j := 2) (e := 4) (FY := run88_2.FY) (FX := run88_2.FX) (qs := run88_2.labels)
      (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl run88_2.gram_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel) run88_2.reg_zero run88_2.tested
      (by decide +kernel) run88_2.entry_1 run88_2.entry_2 run88_2.entry_4 run88_2.clean_1
      run88_2.clean_2 run88_2.labels_tested run88_2.labels_ok [0, 1, 0, 1] 2 1 1

/-- The line `0o1*o01` on the host 0. -/
def line88_3 : List (Word.Point 4) := [.photon 0, .unit, .photon 1, .external, .unit, .photon 0, .photon 1]
/-- **The value of this line in the factor `pauli [0, 1, 0, 1] place 2 j 1 k 1`**, from its run. -/
theorem value88_3 (d : ℝ) :
    (monomial (baseExponents [0, 1]
        (lineNos Host0.num (line88_3.map toLinePoint) ++ run88_3.par_0.ls)) : HostLabels) *
        labelValue d run88_3.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [0, 1, 0, 1] 2 1 1)
        line88_3 :=
  pauli_line (M := Host0.products) (P := run88_3.par_0) (T := run88_3.table) (ps := run88_3.parts)
      (i := 1) (j := 2) (e := 4) (FY := run88_3.FY) (FX := run88_3.FX) (qs := run88_3.labels)
      (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl run88_3.gram_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel) run88_3.reg_zero run88_3.tested
      (by decide +kernel) run88_3.entry_1 run88_3.entry_2 run88_3.entry_4 run88_3.clean_1
      run88_3.clean_2 run88_3.labels_tested run88_3.labels_ok [0, 1, 0, 1] 2 1 1

/-- The line `01oo*01` on the host 0. -/
def line89_0 : List (Word.Point 4) := [.photon 0, .photon 1, .unit, .unit, .external, .photon 0, .photon 1]
/-- **The value of this line in the factor `pauli [0, 1, 0, 1] place 2 j 2 k 0`**, from its run. -/
theorem value89_0 (d : ℝ) :
    (monomial (baseExponents [0, 1]
        (lineNos Host0.num (line89_0.map toLinePoint) ++ run89_0.par_0.ls)) : HostLabels) *
        labelValue d run89_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [0, 1, 0, 1] 2 2 0)
        line89_0 :=
  pauli_line (M := Host0.products) (P := run89_0.par_0) (T := run89_0.table) (ps := run89_0.parts)
      (i := 1) (j := 2) (e := 4) (FY := run89_0.FY) (FX := run89_0.FX) (qs := run89_0.labels)
      (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl run89_0.gram_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel) run89_0.reg_zero run89_0.tested
      (by decide +kernel) run89_0.entry_1 run89_0.entry_2 run89_0.entry_4 run89_0.clean_1
      run89_0.clean_2 run89_0.labels_tested run89_0.labels_ok [0, 1, 0, 1] 2 2 0

/-- The line `0o1o*01` on the host 0. -/
def line89_1 : List (Word.Point 4) := [.photon 0, .unit, .photon 1, .unit, .external, .photon 0, .photon 1]
/-- **The value of this line in the factor `pauli [0, 1, 0, 1] place 2 j 2 k 0`**, from its run. -/
theorem value89_1 (d : ℝ) :
    (monomial (baseExponents [0, 1]
        (lineNos Host0.num (line89_1.map toLinePoint) ++ run89_1.par_0.ls)) : HostLabels) *
        labelValue d run89_1.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [0, 1, 0, 1] 2 2 0)
        line89_1 :=
  pauli_line (M := Host0.products) (P := run89_1.par_0) (T := run89_1.table) (ps := run89_1.parts)
      (i := 1) (j := 2) (e := 4) (FY := run89_1.FY) (FX := run89_1.FX) (qs := run89_1.labels)
      (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl run89_1.gram_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel) run89_1.reg_zero run89_1.tested
      (by decide +kernel) run89_1.entry_1 run89_1.entry_2 run89_1.entry_4 run89_1.clean_1
      run89_1.clean_2 run89_1.labels_tested run89_1.labels_ok [0, 1, 0, 1] 2 2 0

/-- The line `0oo1*01` on the host 0. -/
def line89_2 : List (Word.Point 4) := [.photon 0, .unit, .unit, .photon 1, .external, .photon 0, .photon 1]
/-- **The value of this line in the factor `pauli [0, 1, 0, 1] place 2 j 2 k 0`**, from its run. -/
theorem value89_2 (d : ℝ) :
    (monomial (baseExponents [0, 1]
        (lineNos Host0.num (line89_2.map toLinePoint) ++ run89_2.par_0.ls)) : HostLabels) *
        labelValue d run89_2.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [0, 1, 0, 1] 2 2 0)
        line89_2 :=
  pauli_line (M := Host0.products) (P := run89_2.par_0) (T := run89_2.table) (ps := run89_2.parts)
      (i := 1) (j := 2) (e := 4) (FY := run89_2.FY) (FX := run89_2.FX) (qs := run89_2.labels)
      (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl run89_2.gram_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel) run89_2.reg_zero run89_2.tested
      (by decide +kernel) run89_2.entry_1 run89_2.entry_2 run89_2.entry_4 run89_2.clean_1
      run89_2.clean_2 run89_2.labels_tested run89_2.labels_ok [0, 1, 0, 1] 2 2 0

/-- The line `010o*1` on the host 0. -/
def line92_0 : List (Word.Point 4) := [.photon 0, .photon 1, .photon 0, .unit, .external, .photon 1]
/-- **The value of this line in the factor `pauli [0, 1, 0, 1] place 3 j 1 k 0`**, from its run. -/
theorem value92_0 (d : ℝ) :
    (monomial (baseExponents [0, 1]
        (lineNos Host0.num (line92_0.map toLinePoint) ++ run92_0.par_0.ls)) : HostLabels) *
        labelValue d run92_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [0, 1, 0, 1] 3 1 0)
        line92_0 :=
  pauli_line (M := Host0.products) (P := run92_0.par_0) (T := run92_0.table) (ps := run92_0.parts)
      (i := 1) (j := 2) (e := 4) (FY := run92_0.FY) (FX := run92_0.FX) (qs := run92_0.labels)
      (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl run92_0.gram_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel) run92_0.reg_zero run92_0.tested
      (by decide +kernel) run92_0.entry_1 run92_0.entry_2 run92_0.entry_4 run92_0.clean_1
      run92_0.clean_2 run92_0.labels_tested run92_0.labels_ok [0, 1, 0, 1] 3 1 0

/-- The line `01o0*1` on the host 0. -/
def line92_1 : List (Word.Point 4) := [.photon 0, .photon 1, .unit, .photon 0, .external, .photon 1]
/-- **The value of this line in the factor `pauli [0, 1, 0, 1] place 3 j 1 k 0`**, from its run. -/
theorem value92_1 (d : ℝ) :
    (monomial (baseExponents [0, 1]
        (lineNos Host0.num (line92_1.map toLinePoint) ++ run92_1.par_0.ls)) : HostLabels) *
        labelValue d run92_1.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [0, 1, 0, 1] 3 1 0)
        line92_1 :=
  pauli_line (M := Host0.products) (P := run92_1.par_0) (T := run92_1.table) (ps := run92_1.parts)
      (i := 1) (j := 2) (e := 4) (FY := run92_1.FY) (FX := run92_1.FX) (qs := run92_1.labels)
      (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl run92_1.gram_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel) run92_1.reg_zero run92_1.tested
      (by decide +kernel) run92_1.entry_1 run92_1.entry_2 run92_1.entry_4 run92_1.clean_1
      run92_1.clean_2 run92_1.labels_tested run92_1.labels_ok [0, 1, 0, 1] 3 1 0

/-- The line `0o10*1` on the host 0. -/
def line92_2 : List (Word.Point 4) := [.photon 0, .unit, .photon 1, .photon 0, .external, .photon 1]
/-- **The value of this line in the factor `pauli [0, 1, 0, 1] place 3 j 1 k 0`**, from its run. -/
theorem value92_2 (d : ℝ) :
    (monomial (baseExponents [0, 1]
        (lineNos Host0.num (line92_2.map toLinePoint) ++ run92_2.par_0.ls)) : HostLabels) *
        labelValue d run92_2.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [0, 1, 0, 1] 3 1 0)
        line92_2 :=
  pauli_line (M := Host0.products) (P := run92_2.par_0) (T := run92_2.table) (ps := run92_2.parts)
      (i := 1) (j := 2) (e := 4) (FY := run92_2.FY) (FX := run92_2.FX) (qs := run92_2.labels)
      (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl run92_2.gram_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel) run92_2.reg_zero run92_2.tested
      (by decide +kernel) run92_2.entry_1 run92_2.entry_2 run92_2.entry_4 run92_2.clean_1
      run92_2.clean_2 run92_2.labels_tested run92_2.labels_ok [0, 1, 0, 1] 3 1 0

/-- The line `010oo*1` on the host 0. -/
def line94_0 : List (Word.Point 4) := [.photon 0, .photon 1, .photon 0, .unit, .unit, .external, .photon 1]
/-- **The value of this line in the factor `pauli [0, 1, 0, 1] place 3 j 2 k 0`**, from its run. -/
theorem value94_0 (d : ℝ) :
    (monomial (baseExponents [0, 1]
        (lineNos Host0.num (line94_0.map toLinePoint) ++ run94_0.par_0.ls)) : HostLabels) *
        labelValue d run94_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [0, 1, 0, 1] 3 2 0)
        line94_0 :=
  pauli_line (M := Host0.products) (P := run94_0.par_0) (T := run94_0.table) (ps := run94_0.parts)
      (i := 1) (j := 2) (e := 4) (FY := run94_0.FY) (FX := run94_0.FX) (qs := run94_0.labels)
      (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl run94_0.gram_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel) run94_0.reg_zero run94_0.tested
      (by decide +kernel) run94_0.entry_1 run94_0.entry_2 run94_0.entry_4 run94_0.clean_1
      run94_0.clean_2 run94_0.labels_tested run94_0.labels_ok [0, 1, 0, 1] 3 2 0

/-- The line `01o0o*1` on the host 0. -/
def line94_1 : List (Word.Point 4) := [.photon 0, .photon 1, .unit, .photon 0, .unit, .external, .photon 1]
/-- **The value of this line in the factor `pauli [0, 1, 0, 1] place 3 j 2 k 0`**, from its run. -/
theorem value94_1 (d : ℝ) :
    (monomial (baseExponents [0, 1]
        (lineNos Host0.num (line94_1.map toLinePoint) ++ run94_1.par_0.ls)) : HostLabels) *
        labelValue d run94_1.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [0, 1, 0, 1] 3 2 0)
        line94_1 :=
  pauli_line (M := Host0.products) (P := run94_1.par_0) (T := run94_1.table) (ps := run94_1.parts)
      (i := 1) (j := 2) (e := 4) (FY := run94_1.FY) (FX := run94_1.FX) (qs := run94_1.labels)
      (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl run94_1.gram_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel) run94_1.reg_zero run94_1.tested
      (by decide +kernel) run94_1.entry_1 run94_1.entry_2 run94_1.entry_4 run94_1.clean_1
      run94_1.clean_2 run94_1.labels_tested run94_1.labels_ok [0, 1, 0, 1] 3 2 0

/-- The line `01oo0*1` on the host 0. -/
def line94_2 : List (Word.Point 4) := [.photon 0, .photon 1, .unit, .unit, .photon 0, .external, .photon 1]
/-- **The value of this line in the factor `pauli [0, 1, 0, 1] place 3 j 2 k 0`**, from its run. -/
theorem value94_2 (d : ℝ) :
    (monomial (baseExponents [0, 1]
        (lineNos Host0.num (line94_2.map toLinePoint) ++ run94_2.par_0.ls)) : HostLabels) *
        labelValue d run94_2.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [0, 1, 0, 1] 3 2 0)
        line94_2 :=
  pauli_line (M := Host0.products) (P := run94_2.par_0) (T := run94_2.table) (ps := run94_2.parts)
      (i := 1) (j := 2) (e := 4) (FY := run94_2.FY) (FX := run94_2.FX) (qs := run94_2.labels)
      (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl run94_2.gram_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel) run94_2.reg_zero run94_2.tested
      (by decide +kernel) run94_2.entry_1 run94_2.entry_2 run94_2.entry_4 run94_2.clean_1
      run94_2.clean_2 run94_2.labels_tested run94_2.labels_ok [0, 1, 0, 1] 3 2 0

/-- The line `0o10o*1` on the host 0. -/
def line94_3 : List (Word.Point 4) := [.photon 0, .unit, .photon 1, .photon 0, .unit, .external, .photon 1]
/-- **The value of this line in the factor `pauli [0, 1, 0, 1] place 3 j 2 k 0`**, from its run. -/
theorem value94_3 (d : ℝ) :
    (monomial (baseExponents [0, 1]
        (lineNos Host0.num (line94_3.map toLinePoint) ++ run94_3.par_0.ls)) : HostLabels) *
        labelValue d run94_3.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [0, 1, 0, 1] 3 2 0)
        line94_3 :=
  pauli_line (M := Host0.products) (P := run94_3.par_0) (T := run94_3.table) (ps := run94_3.parts)
      (i := 1) (j := 2) (e := 4) (FY := run94_3.FY) (FX := run94_3.FX) (qs := run94_3.labels)
      (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl run94_3.gram_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel) run94_3.reg_zero run94_3.tested
      (by decide +kernel) run94_3.entry_1 run94_3.entry_2 run94_3.entry_4 run94_3.clean_1
      run94_3.clean_2 run94_3.labels_tested run94_3.labels_ok [0, 1, 0, 1] 3 2 0

/-- The line `0o1o0*1` on the host 0. -/
def line94_4 : List (Word.Point 4) := [.photon 0, .unit, .photon 1, .unit, .photon 0, .external, .photon 1]
/-- **The value of this line in the factor `pauli [0, 1, 0, 1] place 3 j 2 k 0`**, from its run. -/
theorem value94_4 (d : ℝ) :
    (monomial (baseExponents [0, 1]
        (lineNos Host0.num (line94_4.map toLinePoint) ++ run94_4.par_0.ls)) : HostLabels) *
        labelValue d run94_4.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [0, 1, 0, 1] 3 2 0)
        line94_4 :=
  pauli_line (M := Host0.products) (P := run94_4.par_0) (T := run94_4.table) (ps := run94_4.parts)
      (i := 1) (j := 2) (e := 4) (FY := run94_4.FY) (FX := run94_4.FX) (qs := run94_4.labels)
      (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl run94_4.gram_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel) run94_4.reg_zero run94_4.tested
      (by decide +kernel) run94_4.entry_1 run94_4.entry_2 run94_4.entry_4 run94_4.clean_1
      run94_4.clean_2 run94_4.labels_tested run94_4.labels_ok [0, 1, 0, 1] 3 2 0

/-- The line `0oo10*1` on the host 0. -/
def line94_5 : List (Word.Point 4) := [.photon 0, .unit, .unit, .photon 1, .photon 0, .external, .photon 1]
/-- **The value of this line in the factor `pauli [0, 1, 0, 1] place 3 j 2 k 0`**, from its run. -/
theorem value94_5 (d : ℝ) :
    (monomial (baseExponents [0, 1]
        (lineNos Host0.num (line94_5.map toLinePoint) ++ run94_5.par_0.ls)) : HostLabels) *
        labelValue d run94_5.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [0, 1, 0, 1] 3 2 0)
        line94_5 :=
  pauli_line (M := Host0.products) (P := run94_5.par_0) (T := run94_5.table) (ps := run94_5.parts)
      (i := 1) (j := 2) (e := 4) (FY := run94_5.FY) (FX := run94_5.FX) (qs := run94_5.labels)
      (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl run94_5.gram_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel) run94_5.reg_zero run94_5.tested
      (by decide +kernel) run94_5.entry_1 run94_5.entry_2 run94_5.entry_4 run94_5.clean_1
      run94_5.clean_2 run94_5.labels_tested run94_5.labels_ok [0, 1, 0, 1] 3 2 0

/-- The line `0*1021o2` on the host 0. -/
def line95_0 : List (Word.Point 4) := [.photon 0, .external, .photon 1, .photon 0, .photon 2, .photon 1, .unit, .photon 2]
/-- **The value of this line in the factor `pauli [0, 1, 0, 2, 1, 2] place 1 j 0 k 1`**, from its run. -/
theorem value95_0 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2]
        (lineNos Host0.num (line95_0.map toLinePoint) ++ run95_0.par_0.ls)) : HostLabels) *
        labelValue d run95_0.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [0, 1, 0, 2, 1, 2] 1
        0 1) line95_0 :=
  pauli_line (M := Host0.products) (P := run95_0.par_0) (T := run95_0.table) (ps := run95_0.parts)
      (i := 1) (j := 2) (e := 4) (FY := run95_0.FY) (FX := run95_0.FX) (qs := run95_0.labels)
      (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl run95_0.gram_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel) run95_0.reg_zero run95_0.tested
      (by decide +kernel) run95_0.entry_1 run95_0.entry_2 run95_0.entry_4 run95_0.clean_1
      run95_0.clean_2 run95_0.labels_tested run95_0.labels_ok [0, 1, 0, 2, 1, 2] 1 0 1

/-- The line `0*102o12` on the host 0. -/
def line95_1 : List (Word.Point 4) := [.photon 0, .external, .photon 1, .photon 0, .photon 2, .unit, .photon 1, .photon 2]
/-- **The value of this line in the factor `pauli [0, 1, 0, 2, 1, 2] place 1 j 0 k 1`**, from its run. -/
theorem value95_1 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2]
        (lineNos Host0.num (line95_1.map toLinePoint) ++ run95_1.par_0.ls)) : HostLabels) *
        labelValue d run95_1.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [0, 1, 0, 2, 1, 2] 1
        0 1) line95_1 :=
  pauli_line (M := Host0.products) (P := run95_1.par_0) (T := run95_1.table) (ps := run95_1.parts)
      (i := 1) (j := 2) (e := 4) (FY := run95_1.FY) (FX := run95_1.FX) (qs := run95_1.labels)
      (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl run95_1.gram_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel) run95_1.reg_zero run95_1.tested
      (by decide +kernel) run95_1.entry_1 run95_1.entry_2 run95_1.entry_4 run95_1.clean_1
      run95_1.clean_2 run95_1.labels_tested run95_1.labels_ok [0, 1, 0, 2, 1, 2] 1 0 1

/-- The line `0*10o212` on the host 0. -/
def line95_2 : List (Word.Point 4) := [.photon 0, .external, .photon 1, .photon 0, .unit, .photon 2, .photon 1, .photon 2]
/-- **The value of this line in the factor `pauli [0, 1, 0, 2, 1, 2] place 1 j 0 k 1`**, from its run. -/
theorem value95_2 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2]
        (lineNos Host0.num (line95_2.map toLinePoint) ++ run95_2.par_0.ls)) : HostLabels) *
        labelValue d run95_2.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [0, 1, 0, 2, 1, 2] 1
        0 1) line95_2 :=
  pauli_line (M := Host0.products) (P := run95_2.par_0) (T := run95_2.table) (ps := run95_2.parts)
      (i := 1) (j := 2) (e := 4) (FY := run95_2.FY) (FX := run95_2.FX) (qs := run95_2.labels)
      (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl run95_2.gram_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel) run95_2.reg_zero run95_2.tested
      (by decide +kernel) run95_2.entry_1 run95_2.entry_2 run95_2.entry_4 run95_2.clean_1
      run95_2.clean_2 run95_2.labels_tested run95_2.labels_ok [0, 1, 0, 2, 1, 2] 1 0 1

/-- The line `0*1o0212` on the host 0. -/
def line95_3 : List (Word.Point 4) := [.photon 0, .external, .photon 1, .unit, .photon 0, .photon 2, .photon 1, .photon 2]
/-- **The value of this line in the factor `pauli [0, 1, 0, 2, 1, 2] place 1 j 0 k 1`**, from its run. -/
theorem value95_3 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2]
        (lineNos Host0.num (line95_3.map toLinePoint) ++ run95_3.par_0.ls)) : HostLabels) *
        labelValue d run95_3.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [0, 1, 0, 2, 1, 2] 1
        0 1) line95_3 :=
  pauli_line (M := Host0.products) (P := run95_3.par_0) (T := run95_3.table) (ps := run95_3.parts)
      (i := 1) (j := 2) (e := 4) (FY := run95_3.FY) (FX := run95_3.FX) (qs := run95_3.labels)
      (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl run95_3.gram_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel) run95_3.reg_zero run95_3.tested
      (by decide +kernel) run95_3.entry_1 run95_3.entry_2 run95_3.entry_4 run95_3.clean_1
      run95_3.clean_2 run95_3.labels_tested run95_3.labels_ok [0, 1, 0, 2, 1, 2] 1 0 1

/-- The line `0*o10212` on the host 0. -/
def line95_4 : List (Word.Point 4) := [.photon 0, .external, .unit, .photon 1, .photon 0, .photon 2, .photon 1, .photon 2]
/-- **The value of this line in the factor `pauli [0, 1, 0, 2, 1, 2] place 1 j 0 k 1`**, from its run. -/
theorem value95_4 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2]
        (lineNos Host0.num (line95_4.map toLinePoint) ++ run95_4.par_0.ls)) : HostLabels) *
        labelValue d run95_4.r_4 =
      ((64 : ℚ) : ℝ) • lineLabels (hostPhotons 0) (hostDots 0) d (.vertex true [0, 1, 0, 2, 1, 2] 1
        0 1) line95_4 :=
  pauli_line (M := Host0.products) (P := run95_4.par_0) (T := run95_4.table) (ps := run95_4.parts)
      (i := 1) (j := 2) (e := 4) (FY := run95_4.FY) (FX := run95_4.FX) (qs := run95_4.labels)
      (Host0.matches_num d) (hostPhotons_spec 0).1 (by decide +kernel) rfl run95_4.gram_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel) run95_4.reg_zero run95_4.tested
      (by decide +kernel) run95_4.entry_1 run95_4.entry_2 run95_4.entry_4 run95_4.clean_1
      run95_4.clean_2 run95_4.labels_tested run95_4.labels_ok [0, 1, 0, 2, 1, 2] 1 0 1

end QED.FourLoop.GroupV.FactorRuns
