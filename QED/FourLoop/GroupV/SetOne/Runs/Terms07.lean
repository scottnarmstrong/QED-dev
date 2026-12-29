/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.TraceLabels.HostData
public import QED.FourLoop.GroupV.TraceLabels.HostRunTerm
public import QED.FourLoop.GroupV.SetOne.Runs.Run0788
public import QED.FourLoop.GroupV.SetOne.Runs.Run0789
public import QED.FourLoop.GroupV.SetOne.Runs.Run0791
public import QED.FourLoop.GroupV.SetOne.Runs.Run0792
public import QED.FourLoop.GroupV.SetOne.Runs.Run0794
public import QED.FourLoop.GroupV.SetOne.Runs.Run0795
public import QED.FourLoop.GroupV.SetOne.Runs.Run0798
public import QED.FourLoop.GroupV.SetOne.Runs.Run0799
public import QED.FourLoop.GroupV.SetOne.Runs.Run0800
public import QED.FourLoop.GroupV.SetOne.Runs.Run0801

/-!
# Terms of set one from their runs, part 7

For each word: its line, and the theorem that the last register of its run is the term of the word
in the list of the set, up to the monomial of the photons and lines and a number. Written by a
program from the list of the terms.
-/

@[expose] public section

open QED.DimReg.GaussCert
open QED.FourLoop.LineTrace (Point lineNos)
open QED.FourLoop.LineTrace.PackedSound (labelValue)
open QED.FourLoop.GroupV.TraceLabels
open QED.FourLoop.GroupV.Word hiding Point

namespace QED.FourLoop.GroupV.SetOne.Runs

/-- The electron line of the word `BAACDCDB` with the external vertex in line 0. -/
def line0788 : List Point := [.ph 1, .probe, .ph 0, .ph 0, .ph 2, .ph 3, .ph 2, .ph 3, .ph 1]
/-- The run of `BAACDCDB` with the external vertex in line 0 gives its term. -/
theorem term0788 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host3.num line0788 ++ run0788.par_0.ls)) :
      HostLabels) * labelValue d run0788.r_4 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 3) (hostDots 3) d
        (bare 2 [1, 0, 0, 2, 3, 2, 3, 1] 1) :=
  term_of_host_run (M := Host3.products) (v := line0788) (P := run0788.par_0) (T := run0788.table)
    (ps := run0788.parts) (i := 1) (j := 2) (e := 4) (FY := run0788.FY) (FX := run0788.FX)
    (qs := run0788.labels) Host3.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0788.gram_ok
    (by decide +kernel) (by decide +kernel) run0788.reg_zero run0788.tested (by decide +kernel)
    run0788.entry_1 run0788.entry_2 run0788.entry_4 run0788.clean_1 run0788.clean_2
    run0788.labels_tested run0788.labels_ok d

/-- The electron line of the word `BAACDDCB` with the external vertex in line 0. -/
def line0789 : List Point := [.ph 1, .probe, .ph 0, .ph 0, .ph 2, .ph 3, .ph 3, .ph 2, .ph 1]
/-- The run of `BAACDDCB` with the external vertex in line 0 gives its term. -/
theorem term0789 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host1.num line0789 ++ run0789.par_0.ls)) :
      HostLabels) * labelValue d run0789.r_4 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 1) (hostDots 1) d
        (bare 2 [1, 0, 0, 2, 3, 3, 2, 1] 1) :=
  term_of_host_run (M := Host1.products) (v := line0789) (P := run0789.par_0) (T := run0789.table)
    (ps := run0789.parts) (i := 1) (j := 2) (e := 4) (FY := run0789.FY) (FX := run0789.FX)
    (qs := run0789.labels) Host1.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0789.gram_ok
    (by decide +kernel) (by decide +kernel) run0789.reg_zero run0789.tested (by decide +kernel)
    run0789.entry_1 run0789.entry_2 run0789.entry_4 run0789.clean_1 run0789.clean_2
    run0789.labels_tested run0789.labels_ok d

/-- The electron line of the word `BACADCDB` with the external vertex in line 0. -/
def line0791 : List Point := [.ph 1, .probe, .ph 0, .ph 2, .ph 0, .ph 3, .ph 2, .ph 3, .ph 1]
/-- The run of `BACADCDB` with the external vertex in line 0 gives its term. -/
theorem term0791 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host7.num line0791 ++ run0791.par_0.ls)) :
      HostLabels) * labelValue d run0791.r_4 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 7) (hostDots 7) d
        (bare 2 [1, 0, 2, 0, 3, 2, 3, 1] 1) :=
  term_of_host_run (M := Host7.products) (v := line0791) (P := run0791.par_0) (T := run0791.table)
    (ps := run0791.parts) (i := 1) (j := 2) (e := 4) (FY := run0791.FY) (FX := run0791.FX)
    (qs := run0791.labels) Host7.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0791.gram_ok
    (by decide +kernel) (by decide +kernel) run0791.reg_zero run0791.tested (by decide +kernel)
    run0791.entry_1 run0791.entry_2 run0791.entry_4 run0791.clean_1 run0791.clean_2
    run0791.labels_tested run0791.labels_ok d

/-- The electron line of the word `CDBDAABC` with the external vertex in line 0. -/
def line0792 : List Point := [.ph 2, .probe, .ph 3, .ph 1, .ph 3, .ph 0, .ph 0, .ph 1, .ph 2]
/-- The run of `CDBDAABC` with the external vertex in line 0 gives its term. -/
theorem term0792 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host5.num line0792 ++ run0792.par_0.ls)) :
      HostLabels) * labelValue d run0792.r_4 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 5) (hostDots 5) d
        (bare 2 [2, 3, 1, 3, 0, 0, 1, 2] 1) :=
  term_of_host_run (M := Host5.products) (v := line0792) (P := run0792.par_0) (T := run0792.table)
    (ps := run0792.parts) (i := 1) (j := 2) (e := 4) (FY := run0792.FY) (FX := run0792.FX)
    (qs := run0792.labels) Host5.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0792.gram_ok
    (by decide +kernel) (by decide +kernel) run0792.reg_zero run0792.tested (by decide +kernel)
    run0792.entry_1 run0792.entry_2 run0792.entry_4 run0792.clean_1 run0792.clean_2
    run0792.labels_tested run0792.labels_ok d

/-- The electron line of the word `BACDACDB` with the external vertex in line 0. -/
def line0794 : List Point := [.ph 1, .probe, .ph 0, .ph 2, .ph 3, .ph 0, .ph 2, .ph 3, .ph 1]
/-- The run of `BACDACDB` with the external vertex in line 0 gives its term. -/
theorem term0794 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host12.num line0794 ++ run0794.par_0.ls)) :
      HostLabels) * labelValue d run0794.r_7 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 12) (hostDots 12) d
        (bare 2 [1, 0, 2, 3, 0, 2, 3, 1] 1) :=
  term_of_host_run (M := Host12.products) (v := line0794) (P := run0794.par_0) (T := run0794.table)
    (ps := run0794.parts) (i := 4) (j := 5) (e := 7) (FY := run0794.FY) (FX := run0794.FX)
    (qs := run0794.labels) Host12.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0794.gram_ok
    (by decide +kernel) (by decide +kernel) run0794.reg_zero run0794.tested (by decide +kernel)
    run0794.entry_4 run0794.entry_5 run0794.entry_7 run0794.clean_4 run0794.clean_5
    run0794.labels_tested run0794.labels_ok d

/-- The electron line of the word `BACDADCB` with the external vertex in line 0. -/
def line0795 : List Point := [.ph 1, .probe, .ph 0, .ph 2, .ph 3, .ph 0, .ph 3, .ph 2, .ph 1]
/-- The run of `BACDADCB` with the external vertex in line 0 gives its term. -/
theorem term0795 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host13.num line0795 ++ run0795.par_0.ls)) :
      HostLabels) * labelValue d run0795.r_6 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 13) (hostDots 13) d
        (bare 2 [1, 0, 2, 3, 0, 3, 2, 1] 1) :=
  term_of_host_run (M := Host13.products) (v := line0795) (P := run0795.par_0) (T := run0795.table)
    (ps := run0795.parts) (i := 3) (j := 4) (e := 6) (FY := run0795.FY) (FX := run0795.FX)
    (qs := run0795.labels) Host13.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0795.gram_ok
    (by decide +kernel) (by decide +kernel) run0795.reg_zero run0795.tested (by decide +kernel)
    run0795.entry_3 run0795.entry_4 run0795.entry_6 run0795.clean_3 run0795.clean_4
    run0795.labels_tested run0795.labels_ok d

/-- The electron line of the word `BACDDACB` with the external vertex in line 0. -/
def line0798 : List Point := [.ph 1, .probe, .ph 0, .ph 2, .ph 3, .ph 3, .ph 0, .ph 2, .ph 1]
/-- The run of `BACDDACB` with the external vertex in line 0 gives its term. -/
theorem term0798 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host13.num line0798 ++ run0798.par_0.ls)) :
      HostLabels) * labelValue d run0798.r_4 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 13) (hostDots 13) d
        (bare 2 [1, 0, 2, 3, 3, 0, 2, 1] 1) :=
  term_of_host_run (M := Host13.products) (v := line0798) (P := run0798.par_0) (T := run0798.table)
    (ps := run0798.parts) (i := 1) (j := 2) (e := 4) (FY := run0798.FY) (FX := run0798.FX)
    (qs := run0798.labels) Host13.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0798.gram_ok
    (by decide +kernel) (by decide +kernel) run0798.reg_zero run0798.tested (by decide +kernel)
    run0798.entry_1 run0798.entry_2 run0798.entry_4 run0798.clean_1 run0798.clean_2
    run0798.labels_tested run0798.labels_ok d

/-- The electron line of the word `CBAADDBC` with the external vertex in line 0. -/
def line0799 : List Point := [.ph 2, .probe, .ph 1, .ph 0, .ph 0, .ph 3, .ph 3, .ph 1, .ph 2]
/-- The run of `CBAADDBC` with the external vertex in line 0 gives its term. -/
theorem term0799 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host5.num line0799 ++ run0799.par_0.ls)) :
      HostLabels) * labelValue d run0799.r_4 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 5) (hostDots 5) d
        (bare 2 [2, 1, 0, 0, 3, 3, 1, 2] 1) :=
  term_of_host_run (M := Host5.products) (v := line0799) (P := run0799.par_0) (T := run0799.table)
    (ps := run0799.parts) (i := 1) (j := 2) (e := 4) (FY := run0799.FY) (FX := run0799.FX)
    (qs := run0799.labels) Host5.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0799.gram_ok
    (by decide +kernel) (by decide +kernel) run0799.reg_zero run0799.tested (by decide +kernel)
    run0799.entry_1 run0799.entry_2 run0799.entry_4 run0799.clean_1 run0799.clean_2
    run0799.labels_tested run0799.labels_ok d

/-- The electron line of the word `CBADADBC` with the external vertex in line 0. -/
def line0800 : List Point := [.ph 2, .probe, .ph 1, .ph 0, .ph 3, .ph 0, .ph 3, .ph 1, .ph 2]
/-- The run of `CBADADBC` with the external vertex in line 0 gives its term. -/
theorem term0800 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host11.num line0800 ++ run0800.par_0.ls)) :
      HostLabels) * labelValue d run0800.r_4 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 11) (hostDots 11) d
        (bare 2 [2, 1, 0, 3, 0, 3, 1, 2] 1) :=
  term_of_host_run (M := Host11.products) (v := line0800) (P := run0800.par_0) (T := run0800.table)
    (ps := run0800.parts) (i := 1) (j := 2) (e := 4) (FY := run0800.FY) (FX := run0800.FX)
    (qs := run0800.labels) Host11.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0800.gram_ok
    (by decide +kernel) (by decide +kernel) run0800.reg_zero run0800.tested (by decide +kernel)
    run0800.entry_1 run0800.entry_2 run0800.entry_4 run0800.clean_1 run0800.clean_2
    run0800.labels_tested run0800.labels_ok d

/-- The electron line of the word `ABCDDCBA` with the external vertex in line 0. -/
def line0801 : List Point := [.ph 0, .probe, .ph 1, .ph 2, .ph 3, .ph 3, .ph 2, .ph 1, .ph 0]
/-- The run of `ABCDDCBA` with the external vertex in line 0 gives its term. -/
theorem term0801 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host8.num line0801 ++ run0801.par_0.ls)) :
      HostLabels) * labelValue d run0801.r_4 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 8) (hostDots 8) d
        (bare 2 [0, 1, 2, 3, 3, 2, 1, 0] 1) :=
  term_of_host_run (M := Host8.products) (v := line0801) (P := run0801.par_0) (T := run0801.table)
    (ps := run0801.parts) (i := 1) (j := 2) (e := 4) (FY := run0801.FY) (FX := run0801.FX)
    (qs := run0801.labels) Host8.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0801.gram_ok
    (by decide +kernel) (by decide +kernel) run0801.reg_zero run0801.tested (by decide +kernel)
    run0801.entry_1 run0801.entry_2 run0801.entry_4 run0801.clean_1 run0801.clean_2
    run0801.labels_tested run0801.labels_ok d

end QED.FourLoop.GroupV.SetOne.Runs
