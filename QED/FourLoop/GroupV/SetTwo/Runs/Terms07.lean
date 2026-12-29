/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.TraceLabels.HostData
public import QED.FourLoop.GroupV.TraceLabels.HostRunTerm
public import QED.FourLoop.GroupV.SetTwo.Runs.Run0815
public import QED.FourLoop.GroupV.SetTwo.Runs.Run0817
public import QED.FourLoop.GroupV.SetTwo.Runs.Run0818
public import QED.FourLoop.GroupV.SetTwo.Runs.Run0819
public import QED.FourLoop.GroupV.SetTwo.Runs.Run0830
public import QED.FourLoop.GroupV.SetTwo.Runs.Run0833
public import QED.FourLoop.GroupV.SetTwo.Runs.Run0834
public import QED.FourLoop.GroupV.SetTwo.Runs.Run0845
public import QED.FourLoop.GroupV.SetTwo.Runs.Run0848
public import QED.FourLoop.GroupV.SetTwo.Runs.Run0849

/-!
# Terms of set two from their runs, part 7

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

namespace QED.FourLoop.GroupV.SetTwo.Runs

/-- The electron line of the word `BAACDDCB` with the external vertex in line 5. -/
def line0815 : List Point := [.ph 1, .ph 0, .ph 0, .ph 2, .ph 3, .ph 3, .probe, .ph 2, .ph 1]
/-- The run of `BAACDDCB` with the external vertex in line 5 gives its term. -/
theorem term0815 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host1.num line0815 ++ run0815.par_0.ls)) :
      HostLabels) * labelValue d run0815.r_4 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 1) (hostDots 1) d
        (bare 2 [1, 0, 0, 2, 3, 3, 2, 1] 6) :=
  term_of_host_run (M := Host1.products) (v := line0815) (P := run0815.par_0) (T := run0815.table)
    (ps := run0815.parts) (i := 1) (j := 2) (e := 4) (FY := run0815.FY) (FX := run0815.FX)
    (qs := run0815.labels) Host1.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0815.gram_ok
    (by decide +kernel) (by decide +kernel) run0815.reg_zero run0815.tested (by decide +kernel)
    run0815.entry_1 run0815.entry_2 run0815.entry_4 run0815.clean_1 run0815.clean_2
    run0815.labels_tested run0815.labels_ok d

/-- The electron line of the word `BAACCDDB` with the external vertex in line 1. -/
def line0817 : List Point := [.ph 1, .ph 0, .probe, .ph 0, .ph 2, .ph 2, .ph 3, .ph 3, .ph 1]
/-- The run of `BAACCDDB` with the external vertex in line 1 gives its term. -/
theorem term0817 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host3.num line0817 ++ run0817.par_0.ls)) :
      HostLabels) * labelValue d run0817.r_4 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 3) (hostDots 3) d
        (bare 2 [1, 0, 0, 2, 2, 3, 3, 1] 2) :=
  term_of_host_run (M := Host3.products) (v := line0817) (P := run0817.par_0) (T := run0817.table)
    (ps := run0817.parts) (i := 1) (j := 2) (e := 4) (FY := run0817.FY) (FX := run0817.FX)
    (qs := run0817.labels) Host3.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0817.gram_ok
    (by decide +kernel) (by decide +kernel) run0817.reg_zero run0817.tested (by decide +kernel)
    run0817.entry_1 run0817.entry_2 run0817.entry_4 run0817.clean_1 run0817.clean_2
    run0817.labels_tested run0817.labels_ok d

/-- The electron line of the word `BAACDCDB` with the external vertex in line 1. -/
def line0818 : List Point := [.ph 1, .ph 0, .probe, .ph 0, .ph 2, .ph 3, .ph 2, .ph 3, .ph 1]
/-- The run of `BAACDCDB` with the external vertex in line 1 gives its term. -/
theorem term0818 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host3.num line0818 ++ run0818.par_0.ls)) :
      HostLabels) * labelValue d run0818.r_4 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 3) (hostDots 3) d
        (bare 2 [1, 0, 0, 2, 3, 2, 3, 1] 2) :=
  term_of_host_run (M := Host3.products) (v := line0818) (P := run0818.par_0) (T := run0818.table)
    (ps := run0818.parts) (i := 1) (j := 2) (e := 4) (FY := run0818.FY) (FX := run0818.FX)
    (qs := run0818.labels) Host3.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0818.gram_ok
    (by decide +kernel) (by decide +kernel) run0818.reg_zero run0818.tested (by decide +kernel)
    run0818.entry_1 run0818.entry_2 run0818.entry_4 run0818.clean_1 run0818.clean_2
    run0818.labels_tested run0818.labels_ok d

/-- The electron line of the word `BAACDDCB` with the external vertex in line 1. -/
def line0819 : List Point := [.ph 1, .ph 0, .probe, .ph 0, .ph 2, .ph 3, .ph 3, .ph 2, .ph 1]
/-- The run of `BAACDDCB` with the external vertex in line 1 gives its term. -/
theorem term0819 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host1.num line0819 ++ run0819.par_0.ls)) :
      HostLabels) * labelValue d run0819.r_4 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 1) (hostDots 1) d
        (bare 2 [1, 0, 0, 2, 3, 3, 2, 1] 2) :=
  term_of_host_run (M := Host1.products) (v := line0819) (P := run0819.par_0) (T := run0819.table)
    (ps := run0819.parts) (i := 1) (j := 2) (e := 4) (FY := run0819.FY) (FX := run0819.FX)
    (qs := run0819.labels) Host1.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0819.gram_ok
    (by decide +kernel) (by decide +kernel) run0819.reg_zero run0819.tested (by decide +kernel)
    run0819.entry_1 run0819.entry_2 run0819.entry_4 run0819.clean_1 run0819.clean_2
    run0819.labels_tested run0819.labels_ok d

/-- The electron line of the word `CDBDAABC` with the external vertex in line 5. -/
def line0830 : List Point := [.ph 2, .ph 3, .ph 1, .ph 3, .ph 0, .ph 0, .probe, .ph 1, .ph 2]
/-- The run of `CDBDAABC` with the external vertex in line 5 gives its term. -/
theorem term0830 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host5.num line0830 ++ run0830.par_0.ls)) :
      HostLabels) * labelValue d run0830.r_4 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 5) (hostDots 5) d
        (bare 2 [2, 3, 1, 3, 0, 0, 1, 2] 6) :=
  term_of_host_run (M := Host5.products) (v := line0830) (P := run0830.par_0) (T := run0830.table)
    (ps := run0830.parts) (i := 1) (j := 2) (e := 4) (FY := run0830.FY) (FX := run0830.FX)
    (qs := run0830.labels) Host5.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0830.gram_ok
    (by decide +kernel) (by decide +kernel) run0830.reg_zero run0830.tested (by decide +kernel)
    run0830.entry_1 run0830.entry_2 run0830.entry_4 run0830.clean_1 run0830.clean_2
    run0830.labels_tested run0830.labels_ok d

/-- The electron line of the word `BACADCDB` with the external vertex in line 1. -/
def line0833 : List Point := [.ph 1, .ph 0, .probe, .ph 2, .ph 0, .ph 3, .ph 2, .ph 3, .ph 1]
/-- The run of `BACADCDB` with the external vertex in line 1 gives its term. -/
theorem term0833 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host7.num line0833 ++ run0833.par_0.ls)) :
      HostLabels) * labelValue d run0833.r_8 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 7) (hostDots 7) d
        (bare 2 [1, 0, 2, 0, 3, 2, 3, 1] 2) :=
  term_of_host_run (M := Host7.products) (v := line0833) (P := run0833.par_0) (T := run0833.table)
    (ps := run0833.parts) (i := 5) (j := 6) (e := 8) (FY := run0833.FY) (FX := run0833.FX)
    (qs := run0833.labels) Host7.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0833.gram_ok
    (by decide +kernel) (by decide +kernel) run0833.reg_zero run0833.tested (by decide +kernel)
    run0833.entry_5 run0833.entry_6 run0833.entry_8 run0833.clean_5 run0833.clean_6
    run0833.labels_tested run0833.labels_ok d

/-- The electron line of the word `CDBDAABC` with the external vertex in line 1. -/
def line0834 : List Point := [.ph 2, .ph 3, .probe, .ph 1, .ph 3, .ph 0, .ph 0, .ph 1, .ph 2]
/-- The run of `CDBDAABC` with the external vertex in line 1 gives its term. -/
theorem term0834 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host5.num line0834 ++ run0834.par_0.ls)) :
      HostLabels) * labelValue d run0834.r_4 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 5) (hostDots 5) d
        (bare 2 [2, 3, 1, 3, 0, 0, 1, 2] 2) :=
  term_of_host_run (M := Host5.products) (v := line0834) (P := run0834.par_0) (T := run0834.table)
    (ps := run0834.parts) (i := 1) (j := 2) (e := 4) (FY := run0834.FY) (FX := run0834.FX)
    (qs := run0834.labels) Host5.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0834.gram_ok
    (by decide +kernel) (by decide +kernel) run0834.reg_zero run0834.tested (by decide +kernel)
    run0834.entry_1 run0834.entry_2 run0834.entry_4 run0834.clean_1 run0834.clean_2
    run0834.labels_tested run0834.labels_ok d

/-- The electron line of the word `BACDADCB` with the external vertex in line 5. -/
def line0845 : List Point := [.ph 1, .ph 0, .ph 2, .ph 3, .ph 0, .ph 3, .probe, .ph 2, .ph 1]
/-- The run of `BACDADCB` with the external vertex in line 5 gives its term. -/
theorem term0845 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host13.num line0845 ++ run0845.par_0.ls)) :
      HostLabels) * labelValue d run0845.r_8 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 13) (hostDots 13) d
        (bare 2 [1, 0, 2, 3, 0, 3, 2, 1] 6) :=
  term_of_host_run (M := Host13.products) (v := line0845) (P := run0845.par_0) (T := run0845.table)
    (ps := run0845.parts) (i := 5) (j := 6) (e := 8) (FY := run0845.FY) (FX := run0845.FX)
    (qs := run0845.labels) Host13.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0845.gram_ok
    (by decide +kernel) (by decide +kernel) run0845.reg_zero run0845.tested (by decide +kernel)
    run0845.entry_5 run0845.entry_6 run0845.entry_8 run0845.clean_5 run0845.clean_6
    run0845.labels_tested run0845.labels_ok d

/-- The electron line of the word `BACDACDB` with the external vertex in line 1. -/
def line0848 : List Point := [.ph 1, .ph 0, .probe, .ph 2, .ph 3, .ph 0, .ph 2, .ph 3, .ph 1]
/-- The run of `BACDACDB` with the external vertex in line 1 gives its term. -/
theorem term0848 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host12.num line0848 ++ run0848.par_0.ls)) :
      HostLabels) * labelValue d run0848.r_10 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 12) (hostDots 12) d
        (bare 2 [1, 0, 2, 3, 0, 2, 3, 1] 2) :=
  term_of_host_run (M := Host12.products) (v := line0848) (P := run0848.par_0) (T := run0848.table)
    (ps := run0848.parts) (i := 6) (j := 7) (e := 10) (FY := run0848.FY) (FX := run0848.FX)
    (qs := run0848.labels) Host12.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0848.gram_ok
    (by decide +kernel) (by decide +kernel) run0848.reg_zero run0848.tested (by decide +kernel)
    run0848.entry_6 run0848.entry_7 run0848.entry_10 run0848.clean_6 run0848.clean_7
    run0848.labels_tested run0848.labels_ok d

/-- The electron line of the word `BACDADCB` with the external vertex in line 1. -/
def line0849 : List Point := [.ph 1, .ph 0, .probe, .ph 2, .ph 3, .ph 0, .ph 3, .ph 2, .ph 1]
/-- The run of `BACDADCB` with the external vertex in line 1 gives its term. -/
theorem term0849 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host13.num line0849 ++ run0849.par_0.ls)) :
      HostLabels) * labelValue d run0849.r_11 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 13) (hostDots 13) d
        (bare 2 [1, 0, 2, 3, 0, 3, 2, 1] 2) :=
  term_of_host_run (M := Host13.products) (v := line0849) (P := run0849.par_0) (T := run0849.table)
    (ps := run0849.parts) (i := 7) (j := 8) (e := 11) (FY := run0849.FY) (FX := run0849.FX)
    (qs := run0849.labels) Host13.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0849.gram_ok
    (by decide +kernel) (by decide +kernel) run0849.reg_zero run0849.tested (by decide +kernel)
    run0849.entry_7 run0849.entry_8 run0849.entry_11 run0849.clean_7 run0849.clean_8
    run0849.labels_tested run0849.labels_ok d

end QED.FourLoop.GroupV.SetTwo.Runs
