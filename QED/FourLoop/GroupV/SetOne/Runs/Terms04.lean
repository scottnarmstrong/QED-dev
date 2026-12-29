/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.TraceLabels.HostData
public import QED.FourLoop.GroupV.TraceLabels.HostRunTerm
public import QED.FourLoop.GroupV.SetOne.Runs.Run0492
public import QED.FourLoop.GroupV.SetOne.Runs.Run0493
public import QED.FourLoop.GroupV.SetOne.Runs.Run0504
public import QED.FourLoop.GroupV.SetOne.Runs.Run0512
public import QED.FourLoop.GroupV.SetOne.Runs.Run0521
public import QED.FourLoop.GroupV.SetOne.Runs.Run0539
public import QED.FourLoop.GroupV.SetOne.Runs.Run0542
public import QED.FourLoop.GroupV.SetOne.Runs.Run0545
public import QED.FourLoop.GroupV.SetOne.Runs.Run0551
public import QED.FourLoop.GroupV.SetOne.Runs.Run0553

/-!
# Terms of set one from their runs, part 4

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

/-- The electron line of the word `ABCADCDB` with the external vertex in line 0. -/
def line0492 : List Point := [.ph 0, .probe, .ph 1, .ph 2, .ph 0, .ph 3, .ph 2, .ph 3, .ph 1]
/-- The run of `ABCADCDB` with the external vertex in line 0 gives its term. -/
theorem term0492 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host7.num line0492 ++ run0492.par_0.ls)) :
      HostLabels) * labelValue d run0492.r_8 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 7) (hostDots 7) d
        (bare 2 [0, 1, 2, 0, 3, 2, 3, 1] 1) :=
  term_of_host_run (M := Host7.products) (v := line0492) (P := run0492.par_0) (T := run0492.table)
    (ps := run0492.parts) (i := 5) (j := 6) (e := 8) (FY := run0492.FY) (FX := run0492.FX)
    (qs := run0492.labels) Host7.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0492.gram_ok
    (by decide +kernel) (by decide +kernel) run0492.reg_zero run0492.tested (by decide +kernel)
    run0492.entry_5 run0492.entry_6 run0492.entry_8 run0492.clean_5 run0492.clean_6
    run0492.labels_tested run0492.labels_ok d

/-- The electron line of the word `ABCADDCB` with the external vertex in line 0. -/
def line0493 : List Point := [.ph 0, .probe, .ph 1, .ph 2, .ph 0, .ph 3, .ph 3, .ph 2, .ph 1]
/-- The run of `ABCADDCB` with the external vertex in line 0 gives its term. -/
theorem term0493 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host7.num line0493 ++ run0493.par_0.ls)) :
      HostLabels) * labelValue d run0493.r_4 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 7) (hostDots 7) d
        (bare 2 [0, 1, 2, 0, 3, 3, 2, 1] 1) :=
  term_of_host_run (M := Host7.products) (v := line0493) (P := run0493.par_0) (T := run0493.table)
    (ps := run0493.parts) (i := 1) (j := 2) (e := 4) (FY := run0493.FY) (FX := run0493.FX)
    (qs := run0493.labels) Host7.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0493.gram_ok
    (by decide +kernel) (by decide +kernel) run0493.reg_zero run0493.tested (by decide +kernel)
    run0493.entry_1 run0493.entry_2 run0493.entry_4 run0493.clean_1 run0493.clean_2
    run0493.labels_tested run0493.labels_ok d

/-- The electron line of the word `CDBDCAAB` with the external vertex in line 6. -/
def line0504 : List Point := [.ph 2, .ph 3, .ph 1, .ph 3, .ph 2, .ph 0, .ph 0, .probe, .ph 1]
/-- The run of `CDBDCAAB` with the external vertex in line 6 gives its term. -/
theorem term0504 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host2.num line0504 ++ run0504.par_0.ls)) :
      HostLabels) * labelValue d run0504.r_4 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 2) (hostDots 2) d
        (bare 2 [2, 3, 1, 3, 2, 0, 0, 1] 7) :=
  term_of_host_run (M := Host2.products) (v := line0504) (P := run0504.par_0) (T := run0504.table)
    (ps := run0504.parts) (i := 1) (j := 2) (e := 4) (FY := run0504.FY) (FX := run0504.FX)
    (qs := run0504.labels) Host2.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0504.gram_ok
    (by decide +kernel) (by decide +kernel) run0504.reg_zero run0504.tested (by decide +kernel)
    run0504.entry_1 run0504.entry_2 run0504.entry_4 run0504.clean_1 run0504.clean_2
    run0504.labels_tested run0504.labels_ok d

/-- The electron line of the word `ABCDABDC` with the external vertex in line 6. -/
def line0512 : List Point := [.ph 0, .ph 1, .ph 2, .ph 3, .ph 0, .ph 1, .ph 3, .probe, .ph 2]
/-- The run of `ABCDABDC` with the external vertex in line 6 gives its term. -/
theorem term0512 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host9.num line0512 ++ run0512.par_0.ls)) :
      HostLabels) * labelValue d run0512.r_15 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 9) (hostDots 9) d
        (bare 2 [0, 1, 2, 3, 0, 1, 3, 2] 7) :=
  term_of_host_run (M := Host9.products) (v := line0512) (P := run0512.par_0) (T := run0512.table)
    (ps := run0512.parts) (i := 10) (j := 11) (e := 15) (FY := run0512.FY) (FX := run0512.FX)
    (qs := run0512.labels) Host9.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0512.gram_ok
    (by decide +kernel) (by decide +kernel) run0512.reg_zero run0512.tested (by decide +kernel)
    run0512.entry_10 run0512.entry_11 run0512.entry_15 run0512.clean_10 run0512.clean_11
    run0512.labels_tested run0512.labels_ok d

/-- The electron line of the word `ABCDADBC` with the external vertex in line 6. -/
def line0521 : List Point := [.ph 0, .ph 1, .ph 2, .ph 3, .ph 0, .ph 3, .ph 1, .probe, .ph 2]
/-- The run of `ABCDADBC` with the external vertex in line 6 gives its term. -/
theorem term0521 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host11.num line0521 ++ run0521.par_0.ls)) :
      HostLabels) * labelValue d run0521.r_11 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 11) (hostDots 11) d
        (bare 2 [0, 1, 2, 3, 0, 3, 1, 2] 7) :=
  term_of_host_run (M := Host11.products) (v := line0521) (P := run0521.par_0) (T := run0521.table)
    (ps := run0521.parts) (i := 5) (j := 6) (e := 11) (FY := run0521.FY) (FX := run0521.FX)
    (qs := run0521.labels) Host11.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0521.gram_ok
    (by decide +kernel) (by decide +kernel) run0521.reg_zero run0521.tested (by decide +kernel)
    run0521.entry_5 run0521.entry_6 run0521.entry_11 run0521.clean_5 run0521.clean_6
    run0521.labels_tested run0521.labels_ok d

/-- The electron line of the word `CBDDCAAB` with the external vertex in line 6. -/
def line0539 : List Point := [.ph 2, .ph 1, .ph 3, .ph 3, .ph 2, .ph 0, .ph 0, .probe, .ph 1]
/-- The run of `CBDDCAAB` with the external vertex in line 6 gives its term. -/
theorem term0539 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host2.num line0539 ++ run0539.par_0.ls)) :
      HostLabels) * labelValue d run0539.r_4 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 2) (hostDots 2) d
        (bare 2 [2, 1, 3, 3, 2, 0, 0, 1] 7) :=
  term_of_host_run (M := Host2.products) (v := line0539) (P := run0539.par_0) (T := run0539.table)
    (ps := run0539.parts) (i := 1) (j := 2) (e := 4) (FY := run0539.FY) (FX := run0539.FX)
    (qs := run0539.labels) Host2.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0539.gram_ok
    (by decide +kernel) (by decide +kernel) run0539.reg_zero run0539.tested (by decide +kernel)
    run0539.entry_1 run0539.entry_2 run0539.entry_4 run0539.clean_1 run0539.clean_2
    run0539.labels_tested run0539.labels_ok d

/-- The electron line of the word `ABCDACDB` with the external vertex in line 6. -/
def line0542 : List Point := [.ph 0, .ph 1, .ph 2, .ph 3, .ph 0, .ph 2, .ph 3, .probe, .ph 1]
/-- The run of `ABCDACDB` with the external vertex in line 6 gives its term. -/
theorem term0542 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host12.num line0542 ++ run0542.par_0.ls)) :
      HostLabels) * labelValue d run0542.r_11 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 12) (hostDots 12) d
        (bare 2 [0, 1, 2, 3, 0, 2, 3, 1] 7) :=
  term_of_host_run (M := Host12.products) (v := line0542) (P := run0542.par_0) (T := run0542.table)
    (ps := run0542.parts) (i := 6) (j := 7) (e := 11) (FY := run0542.FY) (FX := run0542.FX)
    (qs := run0542.labels) Host12.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0542.gram_ok
    (by decide +kernel) (by decide +kernel) run0542.reg_zero run0542.tested (by decide +kernel)
    run0542.entry_6 run0542.entry_7 run0542.entry_11 run0542.clean_6 run0542.clean_7
    run0542.labels_tested run0542.labels_ok d

/-- The electron line of the word `ABCDADCB` with the external vertex in line 6. -/
def line0545 : List Point := [.ph 0, .ph 1, .ph 2, .ph 3, .ph 0, .ph 3, .ph 2, .probe, .ph 1]
/-- The run of `ABCDADCB` with the external vertex in line 6 gives its term. -/
theorem term0545 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host13.num line0545 ++ run0545.par_0.ls)) :
      HostLabels) * labelValue d run0545.r_9 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 13) (hostDots 13) d
        (bare 2 [0, 1, 2, 3, 0, 3, 2, 1] 7) :=
  term_of_host_run (M := Host13.products) (v := line0545) (P := run0545.par_0) (T := run0545.table)
    (ps := run0545.parts) (i := 4) (j := 5) (e := 9) (FY := run0545.FY) (FX := run0545.FX)
    (qs := run0545.labels) Host13.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0545.gram_ok
    (by decide +kernel) (by decide +kernel) run0545.reg_zero run0545.tested (by decide +kernel)
    run0545.entry_4 run0545.entry_5 run0545.entry_9 run0545.clean_4 run0545.clean_5
    run0545.labels_tested run0545.labels_ok d

/-- The electron line of the word `BAACBDDC` with the external vertex in line 0. -/
def line0551 : List Point := [.ph 1, .probe, .ph 0, .ph 0, .ph 2, .ph 1, .ph 3, .ph 3, .ph 2]
/-- The run of `BAACBDDC` with the external vertex in line 0 gives its term. -/
theorem term0551 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host0.num line0551 ++ run0551.par_0.ls)) :
      HostLabels) * labelValue d run0551.r_4 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 0) (hostDots 0) d
        (bare 2 [1, 0, 0, 2, 1, 3, 3, 2] 1) :=
  term_of_host_run (M := Host0.products) (v := line0551) (P := run0551.par_0) (T := run0551.table)
    (ps := run0551.parts) (i := 1) (j := 2) (e := 4) (FY := run0551.FY) (FX := run0551.FX)
    (qs := run0551.labels) Host0.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0551.gram_ok
    (by decide +kernel) (by decide +kernel) run0551.reg_zero run0551.tested (by decide +kernel)
    run0551.entry_1 run0551.entry_2 run0551.entry_4 run0551.clean_1 run0551.clean_2
    run0551.labels_tested run0551.labels_ok d

/-- The electron line of the word `CDBDCAAB` with the external vertex in line 0. -/
def line0553 : List Point := [.ph 2, .probe, .ph 3, .ph 1, .ph 3, .ph 2, .ph 0, .ph 0, .ph 1]
/-- The run of `CDBDCAAB` with the external vertex in line 0 gives its term. -/
theorem term0553 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host2.num line0553 ++ run0553.par_0.ls)) :
      HostLabels) * labelValue d run0553.r_4 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 2) (hostDots 2) d
        (bare 2 [2, 3, 1, 3, 2, 0, 0, 1] 1) :=
  term_of_host_run (M := Host2.products) (v := line0553) (P := run0553.par_0) (T := run0553.table)
    (ps := run0553.parts) (i := 1) (j := 2) (e := 4) (FY := run0553.FY) (FX := run0553.FX)
    (qs := run0553.labels) Host2.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0553.gram_ok
    (by decide +kernel) (by decide +kernel) run0553.reg_zero run0553.tested (by decide +kernel)
    run0553.entry_1 run0553.entry_2 run0553.entry_4 run0553.clean_1 run0553.clean_2
    run0553.labels_tested run0553.labels_ok d

end QED.FourLoop.GroupV.SetOne.Runs
