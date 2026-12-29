/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.TraceLabels.HostData
public import QED.FourLoop.GroupV.TraceLabels.HostRunTerm
public import QED.FourLoop.GroupV.SetOne.Runs.Run0554
public import QED.FourLoop.GroupV.SetOne.Runs.Run0555
public import QED.FourLoop.GroupV.SetOne.Runs.Run0557
public import QED.FourLoop.GroupV.SetOne.Runs.Run0558
public import QED.FourLoop.GroupV.SetOne.Runs.Run0559
public import QED.FourLoop.GroupV.SetOne.Runs.Run0560
public import QED.FourLoop.GroupV.SetOne.Runs.Run0561
public import QED.FourLoop.GroupV.SetOne.Runs.Run0611
public import QED.FourLoop.GroupV.SetOne.Runs.Run0614
public import QED.FourLoop.GroupV.SetOne.Runs.Run0617

/-!
# Terms of set one from their runs, part 5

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

/-- The electron line of the word `ABCDABCD` with the external vertex in line 0. -/
def line0554 : List Point := [.ph 0, .probe, .ph 1, .ph 2, .ph 3, .ph 0, .ph 1, .ph 2, .ph 3]
/-- The run of `ABCDABCD` with the external vertex in line 0 gives its term. -/
theorem term0554 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host8.num line0554 ++ run0554.par_0.ls)) :
      HostLabels) * labelValue d run0554.r_13 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 8) (hostDots 8) d
        (bare 2 [0, 1, 2, 3, 0, 1, 2, 3] 1) :=
  term_of_host_run (M := Host8.products) (v := line0554) (P := run0554.par_0) (T := run0554.table)
    (ps := run0554.parts) (i := 8) (j := 9) (e := 13) (FY := run0554.FY) (FX := run0554.FX)
    (qs := run0554.labels) Host8.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0554.gram_ok
    (by decide +kernel) (by decide +kernel) run0554.reg_zero run0554.tested (by decide +kernel)
    run0554.entry_8 run0554.entry_9 run0554.entry_13 run0554.clean_8 run0554.clean_9
    run0554.labels_tested run0554.labels_ok d

/-- The electron line of the word `ABCDABDC` with the external vertex in line 0. -/
def line0555 : List Point := [.ph 0, .probe, .ph 1, .ph 2, .ph 3, .ph 0, .ph 1, .ph 3, .ph 2]
/-- The run of `ABCDABDC` with the external vertex in line 0 gives its term. -/
theorem term0555 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host9.num line0555 ++ run0555.par_0.ls)) :
      HostLabels) * labelValue d run0555.r_15 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 9) (hostDots 9) d
        (bare 2 [0, 1, 2, 3, 0, 1, 3, 2] 1) :=
  term_of_host_run (M := Host9.products) (v := line0555) (P := run0555.par_0) (T := run0555.table)
    (ps := run0555.parts) (i := 10) (j := 11) (e := 15) (FY := run0555.FY) (FX := run0555.FX)
    (qs := run0555.labels) Host9.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0555.gram_ok
    (by decide +kernel) (by decide +kernel) run0555.reg_zero run0555.tested (by decide +kernel)
    run0555.entry_10 run0555.entry_11 run0555.entry_15 run0555.clean_10 run0555.clean_11
    run0555.labels_tested run0555.labels_ok d

/-- The electron line of the word `ABCDACBD` with the external vertex in line 0. -/
def line0557 : List Point := [.ph 0, .probe, .ph 1, .ph 2, .ph 3, .ph 0, .ph 2, .ph 1, .ph 3]
/-- The run of `ABCDACBD` with the external vertex in line 0 gives its term. -/
theorem term0557 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host10.num line0557 ++ run0557.par_0.ls)) :
      HostLabels) * labelValue d run0557.r_13 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 10) (hostDots 10) d
        (bare 2 [0, 1, 2, 3, 0, 2, 1, 3] 1) :=
  term_of_host_run (M := Host10.products) (v := line0557) (P := run0557.par_0) (T := run0557.table)
    (ps := run0557.parts) (i := 8) (j := 9) (e := 13) (FY := run0557.FY) (FX := run0557.FX)
    (qs := run0557.labels) Host10.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0557.gram_ok
    (by decide +kernel) (by decide +kernel) run0557.reg_zero run0557.tested (by decide +kernel)
    run0557.entry_8 run0557.entry_9 run0557.entry_13 run0557.clean_8 run0557.clean_9
    run0557.labels_tested run0557.labels_ok d

/-- The electron line of the word `ABCDADBC` with the external vertex in line 0. -/
def line0558 : List Point := [.ph 0, .probe, .ph 1, .ph 2, .ph 3, .ph 0, .ph 3, .ph 1, .ph 2]
/-- The run of `ABCDADBC` with the external vertex in line 0 gives its term. -/
theorem term0558 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host11.num line0558 ++ run0558.par_0.ls)) :
      HostLabels) * labelValue d run0558.r_13 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 11) (hostDots 11) d
        (bare 2 [0, 1, 2, 3, 0, 3, 1, 2] 1) :=
  term_of_host_run (M := Host11.products) (v := line0558) (P := run0558.par_0) (T := run0558.table)
    (ps := run0558.parts) (i := 7) (j := 8) (e := 13) (FY := run0558.FY) (FX := run0558.FX)
    (qs := run0558.labels) Host11.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0558.gram_ok
    (by decide +kernel) (by decide +kernel) run0558.reg_zero run0558.tested (by decide +kernel)
    run0558.entry_7 run0558.entry_8 run0558.entry_13 run0558.clean_7 run0558.clean_8
    run0558.labels_tested run0558.labels_ok d

/-- The electron line of the word `CBDDCAAB` with the external vertex in line 0. -/
def line0559 : List Point := [.ph 2, .probe, .ph 1, .ph 3, .ph 3, .ph 2, .ph 0, .ph 0, .ph 1]
/-- The run of `CBDDCAAB` with the external vertex in line 0 gives its term. -/
theorem term0559 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host2.num line0559 ++ run0559.par_0.ls)) :
      HostLabels) * labelValue d run0559.r_4 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 2) (hostDots 2) d
        (bare 2 [2, 1, 3, 3, 2, 0, 0, 1] 1) :=
  term_of_host_run (M := Host2.products) (v := line0559) (P := run0559.par_0) (T := run0559.table)
    (ps := run0559.parts) (i := 1) (j := 2) (e := 4) (FY := run0559.FY) (FX := run0559.FX)
    (qs := run0559.labels) Host2.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0559.gram_ok
    (by decide +kernel) (by decide +kernel) run0559.reg_zero run0559.tested (by decide +kernel)
    run0559.entry_1 run0559.entry_2 run0559.entry_4 run0559.clean_1 run0559.clean_2
    run0559.labels_tested run0559.labels_ok d

/-- The electron line of the word `ABCDACDB` with the external vertex in line 0. -/
def line0560 : List Point := [.ph 0, .probe, .ph 1, .ph 2, .ph 3, .ph 0, .ph 2, .ph 3, .ph 1]
/-- The run of `ABCDACDB` with the external vertex in line 0 gives its term. -/
theorem term0560 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host12.num line0560 ++ run0560.par_0.ls)) :
      HostLabels) * labelValue d run0560.r_9 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 12) (hostDots 12) d
        (bare 2 [0, 1, 2, 3, 0, 2, 3, 1] 1) :=
  term_of_host_run (M := Host12.products) (v := line0560) (P := run0560.par_0) (T := run0560.table)
    (ps := run0560.parts) (i := 4) (j := 5) (e := 9) (FY := run0560.FY) (FX := run0560.FX)
    (qs := run0560.labels) Host12.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0560.gram_ok
    (by decide +kernel) (by decide +kernel) run0560.reg_zero run0560.tested (by decide +kernel)
    run0560.entry_4 run0560.entry_5 run0560.entry_9 run0560.clean_4 run0560.clean_5
    run0560.labels_tested run0560.labels_ok d

/-- The electron line of the word `ABCDADCB` with the external vertex in line 0. -/
def line0561 : List Point := [.ph 0, .probe, .ph 1, .ph 2, .ph 3, .ph 0, .ph 3, .ph 2, .ph 1]
/-- The run of `ABCDADCB` with the external vertex in line 0 gives its term. -/
theorem term0561 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host13.num line0561 ++ run0561.par_0.ls)) :
      HostLabels) * labelValue d run0561.r_8 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 13) (hostDots 13) d
        (bare 2 [0, 1, 2, 3, 0, 3, 2, 1] 1) :=
  term_of_host_run (M := Host13.products) (v := line0561) (P := run0561.par_0) (T := run0561.table)
    (ps := run0561.parts) (i := 3) (j := 4) (e := 8) (FY := run0561.FY) (FX := run0561.FX)
    (qs := run0561.labels) Host13.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0561.gram_ok
    (by decide +kernel) (by decide +kernel) run0561.reg_zero run0561.tested (by decide +kernel)
    run0561.entry_3 run0561.entry_4 run0561.entry_8 run0561.clean_3 run0561.clean_4
    run0561.labels_tested run0561.labels_ok d

/-- The electron line of the word `ACBBDADC` with the external vertex in line 6. -/
def line0611 : List Point := [.ph 0, .ph 2, .ph 1, .ph 1, .ph 3, .ph 0, .ph 3, .probe, .ph 2]
/-- The run of `ACBBDADC` with the external vertex in line 6 gives its term. -/
theorem term0611 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host14.num line0611 ++ run0611.par_0.ls)) :
      HostLabels) * labelValue d run0611.r_4 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 14) (hostDots 14) d
        (bare 2 [0, 2, 1, 1, 3, 0, 3, 2] 7) :=
  term_of_host_run (M := Host14.products) (v := line0611) (P := run0611.par_0) (T := run0611.table)
    (ps := run0611.parts) (i := 1) (j := 2) (e := 4) (FY := run0611.FY) (FX := run0611.FX)
    (qs := run0611.labels) Host14.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0611.gram_ok
    (by decide +kernel) (by decide +kernel) run0611.reg_zero run0611.tested (by decide +kernel)
    run0611.entry_1 run0611.entry_2 run0611.entry_4 run0611.clean_1 run0611.clean_2
    run0611.labels_tested run0611.labels_ok d

/-- The electron line of the word `ABCDCADB` with the external vertex in line 6. -/
def line0614 : List Point := [.ph 0, .ph 1, .ph 2, .ph 3, .ph 2, .ph 0, .ph 3, .probe, .ph 1]
/-- The run of `ABCDCADB` with the external vertex in line 6 gives its term. -/
theorem term0614 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host16.num line0614 ++ run0614.par_0.ls)) :
      HostLabels) * labelValue d run0614.r_9 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 16) (hostDots 16) d
        (bare 2 [0, 1, 2, 3, 2, 0, 3, 1] 7) :=
  term_of_host_run (M := Host16.products) (v := line0614) (P := run0614.par_0) (T := run0614.table)
    (ps := run0614.parts) (i := 5) (j := 6) (e := 9) (FY := run0614.FY) (FX := run0614.FX)
    (qs := run0614.labels) Host16.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0614.gram_ok
    (by decide +kernel) (by decide +kernel) run0614.reg_zero run0614.tested (by decide +kernel)
    run0614.entry_5 run0614.entry_6 run0614.entry_9 run0614.clean_5 run0614.clean_6
    run0614.labels_tested run0614.labels_ok d

/-- The electron line of the word `ABCDDACB` with the external vertex in line 6. -/
def line0617 : List Point := [.ph 0, .ph 1, .ph 2, .ph 3, .ph 3, .ph 0, .ph 2, .probe, .ph 1]
/-- The run of `ABCDDACB` with the external vertex in line 6 gives its term. -/
theorem term0617 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host13.num line0617 ++ run0617.par_0.ls)) :
      HostLabels) * labelValue d run0617.r_4 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 13) (hostDots 13) d
        (bare 2 [0, 1, 2, 3, 3, 0, 2, 1] 7) :=
  term_of_host_run (M := Host13.products) (v := line0617) (P := run0617.par_0) (T := run0617.table)
    (ps := run0617.parts) (i := 1) (j := 2) (e := 4) (FY := run0617.FY) (FX := run0617.FX)
    (qs := run0617.labels) Host13.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0617.gram_ok
    (by decide +kernel) (by decide +kernel) run0617.reg_zero run0617.tested (by decide +kernel)
    run0617.entry_1 run0617.entry_2 run0617.entry_4 run0617.clean_1 run0617.clean_2
    run0617.labels_tested run0617.labels_ok d

end QED.FourLoop.GroupV.SetOne.Runs
