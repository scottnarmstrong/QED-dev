/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.TraceLabels.HostData
public import QED.FourLoop.GroupV.TraceLabels.HostRunTerm
public import QED.FourLoop.GroupV.SetTwo.Runs.Run0471
public import QED.FourLoop.GroupV.SetTwo.Runs.Run0474
public import QED.FourLoop.GroupV.SetTwo.Runs.Run0477
public import QED.FourLoop.GroupV.SetTwo.Runs.Run0482
public import QED.FourLoop.GroupV.SetTwo.Runs.Run0505
public import QED.FourLoop.GroupV.SetTwo.Runs.Run0507
public import QED.FourLoop.GroupV.SetTwo.Runs.Run0513
public import QED.FourLoop.GroupV.SetTwo.Runs.Run0514
public import QED.FourLoop.GroupV.SetTwo.Runs.Run0515
public import QED.FourLoop.GroupV.SetTwo.Runs.Run0524

/-!
# Terms of set two from their runs, part 3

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

/-- The electron line of the word `ABACDDCB` with the external vertex in line 1. -/
def line0471 : List Point := [.ph 0, .ph 1, .probe, .ph 0, .ph 2, .ph 3, .ph 3, .ph 2, .ph 1]
/-- The run of `ABACDDCB` with the external vertex in line 1 gives its term. -/
theorem term0471 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host1.num line0471 ++ run0471.par_0.ls)) :
      HostLabels) * labelValue d run0471.r_4 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 1) (hostDots 1) d
        (bare 2 [0, 1, 0, 2, 3, 3, 2, 1] 2) :=
  term_of_host_run (M := Host1.products) (v := line0471) (P := run0471.par_0) (T := run0471.table)
    (ps := run0471.parts) (i := 1) (j := 2) (e := 4) (FY := run0471.FY) (FX := run0471.FX)
    (qs := run0471.labels) Host1.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0471.gram_ok
    (by decide +kernel) (by decide +kernel) run0471.reg_zero run0471.tested (by decide +kernel)
    run0471.entry_1 run0471.entry_2 run0471.entry_4 run0471.clean_1 run0471.clean_2
    run0471.labels_tested run0471.labels_ok d

/-- The electron line of the word `DBCDCAAB` with the external vertex in line 5. -/
def line0474 : List Point := [.ph 3, .ph 1, .ph 2, .ph 3, .ph 2, .ph 0, .probe, .ph 0, .ph 1]
/-- The run of `DBCDCAAB` with the external vertex in line 5 gives its term. -/
theorem term0474 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host3.num line0474 ++ run0474.par_0.ls)) :
      HostLabels) * labelValue d run0474.r_6 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 3) (hostDots 3) d
        (bare 2 [3, 1, 2, 3, 2, 0, 0, 1] 6) :=
  term_of_host_run (M := Host3.products) (v := line0474) (P := run0474.par_0) (T := run0474.table)
    (ps := run0474.parts) (i := 3) (j := 4) (e := 6) (FY := run0474.FY) (FX := run0474.FX)
    (qs := run0474.labels) Host3.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0474.gram_ok
    (by decide +kernel) (by decide +kernel) run0474.reg_zero run0474.tested (by decide +kernel)
    run0474.entry_3 run0474.entry_4 run0474.entry_6 run0474.clean_3 run0474.clean_4
    run0474.labels_tested run0474.labels_ok d

/-- The electron line of the word `ABCADCDB` with the external vertex in line 5. -/
def line0477 : List Point := [.ph 0, .ph 1, .ph 2, .ph 0, .ph 3, .ph 2, .probe, .ph 3, .ph 1]
/-- The run of `ABCADCDB` with the external vertex in line 5 gives its term. -/
theorem term0477 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host7.num line0477 ++ run0477.par_0.ls)) :
      HostLabels) * labelValue d run0477.r_15 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 7) (hostDots 7) d
        (bare 2 [0, 1, 2, 0, 3, 2, 3, 1] 6) :=
  term_of_host_run (M := Host7.products) (v := line0477) (P := run0477.par_0) (T := run0477.table)
    (ps := run0477.parts) (i := 9) (j := 10) (e := 15) (FY := run0477.FY) (FX := run0477.FX)
    (qs := run0477.labels) Host7.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0477.gram_ok
    (by decide +kernel) (by decide +kernel) run0477.reg_zero run0477.tested (by decide +kernel)
    run0477.entry_9 run0477.entry_10 run0477.entry_15 run0477.clean_9 run0477.clean_10
    run0477.labels_tested run0477.labels_ok d

/-- The electron line of the word `ABCADDCB` with the external vertex in line 5. -/
def line0482 : List Point := [.ph 0, .ph 1, .ph 2, .ph 0, .ph 3, .ph 3, .probe, .ph 2, .ph 1]
/-- The run of `ABCADDCB` with the external vertex in line 5 gives its term. -/
theorem term0482 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host7.num line0482 ++ run0482.par_0.ls)) :
      HostLabels) * labelValue d run0482.r_6 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 7) (hostDots 7) d
        (bare 2 [0, 1, 2, 0, 3, 3, 2, 1] 6) :=
  term_of_host_run (M := Host7.products) (v := line0482) (P := run0482.par_0) (T := run0482.table)
    (ps := run0482.parts) (i := 3) (j := 4) (e := 6) (FY := run0482.FY) (FX := run0482.FX)
    (qs := run0482.labels) Host7.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0482.gram_ok
    (by decide +kernel) (by decide +kernel) run0482.reg_zero run0482.tested (by decide +kernel)
    run0482.entry_3 run0482.entry_4 run0482.entry_6 run0482.clean_3 run0482.clean_4
    run0482.labels_tested run0482.labels_ok d

/-- The electron line of the word `CDBDCAAB` with the external vertex in line 5. -/
def line0505 : List Point := [.ph 2, .ph 3, .ph 1, .ph 3, .ph 2, .ph 0, .probe, .ph 0, .ph 1]
/-- The run of `CDBDCAAB` with the external vertex in line 5 gives its term. -/
theorem term0505 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host2.num line0505 ++ run0505.par_0.ls)) :
      HostLabels) * labelValue d run0505.r_6 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 2) (hostDots 2) d
        (bare 2 [2, 3, 1, 3, 2, 0, 0, 1] 6) :=
  term_of_host_run (M := Host2.products) (v := line0505) (P := run0505.par_0) (T := run0505.table)
    (ps := run0505.parts) (i := 3) (j := 4) (e := 6) (FY := run0505.FY) (FX := run0505.FX)
    (qs := run0505.labels) Host2.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0505.gram_ok
    (by decide +kernel) (by decide +kernel) run0505.reg_zero run0505.tested (by decide +kernel)
    run0505.entry_3 run0505.entry_4 run0505.entry_6 run0505.clean_3 run0505.clean_4
    run0505.labels_tested run0505.labels_ok d

/-- The electron line of the word `DCBDCAAB` with the external vertex in line 1. -/
def line0507 : List Point := [.ph 3, .ph 2, .probe, .ph 1, .ph 3, .ph 2, .ph 0, .ph 0, .ph 1]
/-- The run of `DCBDCAAB` with the external vertex in line 1 gives its term. -/
theorem term0507 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host1.num line0507 ++ run0507.par_0.ls)) :
      HostLabels) * labelValue d run0507.r_6 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 1) (hostDots 1) d
        (bare 2 [3, 2, 1, 3, 2, 0, 0, 1] 2) :=
  term_of_host_run (M := Host1.products) (v := line0507) (P := run0507.par_0) (T := run0507.table)
    (ps := run0507.parts) (i := 3) (j := 4) (e := 6) (FY := run0507.FY) (FX := run0507.FX)
    (qs := run0507.labels) Host1.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0507.gram_ok
    (by decide +kernel) (by decide +kernel) run0507.reg_zero run0507.tested (by decide +kernel)
    run0507.entry_3 run0507.entry_4 run0507.entry_6 run0507.clean_3 run0507.clean_4
    run0507.labels_tested run0507.labels_ok d

/-- The electron line of the word `ABCDABDC` with the external vertex in line 5. -/
def line0513 : List Point := [.ph 0, .ph 1, .ph 2, .ph 3, .ph 0, .ph 1, .probe, .ph 3, .ph 2]
/-- The run of `ABCDABDC` with the external vertex in line 5 gives its term. -/
theorem term0513 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host9.num line0513 ++ run0513.par_0.ls)) :
      HostLabels) * labelValue d run0513.r_17 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 9) (hostDots 9) d
        (bare 2 [0, 1, 2, 3, 0, 1, 3, 2] 6) :=
  term_of_host_run (M := Host9.products) (v := line0513) (P := run0513.par_0) (T := run0513.table)
    (ps := run0513.parts) (i := 11) (j := 12) (e := 17) (FY := run0513.FY) (FX := run0513.FX)
    (qs := run0513.labels) Host9.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0513.gram_ok
    (by decide +kernel) (by decide +kernel) run0513.reg_zero run0513.tested (by decide +kernel)
    run0513.entry_11 run0513.entry_12 run0513.entry_17 run0513.clean_11 run0513.clean_12
    run0513.labels_tested run0513.labels_ok d

/-- The electron line of the word `ABCADBCD` with the external vertex in line 1. -/
def line0514 : List Point := [.ph 0, .ph 1, .probe, .ph 2, .ph 0, .ph 3, .ph 1, .ph 2, .ph 3]
/-- The run of `ABCADBCD` with the external vertex in line 1 gives its term. -/
theorem term0514 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host4.num line0514 ++ run0514.par_0.ls)) :
      HostLabels) * labelValue d run0514.r_18 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 4) (hostDots 4) d
        (bare 2 [0, 1, 2, 0, 3, 1, 2, 3] 2) :=
  term_of_host_run (M := Host4.products) (v := line0514) (P := run0514.par_0) (T := run0514.table)
    (ps := run0514.parts) (i := 11) (j := 12) (e := 18) (FY := run0514.FY) (FX := run0514.FX)
    (qs := run0514.labels) Host4.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0514.gram_ok
    (by decide +kernel) (by decide +kernel) run0514.reg_zero run0514.tested (by decide +kernel)
    run0514.entry_11 run0514.entry_12 run0514.entry_18 run0514.clean_11 run0514.clean_12
    run0514.labels_tested run0514.labels_ok d

/-- The electron line of the word `ABCADBDC` with the external vertex in line 1. -/
def line0515 : List Point := [.ph 0, .ph 1, .probe, .ph 2, .ph 0, .ph 3, .ph 1, .ph 3, .ph 2]
/-- The run of `ABCADBDC` with the external vertex in line 1 gives its term. -/
theorem term0515 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host5.num line0515 ++ run0515.par_0.ls)) :
      HostLabels) * labelValue d run0515.r_14 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 5) (hostDots 5) d
        (bare 2 [0, 1, 2, 0, 3, 1, 3, 2] 2) :=
  term_of_host_run (M := Host5.products) (v := line0515) (P := run0515.par_0) (T := run0515.table)
    (ps := run0515.parts) (i := 8) (j := 9) (e := 14) (FY := run0515.FY) (FX := run0515.FX)
    (qs := run0515.labels) Host5.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0515.gram_ok
    (by decide +kernel) (by decide +kernel) run0515.reg_zero run0515.tested (by decide +kernel)
    run0515.entry_8 run0515.entry_9 run0515.entry_14 run0515.clean_8 run0515.clean_9
    run0515.labels_tested run0515.labels_ok d

/-- The electron line of the word `ABCADCBD` with the external vertex in line 1. -/
def line0524 : List Point := [.ph 0, .ph 1, .probe, .ph 2, .ph 0, .ph 3, .ph 2, .ph 1, .ph 3]
/-- The run of `ABCADCBD` with the external vertex in line 1 gives its term. -/
theorem term0524 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host6.num line0524 ++ run0524.par_0.ls)) :
      HostLabels) * labelValue d run0524.r_19 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 6) (hostDots 6) d
        (bare 2 [0, 1, 2, 0, 3, 2, 1, 3] 2) :=
  term_of_host_run (M := Host6.products) (v := line0524) (P := run0524.par_0) (T := run0524.table)
    (ps := run0524.parts) (i := 14) (j := 15) (e := 19) (FY := run0524.FY) (FX := run0524.FX)
    (qs := run0524.labels) Host6.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0524.gram_ok
    (by decide +kernel) (by decide +kernel) run0524.reg_zero run0524.tested (by decide +kernel)
    run0524.entry_14 run0524.entry_15 run0524.entry_19 run0524.clean_14 run0524.clean_15
    run0524.labels_tested run0524.labels_ok d

end QED.FourLoop.GroupV.SetTwo.Runs
