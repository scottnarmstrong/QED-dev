/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.TraceLabels.HostData
public import QED.FourLoop.GroupV.TraceLabels.HostRunTerm
public import QED.FourLoop.GroupV.SetTwo.Runs.Run0525
public import QED.FourLoop.GroupV.SetTwo.Runs.Run0533
public import QED.FourLoop.GroupV.SetTwo.Runs.Run0535
public import QED.FourLoop.GroupV.SetTwo.Runs.Run0536
public import QED.FourLoop.GroupV.SetTwo.Runs.Run0537
public import QED.FourLoop.GroupV.SetTwo.Runs.Run0540
public import QED.FourLoop.GroupV.SetTwo.Runs.Run0543
public import QED.FourLoop.GroupV.SetTwo.Runs.Run0548
public import QED.FourLoop.GroupV.SetTwo.Runs.Run0571
public import QED.FourLoop.GroupV.SetTwo.Runs.Run0579

/-!
# Terms of set two from their runs, part 4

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

/-- The electron line of the word `ABCADDBC` with the external vertex in line 1. -/
def line0525 : List Point := [.ph 0, .ph 1, .probe, .ph 2, .ph 0, .ph 3, .ph 3, .ph 1, .ph 2]
/-- The run of `ABCADDBC` with the external vertex in line 1 gives its term. -/
theorem term0525 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host5.num line0525 ++ run0525.par_0.ls)) :
      HostLabels) * labelValue d run0525.r_6 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 5) (hostDots 5) d
        (bare 2 [0, 1, 2, 0, 3, 3, 1, 2] 2) :=
  term_of_host_run (M := Host5.products) (v := line0525) (P := run0525.par_0) (T := run0525.table)
    (ps := run0525.parts) (i := 3) (j := 4) (e := 6) (FY := run0525.FY) (FX := run0525.FX)
    (qs := run0525.labels) Host5.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0525.gram_ok
    (by decide +kernel) (by decide +kernel) run0525.reg_zero run0525.tested (by decide +kernel)
    run0525.entry_3 run0525.entry_4 run0525.entry_6 run0525.clean_3 run0525.clean_4
    run0525.labels_tested run0525.labels_ok d

/-- The electron line of the word `ABCDADBC` with the external vertex in line 5. -/
def line0533 : List Point := [.ph 0, .ph 1, .ph 2, .ph 3, .ph 0, .ph 3, .probe, .ph 1, .ph 2]
/-- The run of `ABCDADBC` with the external vertex in line 5 gives its term. -/
theorem term0533 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host11.num line0533 ++ run0533.par_0.ls)) :
      HostLabels) * labelValue d run0533.r_15 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 11) (hostDots 11) d
        (bare 2 [0, 1, 2, 3, 0, 3, 1, 2] 6) :=
  term_of_host_run (M := Host11.products) (v := line0533) (P := run0533.par_0) (T := run0533.table)
    (ps := run0533.parts) (i := 8) (j := 9) (e := 15) (FY := run0533.FY) (FX := run0533.FX)
    (qs := run0533.labels) Host11.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0533.gram_ok
    (by decide +kernel) (by decide +kernel) run0533.reg_zero run0533.tested (by decide +kernel)
    run0533.entry_8 run0533.entry_9 run0533.entry_15 run0533.clean_8 run0533.clean_9
    run0533.labels_tested run0533.labels_ok d

/-- The electron line of the word `DBCDCAAB` with the external vertex in line 1. -/
def line0535 : List Point := [.ph 3, .ph 1, .probe, .ph 2, .ph 3, .ph 2, .ph 0, .ph 0, .ph 1]
/-- The run of `DBCDCAAB` with the external vertex in line 1 gives its term. -/
theorem term0535 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host3.num line0535 ++ run0535.par_0.ls)) :
      HostLabels) * labelValue d run0535.r_4 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 3) (hostDots 3) d
        (bare 2 [3, 1, 2, 3, 2, 0, 0, 1] 2) :=
  term_of_host_run (M := Host3.products) (v := line0535) (P := run0535.par_0) (T := run0535.table)
    (ps := run0535.parts) (i := 1) (j := 2) (e := 4) (FY := run0535.FY) (FX := run0535.FX)
    (qs := run0535.labels) Host3.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0535.gram_ok
    (by decide +kernel) (by decide +kernel) run0535.reg_zero run0535.tested (by decide +kernel)
    run0535.entry_1 run0535.entry_2 run0535.entry_4 run0535.clean_1 run0535.clean_2
    run0535.labels_tested run0535.labels_ok d

/-- The electron line of the word `ABCADCDB` with the external vertex in line 1. -/
def line0536 : List Point := [.ph 0, .ph 1, .probe, .ph 2, .ph 0, .ph 3, .ph 2, .ph 3, .ph 1]
/-- The run of `ABCADCDB` with the external vertex in line 1 gives its term. -/
theorem term0536 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host7.num line0536 ++ run0536.par_0.ls)) :
      HostLabels) * labelValue d run0536.r_11 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 7) (hostDots 7) d
        (bare 2 [0, 1, 2, 0, 3, 2, 3, 1] 2) :=
  term_of_host_run (M := Host7.products) (v := line0536) (P := run0536.par_0) (T := run0536.table)
    (ps := run0536.parts) (i := 5) (j := 6) (e := 11) (FY := run0536.FY) (FX := run0536.FX)
    (qs := run0536.labels) Host7.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0536.gram_ok
    (by decide +kernel) (by decide +kernel) run0536.reg_zero run0536.tested (by decide +kernel)
    run0536.entry_5 run0536.entry_6 run0536.entry_11 run0536.clean_5 run0536.clean_6
    run0536.labels_tested run0536.labels_ok d

/-- The electron line of the word `ABCADDCB` with the external vertex in line 1. -/
def line0537 : List Point := [.ph 0, .ph 1, .probe, .ph 2, .ph 0, .ph 3, .ph 3, .ph 2, .ph 1]
/-- The run of `ABCADDCB` with the external vertex in line 1 gives its term. -/
theorem term0537 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host7.num line0537 ++ run0537.par_0.ls)) :
      HostLabels) * labelValue d run0537.r_6 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 7) (hostDots 7) d
        (bare 2 [0, 1, 2, 0, 3, 3, 2, 1] 2) :=
  term_of_host_run (M := Host7.products) (v := line0537) (P := run0537.par_0) (T := run0537.table)
    (ps := run0537.parts) (i := 3) (j := 4) (e := 6) (FY := run0537.FY) (FX := run0537.FX)
    (qs := run0537.labels) Host7.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0537.gram_ok
    (by decide +kernel) (by decide +kernel) run0537.reg_zero run0537.tested (by decide +kernel)
    run0537.entry_3 run0537.entry_4 run0537.entry_6 run0537.clean_3 run0537.clean_4
    run0537.labels_tested run0537.labels_ok d

/-- The electron line of the word `CBDDCAAB` with the external vertex in line 5. -/
def line0540 : List Point := [.ph 2, .ph 1, .ph 3, .ph 3, .ph 2, .ph 0, .probe, .ph 0, .ph 1]
/-- The run of `CBDDCAAB` with the external vertex in line 5 gives its term. -/
theorem term0540 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host2.num line0540 ++ run0540.par_0.ls)) :
      HostLabels) * labelValue d run0540.r_4 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 2) (hostDots 2) d
        (bare 2 [2, 1, 3, 3, 2, 0, 0, 1] 6) :=
  term_of_host_run (M := Host2.products) (v := line0540) (P := run0540.par_0) (T := run0540.table)
    (ps := run0540.parts) (i := 1) (j := 2) (e := 4) (FY := run0540.FY) (FX := run0540.FX)
    (qs := run0540.labels) Host2.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0540.gram_ok
    (by decide +kernel) (by decide +kernel) run0540.reg_zero run0540.tested (by decide +kernel)
    run0540.entry_1 run0540.entry_2 run0540.entry_4 run0540.clean_1 run0540.clean_2
    run0540.labels_tested run0540.labels_ok d

/-- The electron line of the word `ABCDACDB` with the external vertex in line 5. -/
def line0543 : List Point := [.ph 0, .ph 1, .ph 2, .ph 3, .ph 0, .ph 2, .probe, .ph 3, .ph 1]
/-- The run of `ABCDACDB` with the external vertex in line 5 gives its term. -/
theorem term0543 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host12.num line0543 ++ run0543.par_0.ls)) :
      HostLabels) * labelValue d run0543.r_18 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 12) (hostDots 12) d
        (bare 2 [0, 1, 2, 3, 0, 2, 3, 1] 6) :=
  term_of_host_run (M := Host12.products) (v := line0543) (P := run0543.par_0) (T := run0543.table)
    (ps := run0543.parts) (i := 13) (j := 14) (e := 18) (FY := run0543.FY) (FX := run0543.FX)
    (qs := run0543.labels) Host12.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0543.gram_ok
    (by decide +kernel) (by decide +kernel) run0543.reg_zero run0543.tested (by decide +kernel)
    run0543.entry_13 run0543.entry_14 run0543.entry_18 run0543.clean_13 run0543.clean_14
    run0543.labels_tested run0543.labels_ok d

/-- The electron line of the word `ABCDADCB` with the external vertex in line 5. -/
def line0548 : List Point := [.ph 0, .ph 1, .ph 2, .ph 3, .ph 0, .ph 3, .probe, .ph 2, .ph 1]
/-- The run of `ABCDADCB` with the external vertex in line 5 gives its term. -/
theorem term0548 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host13.num line0548 ++ run0548.par_0.ls)) :
      HostLabels) * labelValue d run0548.r_14 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 13) (hostDots 13) d
        (bare 2 [0, 1, 2, 3, 0, 3, 2, 1] 6) :=
  term_of_host_run (M := Host13.products) (v := line0548) (P := run0548.par_0) (T := run0548.table)
    (ps := run0548.parts) (i := 8) (j := 9) (e := 14) (FY := run0548.FY) (FX := run0548.FX)
    (qs := run0548.labels) Host13.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0548.gram_ok
    (by decide +kernel) (by decide +kernel) run0548.reg_zero run0548.tested (by decide +kernel)
    run0548.entry_8 run0548.entry_9 run0548.entry_14 run0548.clean_8 run0548.clean_9
    run0548.labels_tested run0548.labels_ok d

/-- The electron line of the word `BAACBDDC` with the external vertex in line 1. -/
def line0571 : List Point := [.ph 1, .ph 0, .probe, .ph 0, .ph 2, .ph 1, .ph 3, .ph 3, .ph 2]
/-- The run of `BAACBDDC` with the external vertex in line 1 gives its term. -/
theorem term0571 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host0.num line0571 ++ run0571.par_0.ls)) :
      HostLabels) * labelValue d run0571.r_4 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 0) (hostDots 0) d
        (bare 2 [1, 0, 0, 2, 1, 3, 3, 2] 2) :=
  term_of_host_run (M := Host0.products) (v := line0571) (P := run0571.par_0) (T := run0571.table)
    (ps := run0571.parts) (i := 1) (j := 2) (e := 4) (FY := run0571.FY) (FX := run0571.FX)
    (qs := run0571.labels) Host0.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0571.gram_ok
    (by decide +kernel) (by decide +kernel) run0571.reg_zero run0571.tested (by decide +kernel)
    run0571.entry_1 run0571.entry_2 run0571.entry_4 run0571.clean_1 run0571.clean_2
    run0571.labels_tested run0571.labels_ok d

/-- The electron line of the word `CDBDCAAB` with the external vertex in line 1. -/
def line0579 : List Point := [.ph 2, .ph 3, .probe, .ph 1, .ph 3, .ph 2, .ph 0, .ph 0, .ph 1]
/-- The run of `CDBDCAAB` with the external vertex in line 1 gives its term. -/
theorem term0579 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host2.num line0579 ++ run0579.par_0.ls)) :
      HostLabels) * labelValue d run0579.r_6 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 2) (hostDots 2) d
        (bare 2 [2, 3, 1, 3, 2, 0, 0, 1] 2) :=
  term_of_host_run (M := Host2.products) (v := line0579) (P := run0579.par_0) (T := run0579.table)
    (ps := run0579.parts) (i := 3) (j := 4) (e := 6) (FY := run0579.FY) (FX := run0579.FX)
    (qs := run0579.labels) Host2.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0579.gram_ok
    (by decide +kernel) (by decide +kernel) run0579.reg_zero run0579.tested (by decide +kernel)
    run0579.entry_3 run0579.entry_4 run0579.entry_6 run0579.clean_3 run0579.clean_4
    run0579.labels_tested run0579.labels_ok d

end QED.FourLoop.GroupV.SetTwo.Runs
