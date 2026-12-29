/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.TraceLabels.HostData
public import QED.FourLoop.GroupV.TraceLabels.HostRunTerm
public import QED.FourLoop.GroupV.SetOne.Runs.Run0378
public import QED.FourLoop.GroupV.SetOne.Runs.Run0382
public import QED.FourLoop.GroupV.SetOne.Runs.Run0386
public import QED.FourLoop.GroupV.SetOne.Runs.Run0391
public import QED.FourLoop.GroupV.SetOne.Runs.Run0395
public import QED.FourLoop.GroupV.SetOne.Runs.Run0413
public import QED.FourLoop.GroupV.SetOne.Runs.Run0416
public import QED.FourLoop.GroupV.SetOne.Runs.Run0419
public import QED.FourLoop.GroupV.SetOne.Runs.Run0424
public import QED.FourLoop.GroupV.SetOne.Runs.Run0425

/-!
# Terms of set one from their runs, part 1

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

/-- The electron line of the word `ABACBDDC` with the external vertex in line 6. -/
def line0378 : List Point := [.ph 0, .ph 1, .ph 0, .ph 2, .ph 1, .ph 3, .ph 3, .probe, .ph 2]
/-- The run of `ABACBDDC` with the external vertex in line 6 gives its term. -/
theorem term0378 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host0.num line0378 ++ run0378.par_0.ls)) :
      HostLabels) * labelValue d run0378.r_4 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 0) (hostDots 0) d
        (bare 2 [0, 1, 0, 2, 1, 3, 3, 2] 7) :=
  term_of_host_run (M := Host0.products) (v := line0378) (P := run0378.par_0) (T := run0378.table)
    (ps := run0378.parts) (i := 1) (j := 2) (e := 4) (FY := run0378.FY) (FX := run0378.FX)
    (qs := run0378.labels) Host0.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0378.gram_ok
    (by decide +kernel) (by decide +kernel) run0378.reg_zero run0378.tested (by decide +kernel)
    run0378.entry_1 run0378.entry_2 run0378.entry_4 run0378.clean_1 run0378.clean_2
    run0378.labels_tested run0378.labels_ok d

/-- The electron line of the word `ABACDBCD` with the external vertex in line 6. -/
def line0382 : List Point := [.ph 0, .ph 1, .ph 0, .ph 2, .ph 3, .ph 1, .ph 2, .probe, .ph 3]
/-- The run of `ABACDBCD` with the external vertex in line 6 gives its term. -/
theorem term0382 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host1.num line0382 ++ run0382.par_0.ls)) :
      HostLabels) * labelValue d run0382.r_8 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 1) (hostDots 1) d
        (bare 2 [0, 1, 0, 2, 3, 1, 2, 3] 7) :=
  term_of_host_run (M := Host1.products) (v := line0382) (P := run0382.par_0) (T := run0382.table)
    (ps := run0382.parts) (i := 3) (j := 4) (e := 8) (FY := run0382.FY) (FX := run0382.FX)
    (qs := run0382.labels) Host1.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0382.gram_ok
    (by decide +kernel) (by decide +kernel) run0382.reg_zero run0382.tested (by decide +kernel)
    run0382.entry_3 run0382.entry_4 run0382.entry_8 run0382.clean_3 run0382.clean_4
    run0382.labels_tested run0382.labels_ok d

/-- The electron line of the word `ABACDBDC` with the external vertex in line 6. -/
def line0386 : List Point := [.ph 0, .ph 1, .ph 0, .ph 2, .ph 3, .ph 1, .ph 3, .probe, .ph 2]
/-- The run of `ABACDBDC` with the external vertex in line 6 gives its term. -/
theorem term0386 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host2.num line0386 ++ run0386.par_0.ls)) :
      HostLabels) * labelValue d run0386.r_6 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 2) (hostDots 2) d
        (bare 2 [0, 1, 0, 2, 3, 1, 3, 2] 7) :=
  term_of_host_run (M := Host2.products) (v := line0386) (P := run0386.par_0) (T := run0386.table)
    (ps := run0386.parts) (i := 3) (j := 4) (e := 6) (FY := run0386.FY) (FX := run0386.FX)
    (qs := run0386.labels) Host2.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0386.gram_ok
    (by decide +kernel) (by decide +kernel) run0386.reg_zero run0386.tested (by decide +kernel)
    run0386.entry_3 run0386.entry_4 run0386.entry_6 run0386.clean_3 run0386.clean_4
    run0386.labels_tested run0386.labels_ok d

/-- The electron line of the word `ABACDCBD` with the external vertex in line 6. -/
def line0391 : List Point := [.ph 0, .ph 1, .ph 0, .ph 2, .ph 3, .ph 2, .ph 1, .probe, .ph 3]
/-- The run of `ABACDCBD` with the external vertex in line 6 gives its term. -/
theorem term0391 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host3.num line0391 ++ run0391.par_0.ls)) :
      HostLabels) * labelValue d run0391.r_6 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 3) (hostDots 3) d
        (bare 2 [0, 1, 0, 2, 3, 2, 1, 3] 7) :=
  term_of_host_run (M := Host3.products) (v := line0391) (P := run0391.par_0) (T := run0391.table)
    (ps := run0391.parts) (i := 3) (j := 4) (e := 6) (FY := run0391.FY) (FX := run0391.FX)
    (qs := run0391.labels) Host3.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0391.gram_ok
    (by decide +kernel) (by decide +kernel) run0391.reg_zero run0391.tested (by decide +kernel)
    run0391.entry_3 run0391.entry_4 run0391.entry_6 run0391.clean_3 run0391.clean_4
    run0391.labels_tested run0391.labels_ok d

/-- The electron line of the word `ABACDDBC` with the external vertex in line 6. -/
def line0395 : List Point := [.ph 0, .ph 1, .ph 0, .ph 2, .ph 3, .ph 3, .ph 1, .probe, .ph 2]
/-- The run of `ABACDDBC` with the external vertex in line 6 gives its term. -/
theorem term0395 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host2.num line0395 ++ run0395.par_0.ls)) :
      HostLabels) * labelValue d run0395.r_4 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 2) (hostDots 2) d
        (bare 2 [0, 1, 0, 2, 3, 3, 1, 2] 7) :=
  term_of_host_run (M := Host2.products) (v := line0395) (P := run0395.par_0) (T := run0395.table)
    (ps := run0395.parts) (i := 1) (j := 2) (e := 4) (FY := run0395.FY) (FX := run0395.FX)
    (qs := run0395.labels) Host2.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0395.gram_ok
    (by decide +kernel) (by decide +kernel) run0395.reg_zero run0395.tested (by decide +kernel)
    run0395.entry_1 run0395.entry_2 run0395.entry_4 run0395.clean_1 run0395.clean_2
    run0395.labels_tested run0395.labels_ok d

/-- The electron line of the word `ABACCDDB` with the external vertex in line 6. -/
def line0413 : List Point := [.ph 0, .ph 1, .ph 0, .ph 2, .ph 2, .ph 3, .ph 3, .probe, .ph 1]
/-- The run of `ABACCDDB` with the external vertex in line 6 gives its term. -/
theorem term0413 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host3.num line0413 ++ run0413.par_0.ls)) :
      HostLabels) * labelValue d run0413.r_4 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 3) (hostDots 3) d
        (bare 2 [0, 1, 0, 2, 2, 3, 3, 1] 7) :=
  term_of_host_run (M := Host3.products) (v := line0413) (P := run0413.par_0) (T := run0413.table)
    (ps := run0413.parts) (i := 1) (j := 2) (e := 4) (FY := run0413.FY) (FX := run0413.FX)
    (qs := run0413.labels) Host3.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0413.gram_ok
    (by decide +kernel) (by decide +kernel) run0413.reg_zero run0413.tested (by decide +kernel)
    run0413.entry_1 run0413.entry_2 run0413.entry_4 run0413.clean_1 run0413.clean_2
    run0413.labels_tested run0413.labels_ok d

/-- The electron line of the word `ABACDCDB` with the external vertex in line 6. -/
def line0416 : List Point := [.ph 0, .ph 1, .ph 0, .ph 2, .ph 3, .ph 2, .ph 3, .probe, .ph 1]
/-- The run of `ABACDCDB` with the external vertex in line 6 gives its term. -/
theorem term0416 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host3.num line0416 ++ run0416.par_0.ls)) :
      HostLabels) * labelValue d run0416.r_4 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 3) (hostDots 3) d
        (bare 2 [0, 1, 0, 2, 3, 2, 3, 1] 7) :=
  term_of_host_run (M := Host3.products) (v := line0416) (P := run0416.par_0) (T := run0416.table)
    (ps := run0416.parts) (i := 1) (j := 2) (e := 4) (FY := run0416.FY) (FX := run0416.FX)
    (qs := run0416.labels) Host3.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0416.gram_ok
    (by decide +kernel) (by decide +kernel) run0416.reg_zero run0416.tested (by decide +kernel)
    run0416.entry_1 run0416.entry_2 run0416.entry_4 run0416.clean_1 run0416.clean_2
    run0416.labels_tested run0416.labels_ok d

/-- The electron line of the word `ABACDDCB` with the external vertex in line 6. -/
def line0419 : List Point := [.ph 0, .ph 1, .ph 0, .ph 2, .ph 3, .ph 3, .ph 2, .probe, .ph 1]
/-- The run of `ABACDDCB` with the external vertex in line 6 gives its term. -/
theorem term0419 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host1.num line0419 ++ run0419.par_0.ls)) :
      HostLabels) * labelValue d run0419.r_4 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 1) (hostDots 1) d
        (bare 2 [0, 1, 0, 2, 3, 3, 2, 1] 7) :=
  term_of_host_run (M := Host1.products) (v := line0419) (P := run0419.par_0) (T := run0419.table)
    (ps := run0419.parts) (i := 1) (j := 2) (e := 4) (FY := run0419.FY) (FX := run0419.FX)
    (qs := run0419.labels) Host1.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0419.gram_ok
    (by decide +kernel) (by decide +kernel) run0419.reg_zero run0419.tested (by decide +kernel)
    run0419.entry_1 run0419.entry_2 run0419.entry_4 run0419.clean_1 run0419.clean_2
    run0419.labels_tested run0419.labels_ok d

/-- The electron line of the word `ABACBDCD` with the external vertex in line 0. -/
def line0424 : List Point := [.ph 0, .probe, .ph 1, .ph 0, .ph 2, .ph 1, .ph 3, .ph 2, .ph 3]
/-- The run of `ABACBDCD` with the external vertex in line 0 gives its term. -/
theorem term0424 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host0.num line0424 ++ run0424.par_0.ls)) :
      HostLabels) * labelValue d run0424.r_6 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 0) (hostDots 0) d
        (bare 2 [0, 1, 0, 2, 1, 3, 2, 3] 1) :=
  term_of_host_run (M := Host0.products) (v := line0424) (P := run0424.par_0) (T := run0424.table)
    (ps := run0424.parts) (i := 3) (j := 4) (e := 6) (FY := run0424.FY) (FX := run0424.FX)
    (qs := run0424.labels) Host0.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0424.gram_ok
    (by decide +kernel) (by decide +kernel) run0424.reg_zero run0424.tested (by decide +kernel)
    run0424.entry_3 run0424.entry_4 run0424.entry_6 run0424.clean_3 run0424.clean_4
    run0424.labels_tested run0424.labels_ok d

/-- The electron line of the word `ABACBDDC` with the external vertex in line 0. -/
def line0425 : List Point := [.ph 0, .probe, .ph 1, .ph 0, .ph 2, .ph 1, .ph 3, .ph 3, .ph 2]
/-- The run of `ABACBDDC` with the external vertex in line 0 gives its term. -/
theorem term0425 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host0.num line0425 ++ run0425.par_0.ls)) :
      HostLabels) * labelValue d run0425.r_4 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 0) (hostDots 0) d
        (bare 2 [0, 1, 0, 2, 1, 3, 3, 2] 1) :=
  term_of_host_run (M := Host0.products) (v := line0425) (P := run0425.par_0) (T := run0425.table)
    (ps := run0425.parts) (i := 1) (j := 2) (e := 4) (FY := run0425.FY) (FX := run0425.FX)
    (qs := run0425.labels) Host0.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0425.gram_ok
    (by decide +kernel) (by decide +kernel) run0425.reg_zero run0425.tested (by decide +kernel)
    run0425.entry_1 run0425.entry_2 run0425.entry_4 run0425.clean_1 run0425.clean_2
    run0425.labels_tested run0425.labels_ok d

end QED.FourLoop.GroupV.SetOne.Runs
