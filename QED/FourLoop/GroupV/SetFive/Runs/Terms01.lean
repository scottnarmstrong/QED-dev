/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.TraceLabels.HostData
public import QED.FourLoop.GroupV.TraceLabels.HostRunTerm
public import QED.FourLoop.GroupV.SetFive.Runs.Run0393
public import QED.FourLoop.GroupV.SetFive.Runs.Run0396
public import QED.FourLoop.GroupV.SetFive.Runs.Run0405
public import QED.FourLoop.GroupV.SetFive.Runs.Run0408
public import QED.FourLoop.GroupV.SetFive.Runs.Run0420
public import QED.FourLoop.GroupV.SetFive.Runs.Run0423
public import QED.FourLoop.GroupV.SetFive.Runs.Run0456
public import QED.FourLoop.GroupV.SetFive.Runs.Run0468
public import QED.FourLoop.GroupV.SetFive.Runs.Run0480
public import QED.FourLoop.GroupV.SetFive.Runs.Run0483

/-!
# Terms of set five from their runs, part 1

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

namespace QED.FourLoop.GroupV.SetFive.Runs

/-- The electron line of the word `ABACDBCD` with the external vertex in line 4. -/
def line0393 : List Point := [.ph 0, .ph 1, .ph 0, .ph 2, .ph 3, .probe, .ph 1, .ph 2, .ph 3]
/-- The run of `ABACDBCD` with the external vertex in line 4 gives its term. -/
theorem term0393 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host1.num line0393 ++ run0393.par_0.ls)) :
      HostLabels) * labelValue d run0393.r_17 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 1) (hostDots 1) d
        (bare 2 [0, 1, 0, 2, 3, 1, 2, 3] 5) :=
  term_of_host_run (M := Host1.products) (v := line0393) (P := run0393.par_0) (T := run0393.table)
    (ps := run0393.parts) (i := 9) (j := 10) (e := 17) (FY := run0393.FY) (FX := run0393.FX)
    (qs := run0393.labels) Host1.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0393.gram_ok
    (by decide +kernel) (by decide +kernel) run0393.reg_zero run0393.tested (by decide +kernel)
    run0393.entry_9 run0393.entry_10 run0393.entry_17 run0393.clean_9 run0393.clean_10
    run0393.labels_tested run0393.labels_ok d

/-- The electron line of the word `ABACDBDC` with the external vertex in line 4. -/
def line0396 : List Point := [.ph 0, .ph 1, .ph 0, .ph 2, .ph 3, .probe, .ph 1, .ph 3, .ph 2]
/-- The run of `ABACDBDC` with the external vertex in line 4 gives its term. -/
theorem term0396 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host2.num line0396 ++ run0396.par_0.ls)) :
      HostLabels) * labelValue d run0396.r_11 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 2) (hostDots 2) d
        (bare 2 [0, 1, 0, 2, 3, 1, 3, 2] 5) :=
  term_of_host_run (M := Host2.products) (v := line0396) (P := run0396.par_0) (T := run0396.table)
    (ps := run0396.parts) (i := 6) (j := 7) (e := 11) (FY := run0396.FY) (FX := run0396.FX)
    (qs := run0396.labels) Host2.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0396.gram_ok
    (by decide +kernel) (by decide +kernel) run0396.reg_zero run0396.tested (by decide +kernel)
    run0396.entry_6 run0396.entry_7 run0396.entry_11 run0396.clean_6 run0396.clean_7
    run0396.labels_tested run0396.labels_ok d

/-- The electron line of the word `ABACDCBD` with the external vertex in line 4. -/
def line0405 : List Point := [.ph 0, .ph 1, .ph 0, .ph 2, .ph 3, .probe, .ph 2, .ph 1, .ph 3]
/-- The run of `ABACDCBD` with the external vertex in line 4 gives its term. -/
theorem term0405 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host3.num line0405 ++ run0405.par_0.ls)) :
      HostLabels) * labelValue d run0405.r_14 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 3) (hostDots 3) d
        (bare 2 [0, 1, 0, 2, 3, 2, 1, 3] 5) :=
  term_of_host_run (M := Host3.products) (v := line0405) (P := run0405.par_0) (T := run0405.table)
    (ps := run0405.parts) (i := 10) (j := 11) (e := 14) (FY := run0405.FY) (FX := run0405.FX)
    (qs := run0405.labels) Host3.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0405.gram_ok
    (by decide +kernel) (by decide +kernel) run0405.reg_zero run0405.tested (by decide +kernel)
    run0405.entry_10 run0405.entry_11 run0405.entry_14 run0405.clean_10 run0405.clean_11
    run0405.labels_tested run0405.labels_ok d

/-- The electron line of the word `ABACDDBC` with the external vertex in line 4. -/
def line0408 : List Point := [.ph 0, .ph 1, .ph 0, .ph 2, .ph 3, .probe, .ph 3, .ph 1, .ph 2]
/-- The run of `ABACDDBC` with the external vertex in line 4 gives its term. -/
theorem term0408 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host2.num line0408 ++ run0408.par_0.ls)) :
      HostLabels) * labelValue d run0408.r_8 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 2) (hostDots 2) d
        (bare 2 [0, 1, 0, 2, 3, 3, 1, 2] 5) :=
  term_of_host_run (M := Host2.products) (v := line0408) (P := run0408.par_0) (T := run0408.table)
    (ps := run0408.parts) (i := 5) (j := 6) (e := 8) (FY := run0408.FY) (FX := run0408.FX)
    (qs := run0408.labels) Host2.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0408.gram_ok
    (by decide +kernel) (by decide +kernel) run0408.reg_zero run0408.tested (by decide +kernel)
    run0408.entry_5 run0408.entry_6 run0408.entry_8 run0408.clean_5 run0408.clean_6
    run0408.labels_tested run0408.labels_ok d

/-- The electron line of the word `ABACDCDB` with the external vertex in line 4. -/
def line0420 : List Point := [.ph 0, .ph 1, .ph 0, .ph 2, .ph 3, .probe, .ph 2, .ph 3, .ph 1]
/-- The run of `ABACDCDB` with the external vertex in line 4 gives its term. -/
theorem term0420 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host3.num line0420 ++ run0420.par_0.ls)) :
      HostLabels) * labelValue d run0420.r_8 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 3) (hostDots 3) d
        (bare 2 [0, 1, 0, 2, 3, 2, 3, 1] 5) :=
  term_of_host_run (M := Host3.products) (v := line0420) (P := run0420.par_0) (T := run0420.table)
    (ps := run0420.parts) (i := 5) (j := 6) (e := 8) (FY := run0420.FY) (FX := run0420.FX)
    (qs := run0420.labels) Host3.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0420.gram_ok
    (by decide +kernel) (by decide +kernel) run0420.reg_zero run0420.tested (by decide +kernel)
    run0420.entry_5 run0420.entry_6 run0420.entry_8 run0420.clean_5 run0420.clean_6
    run0420.labels_tested run0420.labels_ok d

/-- The electron line of the word `ABACDDCB` with the external vertex in line 4. -/
def line0423 : List Point := [.ph 0, .ph 1, .ph 0, .ph 2, .ph 3, .probe, .ph 3, .ph 2, .ph 1]
/-- The run of `ABACDDCB` with the external vertex in line 4 gives its term. -/
theorem term0423 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host1.num line0423 ++ run0423.par_0.ls)) :
      HostLabels) * labelValue d run0423.r_6 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 1) (hostDots 1) d
        (bare 2 [0, 1, 0, 2, 3, 3, 2, 1] 5) :=
  term_of_host_run (M := Host1.products) (v := line0423) (P := run0423.par_0) (T := run0423.table)
    (ps := run0423.parts) (i := 3) (j := 4) (e := 6) (FY := run0423.FY) (FX := run0423.FX)
    (qs := run0423.labels) Host1.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0423.gram_ok
    (by decide +kernel) (by decide +kernel) run0423.reg_zero run0423.tested (by decide +kernel)
    run0423.entry_3 run0423.entry_4 run0423.entry_6 run0423.clean_3 run0423.clean_4
    run0423.labels_tested run0423.labels_ok d

/-- The electron line of the word `ABCADBDC` with the external vertex in line 4. -/
def line0456 : List Point := [.ph 0, .ph 1, .ph 2, .ph 0, .ph 3, .probe, .ph 1, .ph 3, .ph 2]
/-- The run of `ABCADBDC` with the external vertex in line 4 gives its term. -/
theorem term0456 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host5.num line0456 ++ run0456.par_0.ls)) :
      HostLabels) * labelValue d run0456.r_20 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 5) (hostDots 5) d
        (bare 2 [0, 1, 2, 0, 3, 1, 3, 2] 5) :=
  term_of_host_run (M := Host5.products) (v := line0456) (P := run0456.par_0) (T := run0456.table)
    (ps := run0456.parts) (i := 15) (j := 16) (e := 20) (FY := run0456.FY) (FX := run0456.FX)
    (qs := run0456.labels) Host5.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0456.gram_ok
    (by decide +kernel) (by decide +kernel) run0456.reg_zero run0456.tested (by decide +kernel)
    run0456.entry_15 run0456.entry_16 run0456.entry_20 run0456.clean_15 run0456.clean_16
    run0456.labels_tested run0456.labels_ok d

/-- The electron line of the word `ABCADDBC` with the external vertex in line 4. -/
def line0468 : List Point := [.ph 0, .ph 1, .ph 2, .ph 0, .ph 3, .probe, .ph 3, .ph 1, .ph 2]
/-- The run of `ABCADDBC` with the external vertex in line 4 gives its term. -/
theorem term0468 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host5.num line0468 ++ run0468.par_0.ls)) :
      HostLabels) * labelValue d run0468.r_13 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 5) (hostDots 5) d
        (bare 2 [0, 1, 2, 0, 3, 3, 1, 2] 5) :=
  term_of_host_run (M := Host5.products) (v := line0468) (P := run0468.par_0) (T := run0468.table)
    (ps := run0468.parts) (i := 9) (j := 10) (e := 13) (FY := run0468.FY) (FX := run0468.FX)
    (qs := run0468.labels) Host5.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0468.gram_ok
    (by decide +kernel) (by decide +kernel) run0468.reg_zero run0468.tested (by decide +kernel)
    run0468.entry_9 run0468.entry_10 run0468.entry_13 run0468.clean_9 run0468.clean_10
    run0468.labels_tested run0468.labels_ok d

/-- The electron line of the word `ABCADCDB` with the external vertex in line 4. -/
def line0480 : List Point := [.ph 0, .ph 1, .ph 2, .ph 0, .ph 3, .probe, .ph 2, .ph 3, .ph 1]
/-- The run of `ABCADCDB` with the external vertex in line 4 gives its term. -/
theorem term0480 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host7.num line0480 ++ run0480.par_0.ls)) :
      HostLabels) * labelValue d run0480.r_15 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 7) (hostDots 7) d
        (bare 2 [0, 1, 2, 0, 3, 2, 3, 1] 5) :=
  term_of_host_run (M := Host7.products) (v := line0480) (P := run0480.par_0) (T := run0480.table)
    (ps := run0480.parts) (i := 10) (j := 11) (e := 15) (FY := run0480.FY) (FX := run0480.FX)
    (qs := run0480.labels) Host7.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0480.gram_ok
    (by decide +kernel) (by decide +kernel) run0480.reg_zero run0480.tested (by decide +kernel)
    run0480.entry_10 run0480.entry_11 run0480.entry_15 run0480.clean_10 run0480.clean_11
    run0480.labels_tested run0480.labels_ok d

/-- The electron line of the word `ABCADDCB` with the external vertex in line 4. -/
def line0483 : List Point := [.ph 0, .ph 1, .ph 2, .ph 0, .ph 3, .probe, .ph 3, .ph 2, .ph 1]
/-- The run of `ABCADDCB` with the external vertex in line 4 gives its term. -/
theorem term0483 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host7.num line0483 ++ run0483.par_0.ls)) :
      HostLabels) * labelValue d run0483.r_11 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 7) (hostDots 7) d
        (bare 2 [0, 1, 2, 0, 3, 3, 2, 1] 5) :=
  term_of_host_run (M := Host7.products) (v := line0483) (P := run0483.par_0) (T := run0483.table)
    (ps := run0483.parts) (i := 8) (j := 9) (e := 11) (FY := run0483.FY) (FX := run0483.FX)
    (qs := run0483.labels) Host7.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0483.gram_ok
    (by decide +kernel) (by decide +kernel) run0483.reg_zero run0483.tested (by decide +kernel)
    run0483.entry_8 run0483.entry_9 run0483.entry_11 run0483.clean_8 run0483.clean_9
    run0483.labels_tested run0483.labels_ok d

end QED.FourLoop.GroupV.SetFive.Runs
