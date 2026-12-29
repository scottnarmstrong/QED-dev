/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.TraceLabels.HostData
public import QED.FourLoop.GroupV.TraceLabels.HostRunTerm
public import QED.FourLoop.GroupV.SetOne.Runs.Run0455
public import QED.FourLoop.GroupV.SetOne.Runs.Run0473
public import QED.FourLoop.GroupV.SetOne.Runs.Run0476
public import QED.FourLoop.GroupV.SetOne.Runs.Run0479
public import QED.FourLoop.GroupV.SetOne.Runs.Run0485
public import QED.FourLoop.GroupV.SetOne.Runs.Run0486
public import QED.FourLoop.GroupV.SetOne.Runs.Run0487
public import QED.FourLoop.GroupV.SetOne.Runs.Run0489
public import QED.FourLoop.GroupV.SetOne.Runs.Run0490
public import QED.FourLoop.GroupV.SetOne.Runs.Run0491

/-!
# Terms of set one from their runs, part 3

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

/-- The electron line of the word `ABCADDBC` with the external vertex in line 6. -/
def line0455 : List Point := [.ph 0, .ph 1, .ph 2, .ph 0, .ph 3, .ph 3, .ph 1, .probe, .ph 2]
/-- The run of `ABCADDBC` with the external vertex in line 6 gives its term. -/
theorem term0455 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host5.num line0455 ++ run0455.par_0.ls)) :
      HostLabels) * labelValue d run0455.r_4 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 5) (hostDots 5) d
        (bare 2 [0, 1, 2, 0, 3, 3, 1, 2] 7) :=
  term_of_host_run (M := Host5.products) (v := line0455) (P := run0455.par_0) (T := run0455.table)
    (ps := run0455.parts) (i := 1) (j := 2) (e := 4) (FY := run0455.FY) (FX := run0455.FX)
    (qs := run0455.labels) Host5.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0455.gram_ok
    (by decide +kernel) (by decide +kernel) run0455.reg_zero run0455.tested (by decide +kernel)
    run0455.entry_1 run0455.entry_2 run0455.entry_4 run0455.clean_1 run0455.clean_2
    run0455.labels_tested run0455.labels_ok d

/-- The electron line of the word `DBCDCAAB` with the external vertex in line 6. -/
def line0473 : List Point := [.ph 3, .ph 1, .ph 2, .ph 3, .ph 2, .ph 0, .ph 0, .probe, .ph 1]
/-- The run of `DBCDCAAB` with the external vertex in line 6 gives its term. -/
theorem term0473 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host3.num line0473 ++ run0473.par_0.ls)) :
      HostLabels) * labelValue d run0473.r_4 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 3) (hostDots 3) d
        (bare 2 [3, 1, 2, 3, 2, 0, 0, 1] 7) :=
  term_of_host_run (M := Host3.products) (v := line0473) (P := run0473.par_0) (T := run0473.table)
    (ps := run0473.parts) (i := 1) (j := 2) (e := 4) (FY := run0473.FY) (FX := run0473.FX)
    (qs := run0473.labels) Host3.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0473.gram_ok
    (by decide +kernel) (by decide +kernel) run0473.reg_zero run0473.tested (by decide +kernel)
    run0473.entry_1 run0473.entry_2 run0473.entry_4 run0473.clean_1 run0473.clean_2
    run0473.labels_tested run0473.labels_ok d

/-- The electron line of the word `ABCADCDB` with the external vertex in line 6. -/
def line0476 : List Point := [.ph 0, .ph 1, .ph 2, .ph 0, .ph 3, .ph 2, .ph 3, .probe, .ph 1]
/-- The run of `ABCADCDB` with the external vertex in line 6 gives its term. -/
theorem term0476 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host7.num line0476 ++ run0476.par_0.ls)) :
      HostLabels) * labelValue d run0476.r_8 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 7) (hostDots 7) d
        (bare 2 [0, 1, 2, 0, 3, 2, 3, 1] 7) :=
  term_of_host_run (M := Host7.products) (v := line0476) (P := run0476.par_0) (T := run0476.table)
    (ps := run0476.parts) (i := 5) (j := 6) (e := 8) (FY := run0476.FY) (FX := run0476.FX)
    (qs := run0476.labels) Host7.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0476.gram_ok
    (by decide +kernel) (by decide +kernel) run0476.reg_zero run0476.tested (by decide +kernel)
    run0476.entry_5 run0476.entry_6 run0476.entry_8 run0476.clean_5 run0476.clean_6
    run0476.labels_tested run0476.labels_ok d

/-- The electron line of the word `ABCADDCB` with the external vertex in line 6. -/
def line0479 : List Point := [.ph 0, .ph 1, .ph 2, .ph 0, .ph 3, .ph 3, .ph 2, .probe, .ph 1]
/-- The run of `ABCADDCB` with the external vertex in line 6 gives its term. -/
theorem term0479 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host7.num line0479 ++ run0479.par_0.ls)) :
      HostLabels) * labelValue d run0479.r_4 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 7) (hostDots 7) d
        (bare 2 [0, 1, 2, 0, 3, 3, 2, 1] 7) :=
  term_of_host_run (M := Host7.products) (v := line0479) (P := run0479.par_0) (T := run0479.table)
    (ps := run0479.parts) (i := 1) (j := 2) (e := 4) (FY := run0479.FY) (FX := run0479.FX)
    (qs := run0479.labels) Host7.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0479.gram_ok
    (by decide +kernel) (by decide +kernel) run0479.reg_zero run0479.tested (by decide +kernel)
    run0479.entry_1 run0479.entry_2 run0479.entry_4 run0479.clean_1 run0479.clean_2
    run0479.labels_tested run0479.labels_ok d

/-- The electron line of the word `DCBDCAAB` with the external vertex in line 0. -/
def line0485 : List Point := [.ph 3, .probe, .ph 2, .ph 1, .ph 3, .ph 2, .ph 0, .ph 0, .ph 1]
/-- The run of `DCBDCAAB` with the external vertex in line 0 gives its term. -/
theorem term0485 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host1.num line0485 ++ run0485.par_0.ls)) :
      HostLabels) * labelValue d run0485.r_4 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 1) (hostDots 1) d
        (bare 2 [3, 2, 1, 3, 2, 0, 0, 1] 1) :=
  term_of_host_run (M := Host1.products) (v := line0485) (P := run0485.par_0) (T := run0485.table)
    (ps := run0485.parts) (i := 1) (j := 2) (e := 4) (FY := run0485.FY) (FX := run0485.FX)
    (qs := run0485.labels) Host1.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0485.gram_ok
    (by decide +kernel) (by decide +kernel) run0485.reg_zero run0485.tested (by decide +kernel)
    run0485.entry_1 run0485.entry_2 run0485.entry_4 run0485.clean_1 run0485.clean_2
    run0485.labels_tested run0485.labels_ok d

/-- The electron line of the word `ABCADBCD` with the external vertex in line 0. -/
def line0486 : List Point := [.ph 0, .probe, .ph 1, .ph 2, .ph 0, .ph 3, .ph 1, .ph 2, .ph 3]
/-- The run of `ABCADBCD` with the external vertex in line 0 gives its term. -/
theorem term0486 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host4.num line0486 ++ run0486.par_0.ls)) :
      HostLabels) * labelValue d run0486.r_12 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 4) (hostDots 4) d
        (bare 2 [0, 1, 2, 0, 3, 1, 2, 3] 1) :=
  term_of_host_run (M := Host4.products) (v := line0486) (P := run0486.par_0) (T := run0486.table)
    (ps := run0486.parts) (i := 7) (j := 8) (e := 12) (FY := run0486.FY) (FX := run0486.FX)
    (qs := run0486.labels) Host4.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0486.gram_ok
    (by decide +kernel) (by decide +kernel) run0486.reg_zero run0486.tested (by decide +kernel)
    run0486.entry_7 run0486.entry_8 run0486.entry_12 run0486.clean_7 run0486.clean_8
    run0486.labels_tested run0486.labels_ok d

/-- The electron line of the word `ABCADBDC` with the external vertex in line 0. -/
def line0487 : List Point := [.ph 0, .probe, .ph 1, .ph 2, .ph 0, .ph 3, .ph 1, .ph 3, .ph 2]
/-- The run of `ABCADBDC` with the external vertex in line 0 gives its term. -/
theorem term0487 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host5.num line0487 ++ run0487.par_0.ls)) :
      HostLabels) * labelValue d run0487.r_12 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 5) (hostDots 5) d
        (bare 2 [0, 1, 2, 0, 3, 1, 3, 2] 1) :=
  term_of_host_run (M := Host5.products) (v := line0487) (P := run0487.par_0) (T := run0487.table)
    (ps := run0487.parts) (i := 7) (j := 8) (e := 12) (FY := run0487.FY) (FX := run0487.FX)
    (qs := run0487.labels) Host5.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0487.gram_ok
    (by decide +kernel) (by decide +kernel) run0487.reg_zero run0487.tested (by decide +kernel)
    run0487.entry_7 run0487.entry_8 run0487.entry_12 run0487.clean_7 run0487.clean_8
    run0487.labels_tested run0487.labels_ok d

/-- The electron line of the word `ABCADCBD` with the external vertex in line 0. -/
def line0489 : List Point := [.ph 0, .probe, .ph 1, .ph 2, .ph 0, .ph 3, .ph 2, .ph 1, .ph 3]
/-- The run of `ABCADCBD` with the external vertex in line 0 gives its term. -/
theorem term0489 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host6.num line0489 ++ run0489.par_0.ls)) :
      HostLabels) * labelValue d run0489.r_10 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 6) (hostDots 6) d
        (bare 2 [0, 1, 2, 0, 3, 2, 1, 3] 1) :=
  term_of_host_run (M := Host6.products) (v := line0489) (P := run0489.par_0) (T := run0489.table)
    (ps := run0489.parts) (i := 5) (j := 6) (e := 10) (FY := run0489.FY) (FX := run0489.FX)
    (qs := run0489.labels) Host6.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0489.gram_ok
    (by decide +kernel) (by decide +kernel) run0489.reg_zero run0489.tested (by decide +kernel)
    run0489.entry_5 run0489.entry_6 run0489.entry_10 run0489.clean_5 run0489.clean_6
    run0489.labels_tested run0489.labels_ok d

/-- The electron line of the word `ABCADDBC` with the external vertex in line 0. -/
def line0490 : List Point := [.ph 0, .probe, .ph 1, .ph 2, .ph 0, .ph 3, .ph 3, .ph 1, .ph 2]
/-- The run of `ABCADDBC` with the external vertex in line 0 gives its term. -/
theorem term0490 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host5.num line0490 ++ run0490.par_0.ls)) :
      HostLabels) * labelValue d run0490.r_4 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 5) (hostDots 5) d
        (bare 2 [0, 1, 2, 0, 3, 3, 1, 2] 1) :=
  term_of_host_run (M := Host5.products) (v := line0490) (P := run0490.par_0) (T := run0490.table)
    (ps := run0490.parts) (i := 1) (j := 2) (e := 4) (FY := run0490.FY) (FX := run0490.FX)
    (qs := run0490.labels) Host5.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0490.gram_ok
    (by decide +kernel) (by decide +kernel) run0490.reg_zero run0490.tested (by decide +kernel)
    run0490.entry_1 run0490.entry_2 run0490.entry_4 run0490.clean_1 run0490.clean_2
    run0490.labels_tested run0490.labels_ok d

/-- The electron line of the word `DBCDCAAB` with the external vertex in line 0. -/
def line0491 : List Point := [.ph 3, .probe, .ph 1, .ph 2, .ph 3, .ph 2, .ph 0, .ph 0, .ph 1]
/-- The run of `DBCDCAAB` with the external vertex in line 0 gives its term. -/
theorem term0491 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host3.num line0491 ++ run0491.par_0.ls)) :
      HostLabels) * labelValue d run0491.r_4 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 3) (hostDots 3) d
        (bare 2 [3, 1, 2, 3, 2, 0, 0, 1] 1) :=
  term_of_host_run (M := Host3.products) (v := line0491) (P := run0491.par_0) (T := run0491.table)
    (ps := run0491.parts) (i := 1) (j := 2) (e := 4) (FY := run0491.FY) (FX := run0491.FX)
    (qs := run0491.labels) Host3.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0491.gram_ok
    (by decide +kernel) (by decide +kernel) run0491.reg_zero run0491.tested (by decide +kernel)
    run0491.entry_1 run0491.entry_2 run0491.entry_4 run0491.clean_1 run0491.clean_2
    run0491.labels_tested run0491.labels_ok d

end QED.FourLoop.GroupV.SetOne.Runs
