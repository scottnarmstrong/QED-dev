/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.TraceLabels.HostData
public import QED.FourLoop.GroupV.TraceLabels.HostRunTerm
public import QED.FourLoop.GroupV.SetOne.Runs.Run0426
public import QED.FourLoop.GroupV.SetOne.Runs.Run0427
public import QED.FourLoop.GroupV.SetOne.Runs.Run0428
public import QED.FourLoop.GroupV.SetOne.Runs.Run0429
public import QED.FourLoop.GroupV.SetOne.Runs.Run0430
public import QED.FourLoop.GroupV.SetOne.Runs.Run0431
public import QED.FourLoop.GroupV.SetOne.Runs.Run0432
public import QED.FourLoop.GroupV.SetOne.Runs.Run0433
public import QED.FourLoop.GroupV.SetOne.Runs.Run0438
public import QED.FourLoop.GroupV.SetOne.Runs.Run0446

/-!
# Terms of set one from their runs, part 2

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

/-- The electron line of the word `ABACDBCD` with the external vertex in line 0. -/
def line0426 : List Point := [.ph 0, .probe, .ph 1, .ph 0, .ph 2, .ph 3, .ph 1, .ph 2, .ph 3]
/-- The run of `ABACDBCD` with the external vertex in line 0 gives its term. -/
theorem term0426 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host1.num line0426 ++ run0426.par_0.ls)) :
      HostLabels) * labelValue d run0426.r_7 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 1) (hostDots 1) d
        (bare 2 [0, 1, 0, 2, 3, 1, 2, 3] 1) :=
  term_of_host_run (M := Host1.products) (v := line0426) (P := run0426.par_0) (T := run0426.table)
    (ps := run0426.parts) (i := 3) (j := 4) (e := 7) (FY := run0426.FY) (FX := run0426.FX)
    (qs := run0426.labels) Host1.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0426.gram_ok
    (by decide +kernel) (by decide +kernel) run0426.reg_zero run0426.tested (by decide +kernel)
    run0426.entry_3 run0426.entry_4 run0426.entry_7 run0426.clean_3 run0426.clean_4
    run0426.labels_tested run0426.labels_ok d

/-- The electron line of the word `ABACDBDC` with the external vertex in line 0. -/
def line0427 : List Point := [.ph 0, .probe, .ph 1, .ph 0, .ph 2, .ph 3, .ph 1, .ph 3, .ph 2]
/-- The run of `ABACDBDC` with the external vertex in line 0 gives its term. -/
theorem term0427 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host2.num line0427 ++ run0427.par_0.ls)) :
      HostLabels) * labelValue d run0427.r_6 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 2) (hostDots 2) d
        (bare 2 [0, 1, 0, 2, 3, 1, 3, 2] 1) :=
  term_of_host_run (M := Host2.products) (v := line0427) (P := run0427.par_0) (T := run0427.table)
    (ps := run0427.parts) (i := 3) (j := 4) (e := 6) (FY := run0427.FY) (FX := run0427.FX)
    (qs := run0427.labels) Host2.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0427.gram_ok
    (by decide +kernel) (by decide +kernel) run0427.reg_zero run0427.tested (by decide +kernel)
    run0427.entry_3 run0427.entry_4 run0427.entry_6 run0427.clean_3 run0427.clean_4
    run0427.labels_tested run0427.labels_ok d

/-- The electron line of the word `ABACCDBD` with the external vertex in line 0. -/
def line0428 : List Point := [.ph 0, .probe, .ph 1, .ph 0, .ph 2, .ph 2, .ph 3, .ph 1, .ph 3]
/-- The run of `ABACCDBD` with the external vertex in line 0 gives its term. -/
theorem term0428 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host3.num line0428 ++ run0428.par_0.ls)) :
      HostLabels) * labelValue d run0428.r_4 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 3) (hostDots 3) d
        (bare 2 [0, 1, 0, 2, 2, 3, 1, 3] 1) :=
  term_of_host_run (M := Host3.products) (v := line0428) (P := run0428.par_0) (T := run0428.table)
    (ps := run0428.parts) (i := 1) (j := 2) (e := 4) (FY := run0428.FY) (FX := run0428.FX)
    (qs := run0428.labels) Host3.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0428.gram_ok
    (by decide +kernel) (by decide +kernel) run0428.reg_zero run0428.tested (by decide +kernel)
    run0428.entry_1 run0428.entry_2 run0428.entry_4 run0428.clean_1 run0428.clean_2
    run0428.labels_tested run0428.labels_ok d

/-- The electron line of the word `ABACDCBD` with the external vertex in line 0. -/
def line0429 : List Point := [.ph 0, .probe, .ph 1, .ph 0, .ph 2, .ph 3, .ph 2, .ph 1, .ph 3]
/-- The run of `ABACDCBD` with the external vertex in line 0 gives its term. -/
theorem term0429 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host3.num line0429 ++ run0429.par_0.ls)) :
      HostLabels) * labelValue d run0429.r_6 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 3) (hostDots 3) d
        (bare 2 [0, 1, 0, 2, 3, 2, 1, 3] 1) :=
  term_of_host_run (M := Host3.products) (v := line0429) (P := run0429.par_0) (T := run0429.table)
    (ps := run0429.parts) (i := 3) (j := 4) (e := 6) (FY := run0429.FY) (FX := run0429.FX)
    (qs := run0429.labels) Host3.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0429.gram_ok
    (by decide +kernel) (by decide +kernel) run0429.reg_zero run0429.tested (by decide +kernel)
    run0429.entry_3 run0429.entry_4 run0429.entry_6 run0429.clean_3 run0429.clean_4
    run0429.labels_tested run0429.labels_ok d

/-- The electron line of the word `ABACDDBC` with the external vertex in line 0. -/
def line0430 : List Point := [.ph 0, .probe, .ph 1, .ph 0, .ph 2, .ph 3, .ph 3, .ph 1, .ph 2]
/-- The run of `ABACDDBC` with the external vertex in line 0 gives its term. -/
theorem term0430 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host2.num line0430 ++ run0430.par_0.ls)) :
      HostLabels) * labelValue d run0430.r_4 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 2) (hostDots 2) d
        (bare 2 [0, 1, 0, 2, 3, 3, 1, 2] 1) :=
  term_of_host_run (M := Host2.products) (v := line0430) (P := run0430.par_0) (T := run0430.table)
    (ps := run0430.parts) (i := 1) (j := 2) (e := 4) (FY := run0430.FY) (FX := run0430.FX)
    (qs := run0430.labels) Host2.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0430.gram_ok
    (by decide +kernel) (by decide +kernel) run0430.reg_zero run0430.tested (by decide +kernel)
    run0430.entry_1 run0430.entry_2 run0430.entry_4 run0430.clean_1 run0430.clean_2
    run0430.labels_tested run0430.labels_ok d

/-- The electron line of the word `ABACCDDB` with the external vertex in line 0. -/
def line0431 : List Point := [.ph 0, .probe, .ph 1, .ph 0, .ph 2, .ph 2, .ph 3, .ph 3, .ph 1]
/-- The run of `ABACCDDB` with the external vertex in line 0 gives its term. -/
theorem term0431 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host3.num line0431 ++ run0431.par_0.ls)) :
      HostLabels) * labelValue d run0431.r_4 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 3) (hostDots 3) d
        (bare 2 [0, 1, 0, 2, 2, 3, 3, 1] 1) :=
  term_of_host_run (M := Host3.products) (v := line0431) (P := run0431.par_0) (T := run0431.table)
    (ps := run0431.parts) (i := 1) (j := 2) (e := 4) (FY := run0431.FY) (FX := run0431.FX)
    (qs := run0431.labels) Host3.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0431.gram_ok
    (by decide +kernel) (by decide +kernel) run0431.reg_zero run0431.tested (by decide +kernel)
    run0431.entry_1 run0431.entry_2 run0431.entry_4 run0431.clean_1 run0431.clean_2
    run0431.labels_tested run0431.labels_ok d

/-- The electron line of the word `ABACDCDB` with the external vertex in line 0. -/
def line0432 : List Point := [.ph 0, .probe, .ph 1, .ph 0, .ph 2, .ph 3, .ph 2, .ph 3, .ph 1]
/-- The run of `ABACDCDB` with the external vertex in line 0 gives its term. -/
theorem term0432 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host3.num line0432 ++ run0432.par_0.ls)) :
      HostLabels) * labelValue d run0432.r_4 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 3) (hostDots 3) d
        (bare 2 [0, 1, 0, 2, 3, 2, 3, 1] 1) :=
  term_of_host_run (M := Host3.products) (v := line0432) (P := run0432.par_0) (T := run0432.table)
    (ps := run0432.parts) (i := 1) (j := 2) (e := 4) (FY := run0432.FY) (FX := run0432.FX)
    (qs := run0432.labels) Host3.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0432.gram_ok
    (by decide +kernel) (by decide +kernel) run0432.reg_zero run0432.tested (by decide +kernel)
    run0432.entry_1 run0432.entry_2 run0432.entry_4 run0432.clean_1 run0432.clean_2
    run0432.labels_tested run0432.labels_ok d

/-- The electron line of the word `ABACDDCB` with the external vertex in line 0. -/
def line0433 : List Point := [.ph 0, .probe, .ph 1, .ph 0, .ph 2, .ph 3, .ph 3, .ph 2, .ph 1]
/-- The run of `ABACDDCB` with the external vertex in line 0 gives its term. -/
theorem term0433 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host1.num line0433 ++ run0433.par_0.ls)) :
      HostLabels) * labelValue d run0433.r_4 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 1) (hostDots 1) d
        (bare 2 [0, 1, 0, 2, 3, 3, 2, 1] 1) :=
  term_of_host_run (M := Host1.products) (v := line0433) (P := run0433.par_0) (T := run0433.table)
    (ps := run0433.parts) (i := 1) (j := 2) (e := 4) (FY := run0433.FY) (FX := run0433.FX)
    (qs := run0433.labels) Host1.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0433.gram_ok
    (by decide +kernel) (by decide +kernel) run0433.reg_zero run0433.tested (by decide +kernel)
    run0433.entry_1 run0433.entry_2 run0433.entry_4 run0433.clean_1 run0433.clean_2
    run0433.labels_tested run0433.labels_ok d

/-- The electron line of the word `DCBDCAAB` with the external vertex in line 6. -/
def line0438 : List Point := [.ph 3, .ph 2, .ph 1, .ph 3, .ph 2, .ph 0, .ph 0, .probe, .ph 1]
/-- The run of `DCBDCAAB` with the external vertex in line 6 gives its term. -/
theorem term0438 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host1.num line0438 ++ run0438.par_0.ls)) :
      HostLabels) * labelValue d run0438.r_4 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 1) (hostDots 1) d
        (bare 2 [3, 2, 1, 3, 2, 0, 0, 1] 7) :=
  term_of_host_run (M := Host1.products) (v := line0438) (P := run0438.par_0) (T := run0438.table)
    (ps := run0438.parts) (i := 1) (j := 2) (e := 4) (FY := run0438.FY) (FX := run0438.FX)
    (qs := run0438.labels) Host1.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0438.gram_ok
    (by decide +kernel) (by decide +kernel) run0438.reg_zero run0438.tested (by decide +kernel)
    run0438.entry_1 run0438.entry_2 run0438.entry_4 run0438.clean_1 run0438.clean_2
    run0438.labels_tested run0438.labels_ok d

/-- The electron line of the word `ABCADBDC` with the external vertex in line 6. -/
def line0446 : List Point := [.ph 0, .ph 1, .ph 2, .ph 0, .ph 3, .ph 1, .ph 3, .probe, .ph 2]
/-- The run of `ABCADBDC` with the external vertex in line 6 gives its term. -/
theorem term0446 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host5.num line0446 ++ run0446.par_0.ls)) :
      HostLabels) * labelValue d run0446.r_11 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 5) (hostDots 5) d
        (bare 2 [0, 1, 2, 0, 3, 1, 3, 2] 7) :=
  term_of_host_run (M := Host5.products) (v := line0446) (P := run0446.par_0) (T := run0446.table)
    (ps := run0446.parts) (i := 6) (j := 7) (e := 11) (FY := run0446.FY) (FX := run0446.FX)
    (qs := run0446.labels) Host5.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0446.gram_ok
    (by decide +kernel) (by decide +kernel) run0446.reg_zero run0446.tested (by decide +kernel)
    run0446.entry_6 run0446.entry_7 run0446.entry_11 run0446.clean_6 run0446.clean_7
    run0446.labels_tested run0446.labels_ok d

end QED.FourLoop.GroupV.SetOne.Runs
