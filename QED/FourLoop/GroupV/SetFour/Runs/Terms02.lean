/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.TraceLabels.HostData
public import QED.FourLoop.GroupV.TraceLabels.HostRunTerm
public import QED.FourLoop.GroupV.SetFour.Runs.Run0445
public import QED.FourLoop.GroupV.SetFour.Runs.Run0452
public import QED.FourLoop.GroupV.SetFour.Runs.Run0454
public import QED.FourLoop.GroupV.SetFour.Runs.Run0464
public import QED.FourLoop.GroupV.SetFour.Runs.Run0466
public import QED.FourLoop.GroupV.SetFour.Runs.Run0475
public import QED.FourLoop.GroupV.SetFour.Runs.Run0478
public import QED.FourLoop.GroupV.SetFour.Runs.Run0481
public import QED.FourLoop.GroupV.SetFour.Runs.Run0567
public import QED.FourLoop.GroupV.SetFour.Runs.Run0575

/-!
# Terms of set four from their runs, part 2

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

namespace QED.FourLoop.GroupV.SetFour.Runs

/-- The electron line of the word `DCBDCAAB` with the external vertex in line 3. -/
def line0445 : List Point := [.ph 3, .ph 2, .ph 1, .ph 3, .probe, .ph 2, .ph 0, .ph 0, .ph 1]
/-- The run of `DCBDCAAB` with the external vertex in line 3 gives its term. -/
theorem term0445 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host1.num line0445 ++ run0445.par_0.ls)) :
      HostLabels) * labelValue d run0445.r_6 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 1) (hostDots 1) d
        (bare 2 [3, 2, 1, 3, 2, 0, 0, 1] 4) :=
  term_of_host_run (M := Host1.products) (v := line0445) (P := run0445.par_0) (T := run0445.table)
    (ps := run0445.parts) (i := 3) (j := 4) (e := 6) (FY := run0445.FY) (FX := run0445.FX)
    (qs := run0445.labels) Host1.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0445.gram_ok
    (by decide +kernel) (by decide +kernel) run0445.reg_zero run0445.tested (by decide +kernel)
    run0445.entry_3 run0445.entry_4 run0445.entry_6 run0445.clean_3 run0445.clean_4
    run0445.labels_tested run0445.labels_ok d

/-- The electron line of the word `ABCADBCD` with the external vertex in line 3. -/
def line0452 : List Point := [.ph 0, .ph 1, .ph 2, .ph 0, .probe, .ph 3, .ph 1, .ph 2, .ph 3]
/-- The run of `ABCADBCD` with the external vertex in line 3 gives its term. -/
theorem term0452 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host4.num line0452 ++ run0452.par_0.ls)) :
      HostLabels) * labelValue d run0452.r_22 =
      ((64 / (1 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 4) (hostDots 4) d
        (bare 1 [0, 1, 2, 0, 3, 1, 2, 3] 4) :=
  term_of_host_run (M := Host4.products) (v := line0452) (P := run0452.par_0) (T := run0452.table)
    (ps := run0452.parts) (i := 15) (j := 16) (e := 22) (FY := run0452.FY) (FX := run0452.FX)
    (qs := run0452.labels) Host4.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0452.gram_ok
    (by decide +kernel) (by decide +kernel) run0452.reg_zero run0452.tested (by decide +kernel)
    run0452.entry_15 run0452.entry_16 run0452.entry_22 run0452.clean_15 run0452.clean_16
    run0452.labels_tested run0452.labels_ok d

/-- The electron line of the word `ABCADBDC` with the external vertex in line 3. -/
def line0454 : List Point := [.ph 0, .ph 1, .ph 2, .ph 0, .probe, .ph 3, .ph 1, .ph 3, .ph 2]
/-- The run of `ABCADBDC` with the external vertex in line 3 gives its term. -/
theorem term0454 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host5.num line0454 ++ run0454.par_0.ls)) :
      HostLabels) * labelValue d run0454.r_15 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 5) (hostDots 5) d
        (bare 2 [0, 1, 2, 0, 3, 1, 3, 2] 4) :=
  term_of_host_run (M := Host5.products) (v := line0454) (P := run0454.par_0) (T := run0454.table)
    (ps := run0454.parts) (i := 9) (j := 10) (e := 15) (FY := run0454.FY) (FX := run0454.FX)
    (qs := run0454.labels) Host5.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0454.gram_ok
    (by decide +kernel) (by decide +kernel) run0454.reg_zero run0454.tested (by decide +kernel)
    run0454.entry_9 run0454.entry_10 run0454.entry_15 run0454.clean_9 run0454.clean_10
    run0454.labels_tested run0454.labels_ok d

/-- The electron line of the word `ABCADCBD` with the external vertex in line 3. -/
def line0464 : List Point := [.ph 0, .ph 1, .ph 2, .ph 0, .probe, .ph 3, .ph 2, .ph 1, .ph 3]
/-- The run of `ABCADCBD` with the external vertex in line 3 gives its term. -/
theorem term0464 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host6.num line0464 ++ run0464.par_0.ls)) :
      HostLabels) * labelValue d run0464.r_19 =
      ((64 / (1 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 6) (hostDots 6) d
        (bare 1 [0, 1, 2, 0, 3, 2, 1, 3] 4) :=
  term_of_host_run (M := Host6.products) (v := line0464) (P := run0464.par_0) (T := run0464.table)
    (ps := run0464.parts) (i := 14) (j := 15) (e := 19) (FY := run0464.FY) (FX := run0464.FX)
    (qs := run0464.labels) Host6.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0464.gram_ok
    (by decide +kernel) (by decide +kernel) run0464.reg_zero run0464.tested (by decide +kernel)
    run0464.entry_14 run0464.entry_15 run0464.entry_19 run0464.clean_14 run0464.clean_15
    run0464.labels_tested run0464.labels_ok d

/-- The electron line of the word `ABCADDBC` with the external vertex in line 3. -/
def line0466 : List Point := [.ph 0, .ph 1, .ph 2, .ph 0, .probe, .ph 3, .ph 3, .ph 1, .ph 2]
/-- The run of `ABCADDBC` with the external vertex in line 3 gives its term. -/
theorem term0466 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host5.num line0466 ++ run0466.par_0.ls)) :
      HostLabels) * labelValue d run0466.r_6 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 5) (hostDots 5) d
        (bare 2 [0, 1, 2, 0, 3, 3, 1, 2] 4) :=
  term_of_host_run (M := Host5.products) (v := line0466) (P := run0466.par_0) (T := run0466.table)
    (ps := run0466.parts) (i := 3) (j := 4) (e := 6) (FY := run0466.FY) (FX := run0466.FX)
    (qs := run0466.labels) Host5.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0466.gram_ok
    (by decide +kernel) (by decide +kernel) run0466.reg_zero run0466.tested (by decide +kernel)
    run0466.entry_3 run0466.entry_4 run0466.entry_6 run0466.clean_3 run0466.clean_4
    run0466.labels_tested run0466.labels_ok d

/-- The electron line of the word `DBCDCAAB` with the external vertex in line 3. -/
def line0475 : List Point := [.ph 3, .ph 1, .ph 2, .ph 3, .probe, .ph 2, .ph 0, .ph 0, .ph 1]
/-- The run of `DBCDCAAB` with the external vertex in line 3 gives its term. -/
theorem term0475 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host3.num line0475 ++ run0475.par_0.ls)) :
      HostLabels) * labelValue d run0475.r_6 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 3) (hostDots 3) d
        (bare 2 [3, 1, 2, 3, 2, 0, 0, 1] 4) :=
  term_of_host_run (M := Host3.products) (v := line0475) (P := run0475.par_0) (T := run0475.table)
    (ps := run0475.parts) (i := 3) (j := 4) (e := 6) (FY := run0475.FY) (FX := run0475.FX)
    (qs := run0475.labels) Host3.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0475.gram_ok
    (by decide +kernel) (by decide +kernel) run0475.reg_zero run0475.tested (by decide +kernel)
    run0475.entry_3 run0475.entry_4 run0475.entry_6 run0475.clean_3 run0475.clean_4
    run0475.labels_tested run0475.labels_ok d

/-- The electron line of the word `ABCADCDB` with the external vertex in line 3. -/
def line0478 : List Point := [.ph 0, .ph 1, .ph 2, .ph 0, .probe, .ph 3, .ph 2, .ph 3, .ph 1]
/-- The run of `ABCADCDB` with the external vertex in line 3 gives its term. -/
theorem term0478 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host7.num line0478 ++ run0478.par_0.ls)) :
      HostLabels) * labelValue d run0478.r_16 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 7) (hostDots 7) d
        (bare 2 [0, 1, 2, 0, 3, 2, 3, 1] 4) :=
  term_of_host_run (M := Host7.products) (v := line0478) (P := run0478.par_0) (T := run0478.table)
    (ps := run0478.parts) (i := 8) (j := 9) (e := 16) (FY := run0478.FY) (FX := run0478.FX)
    (qs := run0478.labels) Host7.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0478.gram_ok
    (by decide +kernel) (by decide +kernel) run0478.reg_zero run0478.tested (by decide +kernel)
    run0478.entry_8 run0478.entry_9 run0478.entry_16 run0478.clean_8 run0478.clean_9
    run0478.labels_tested run0478.labels_ok d

/-- The electron line of the word `ABCADDCB` with the external vertex in line 3. -/
def line0481 : List Point := [.ph 0, .ph 1, .ph 2, .ph 0, .probe, .ph 3, .ph 3, .ph 2, .ph 1]
/-- The run of `ABCADDCB` with the external vertex in line 3 gives its term. -/
theorem term0481 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host7.num line0481 ++ run0481.par_0.ls)) :
      HostLabels) * labelValue d run0481.r_6 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 7) (hostDots 7) d
        (bare 2 [0, 1, 2, 0, 3, 3, 2, 1] 4) :=
  term_of_host_run (M := Host7.products) (v := line0481) (P := run0481.par_0) (T := run0481.table)
    (ps := run0481.parts) (i := 3) (j := 4) (e := 6) (FY := run0481.FY) (FX := run0481.FX)
    (qs := run0481.labels) Host7.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0481.gram_ok
    (by decide +kernel) (by decide +kernel) run0481.reg_zero run0481.tested (by decide +kernel)
    run0481.entry_3 run0481.entry_4 run0481.entry_6 run0481.clean_3 run0481.clean_4
    run0481.labels_tested run0481.labels_ok d

/-- The electron line of the word `BAACBDDC` with the external vertex in line 3. -/
def line0567 : List Point := [.ph 1, .ph 0, .ph 0, .ph 2, .probe, .ph 1, .ph 3, .ph 3, .ph 2]
/-- The run of `BAACBDDC` with the external vertex in line 3 gives its term. -/
theorem term0567 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host0.num line0567 ++ run0567.par_0.ls)) :
      HostLabels) * labelValue d run0567.r_4 =
      ((64 / (1 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 0) (hostDots 0) d
        (bare 1 [1, 0, 0, 2, 1, 3, 3, 2] 4) :=
  term_of_host_run (M := Host0.products) (v := line0567) (P := run0567.par_0) (T := run0567.table)
    (ps := run0567.parts) (i := 1) (j := 2) (e := 4) (FY := run0567.FY) (FX := run0567.FX)
    (qs := run0567.labels) Host0.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0567.gram_ok
    (by decide +kernel) (by decide +kernel) run0567.reg_zero run0567.tested (by decide +kernel)
    run0567.entry_1 run0567.entry_2 run0567.entry_4 run0567.clean_1 run0567.clean_2
    run0567.labels_tested run0567.labels_ok d

/-- The electron line of the word `CDBDCAAB` with the external vertex in line 3. -/
def line0575 : List Point := [.ph 2, .ph 3, .ph 1, .ph 3, .probe, .ph 2, .ph 0, .ph 0, .ph 1]
/-- The run of `CDBDCAAB` with the external vertex in line 3 gives its term. -/
theorem term0575 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host2.num line0575 ++ run0575.par_0.ls)) :
      HostLabels) * labelValue d run0575.r_6 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 2) (hostDots 2) d
        (bare 2 [2, 3, 1, 3, 2, 0, 0, 1] 4) :=
  term_of_host_run (M := Host2.products) (v := line0575) (P := run0575.par_0) (T := run0575.table)
    (ps := run0575.parts) (i := 3) (j := 4) (e := 6) (FY := run0575.FY) (FX := run0575.FX)
    (qs := run0575.labels) Host2.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0575.gram_ok
    (by decide +kernel) (by decide +kernel) run0575.reg_zero run0575.tested (by decide +kernel)
    run0575.entry_3 run0575.entry_4 run0575.entry_6 run0575.clean_3 run0575.clean_4
    run0575.labels_tested run0575.labels_ok d

end QED.FourLoop.GroupV.SetFour.Runs
