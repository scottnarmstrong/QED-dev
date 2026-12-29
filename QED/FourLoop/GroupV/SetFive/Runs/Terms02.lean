/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.TraceLabels.HostData
public import QED.FourLoop.GroupV.TraceLabels.HostRunTerm
public import QED.FourLoop.GroupV.SetFive.Runs.Run0511
public import QED.FourLoop.GroupV.SetFive.Runs.Run0518
public import QED.FourLoop.GroupV.SetFive.Runs.Run0520
public import QED.FourLoop.GroupV.SetFive.Runs.Run0522
public import QED.FourLoop.GroupV.SetFive.Runs.Run0530
public import QED.FourLoop.GroupV.SetFive.Runs.Run0532
public import QED.FourLoop.GroupV.SetFive.Runs.Run0534
public import QED.FourLoop.GroupV.SetFive.Runs.Run0541
public import QED.FourLoop.GroupV.SetFive.Runs.Run0544
public import QED.FourLoop.GroupV.SetFive.Runs.Run0546

/-!
# Terms of set five from their runs, part 2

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

/-- The electron line of the word `DCBDCAAB` with the external vertex in line 2. -/
def line0511 : List Point := [.ph 3, .ph 2, .ph 1, .probe, .ph 3, .ph 2, .ph 0, .ph 0, .ph 1]
/-- The run of `DCBDCAAB` with the external vertex in line 2 gives its term. -/
theorem term0511 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host1.num line0511 ++ run0511.par_0.ls)) :
      HostLabels) * labelValue d run0511.r_6 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 1) (hostDots 1) d
        (bare 2 [3, 2, 1, 3, 2, 0, 0, 1] 3) :=
  term_of_host_run (M := Host1.products) (v := line0511) (P := run0511.par_0) (T := run0511.table)
    (ps := run0511.parts) (i := 3) (j := 4) (e := 6) (FY := run0511.FY) (FX := run0511.FX)
    (qs := run0511.labels) Host1.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0511.gram_ok
    (by decide +kernel) (by decide +kernel) run0511.reg_zero run0511.tested (by decide +kernel)
    run0511.entry_3 run0511.entry_4 run0511.entry_6 run0511.clean_3 run0511.clean_4
    run0511.labels_tested run0511.labels_ok d

/-- The electron line of the word `ABCADBCD` with the external vertex in line 2. -/
def line0518 : List Point := [.ph 0, .ph 1, .ph 2, .probe, .ph 0, .ph 3, .ph 1, .ph 2, .ph 3]
/-- The run of `ABCADBCD` with the external vertex in line 2 gives its term. -/
theorem term0518 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host4.num line0518 ++ run0518.par_0.ls)) :
      HostLabels) * labelValue d run0518.r_23 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 4) (hostDots 4) d
        (bare 2 [0, 1, 2, 0, 3, 1, 2, 3] 3) :=
  term_of_host_run (M := Host4.products) (v := line0518) (P := run0518.par_0) (T := run0518.table)
    (ps := run0518.parts) (i := 16) (j := 17) (e := 23) (FY := run0518.FY) (FX := run0518.FX)
    (qs := run0518.labels) Host4.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0518.gram_ok
    (by decide +kernel) (by decide +kernel) run0518.reg_zero run0518.tested (by decide +kernel)
    run0518.entry_16 run0518.entry_17 run0518.entry_23 run0518.clean_16 run0518.clean_17
    run0518.labels_tested run0518.labels_ok d

/-- The electron line of the word `ABCADBDC` with the external vertex in line 2. -/
def line0520 : List Point := [.ph 0, .ph 1, .ph 2, .probe, .ph 0, .ph 3, .ph 1, .ph 3, .ph 2]
/-- The run of `ABCADBDC` with the external vertex in line 2 gives its term. -/
theorem term0520 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host5.num line0520 ++ run0520.par_0.ls)) :
      HostLabels) * labelValue d run0520.r_15 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 5) (hostDots 5) d
        (bare 2 [0, 1, 2, 0, 3, 1, 3, 2] 3) :=
  term_of_host_run (M := Host5.products) (v := line0520) (P := run0520.par_0) (T := run0520.table)
    (ps := run0520.parts) (i := 10) (j := 11) (e := 15) (FY := run0520.FY) (FX := run0520.FX)
    (qs := run0520.labels) Host5.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0520.gram_ok
    (by decide +kernel) (by decide +kernel) run0520.reg_zero run0520.tested (by decide +kernel)
    run0520.entry_10 run0520.entry_11 run0520.entry_15 run0520.clean_10 run0520.clean_11
    run0520.labels_tested run0520.labels_ok d

/-- The electron line of the word `ABCDABDC` with the external vertex in line 4. -/
def line0522 : List Point := [.ph 0, .ph 1, .ph 2, .ph 3, .ph 0, .probe, .ph 1, .ph 3, .ph 2]
/-- The run of `ABCDABDC` with the external vertex in line 4 gives its term. -/
theorem term0522 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host9.num line0522 ++ run0522.par_0.ls)) :
      HostLabels) * labelValue d run0522.r_23 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 9) (hostDots 9) d
        (bare 2 [0, 1, 2, 3, 0, 1, 3, 2] 5) :=
  term_of_host_run (M := Host9.products) (v := line0522) (P := run0522.par_0) (T := run0522.table)
    (ps := run0522.parts) (i := 15) (j := 16) (e := 23) (FY := run0522.FY) (FX := run0522.FX)
    (qs := run0522.labels) Host9.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0522.gram_ok
    (by decide +kernel) (by decide +kernel) run0522.reg_zero run0522.tested (by decide +kernel)
    run0522.entry_15 run0522.entry_16 run0522.entry_23 run0522.clean_15 run0522.clean_16
    run0522.labels_tested run0522.labels_ok d

/-- The electron line of the word `ABCADCBD` with the external vertex in line 2. -/
def line0530 : List Point := [.ph 0, .ph 1, .ph 2, .probe, .ph 0, .ph 3, .ph 2, .ph 1, .ph 3]
/-- The run of `ABCADCBD` with the external vertex in line 2 gives its term. -/
theorem term0530 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host6.num line0530 ++ run0530.par_0.ls)) :
      HostLabels) * labelValue d run0530.r_19 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 6) (hostDots 6) d
        (bare 2 [0, 1, 2, 0, 3, 2, 1, 3] 3) :=
  term_of_host_run (M := Host6.products) (v := line0530) (P := run0530.par_0) (T := run0530.table)
    (ps := run0530.parts) (i := 14) (j := 15) (e := 19) (FY := run0530.FY) (FX := run0530.FX)
    (qs := run0530.labels) Host6.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0530.gram_ok
    (by decide +kernel) (by decide +kernel) run0530.reg_zero run0530.tested (by decide +kernel)
    run0530.entry_14 run0530.entry_15 run0530.entry_19 run0530.clean_14 run0530.clean_15
    run0530.labels_tested run0530.labels_ok d

/-- The electron line of the word `ABCADDBC` with the external vertex in line 2. -/
def line0532 : List Point := [.ph 0, .ph 1, .ph 2, .probe, .ph 0, .ph 3, .ph 3, .ph 1, .ph 2]
/-- The run of `ABCADDBC` with the external vertex in line 2 gives its term. -/
theorem term0532 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host5.num line0532 ++ run0532.par_0.ls)) :
      HostLabels) * labelValue d run0532.r_8 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 5) (hostDots 5) d
        (bare 2 [0, 1, 2, 0, 3, 3, 1, 2] 3) :=
  term_of_host_run (M := Host5.products) (v := line0532) (P := run0532.par_0) (T := run0532.table)
    (ps := run0532.parts) (i := 5) (j := 6) (e := 8) (FY := run0532.FY) (FX := run0532.FX)
    (qs := run0532.labels) Host5.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0532.gram_ok
    (by decide +kernel) (by decide +kernel) run0532.reg_zero run0532.tested (by decide +kernel)
    run0532.entry_5 run0532.entry_6 run0532.entry_8 run0532.clean_5 run0532.clean_6
    run0532.labels_tested run0532.labels_ok d

/-- The electron line of the word `ABCDADBC` with the external vertex in line 4. -/
def line0534 : List Point := [.ph 0, .ph 1, .ph 2, .ph 3, .ph 0, .probe, .ph 3, .ph 1, .ph 2]
/-- The run of `ABCDADBC` with the external vertex in line 4 gives its term. -/
theorem term0534 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host11.num line0534 ++ run0534.par_0.ls)) :
      HostLabels) * labelValue d run0534.r_20 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 11) (hostDots 11) d
        (bare 2 [0, 1, 2, 3, 0, 3, 1, 2] 5) :=
  term_of_host_run (M := Host11.products) (v := line0534) (P := run0534.par_0) (T := run0534.table)
    (ps := run0534.parts) (i := 14) (j := 15) (e := 20) (FY := run0534.FY) (FX := run0534.FX)
    (qs := run0534.labels) Host11.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0534.gram_ok
    (by decide +kernel) (by decide +kernel) run0534.reg_zero run0534.tested (by decide +kernel)
    run0534.entry_14 run0534.entry_15 run0534.entry_20 run0534.clean_14 run0534.clean_15
    run0534.labels_tested run0534.labels_ok d

/-- The electron line of the word `DBCDCAAB` with the external vertex in line 2. -/
def line0541 : List Point := [.ph 3, .ph 1, .ph 2, .probe, .ph 3, .ph 2, .ph 0, .ph 0, .ph 1]
/-- The run of `DBCDCAAB` with the external vertex in line 2 gives its term. -/
theorem term0541 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host3.num line0541 ++ run0541.par_0.ls)) :
      HostLabels) * labelValue d run0541.r_6 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 3) (hostDots 3) d
        (bare 2 [3, 1, 2, 3, 2, 0, 0, 1] 3) :=
  term_of_host_run (M := Host3.products) (v := line0541) (P := run0541.par_0) (T := run0541.table)
    (ps := run0541.parts) (i := 3) (j := 4) (e := 6) (FY := run0541.FY) (FX := run0541.FX)
    (qs := run0541.labels) Host3.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0541.gram_ok
    (by decide +kernel) (by decide +kernel) run0541.reg_zero run0541.tested (by decide +kernel)
    run0541.entry_3 run0541.entry_4 run0541.entry_6 run0541.clean_3 run0541.clean_4
    run0541.labels_tested run0541.labels_ok d

/-- The electron line of the word `ABCADCDB` with the external vertex in line 2. -/
def line0544 : List Point := [.ph 0, .ph 1, .ph 2, .probe, .ph 0, .ph 3, .ph 2, .ph 3, .ph 1]
/-- The run of `ABCADCDB` with the external vertex in line 2 gives its term. -/
theorem term0544 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host7.num line0544 ++ run0544.par_0.ls)) :
      HostLabels) * labelValue d run0544.r_13 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 7) (hostDots 7) d
        (bare 2 [0, 1, 2, 0, 3, 2, 3, 1] 3) :=
  term_of_host_run (M := Host7.products) (v := line0544) (P := run0544.par_0) (T := run0544.table)
    (ps := run0544.parts) (i := 8) (j := 9) (e := 13) (FY := run0544.FY) (FX := run0544.FX)
    (qs := run0544.labels) Host7.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0544.gram_ok
    (by decide +kernel) (by decide +kernel) run0544.reg_zero run0544.tested (by decide +kernel)
    run0544.entry_8 run0544.entry_9 run0544.entry_13 run0544.clean_8 run0544.clean_9
    run0544.labels_tested run0544.labels_ok d

/-- The electron line of the word `ABCDACDB` with the external vertex in line 4. -/
def line0546 : List Point := [.ph 0, .ph 1, .ph 2, .ph 3, .ph 0, .probe, .ph 2, .ph 3, .ph 1]
/-- The run of `ABCDACDB` with the external vertex in line 4 gives its term. -/
theorem term0546 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host12.num line0546 ++ run0546.par_0.ls)) :
      HostLabels) * labelValue d run0546.r_19 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 12) (hostDots 12) d
        (bare 2 [0, 1, 2, 3, 0, 2, 3, 1] 5) :=
  term_of_host_run (M := Host12.products) (v := line0546) (P := run0546.par_0) (T := run0546.table)
    (ps := run0546.parts) (i := 13) (j := 14) (e := 19) (FY := run0546.FY) (FX := run0546.FX)
    (qs := run0546.labels) Host12.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0546.gram_ok
    (by decide +kernel) (by decide +kernel) run0546.reg_zero run0546.tested (by decide +kernel)
    run0546.entry_13 run0546.entry_14 run0546.entry_19 run0546.clean_13 run0546.clean_14
    run0546.labels_tested run0546.labels_ok d

end QED.FourLoop.GroupV.SetFive.Runs
