/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.TraceLabels.HostData
public import QED.FourLoop.GroupV.TraceLabels.HostRunTerm
public import QED.FourLoop.GroupV.SetTwo.Runs.Run0441
public import QED.FourLoop.GroupV.SetTwo.Runs.Run0447
public import QED.FourLoop.GroupV.SetTwo.Runs.Run0448
public import QED.FourLoop.GroupV.SetTwo.Runs.Run0449
public import QED.FourLoop.GroupV.SetTwo.Runs.Run0457
public import QED.FourLoop.GroupV.SetTwo.Runs.Run0458
public import QED.FourLoop.GroupV.SetTwo.Runs.Run0459
public import QED.FourLoop.GroupV.SetTwo.Runs.Run0467
public import QED.FourLoop.GroupV.SetTwo.Runs.Run0469
public import QED.FourLoop.GroupV.SetTwo.Runs.Run0470

/-!
# Terms of set two from their runs, part 2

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

/-- The electron line of the word `ABACBDDC` with the external vertex in line 1. -/
def line0441 : List Point := [.ph 0, .ph 1, .probe, .ph 0, .ph 2, .ph 1, .ph 3, .ph 3, .ph 2]
/-- The run of `ABACBDDC` with the external vertex in line 1 gives its term. -/
theorem term0441 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host0.num line0441 ++ run0441.par_0.ls)) :
      HostLabels) * labelValue d run0441.r_4 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 0) (hostDots 0) d
        (bare 2 [0, 1, 0, 2, 1, 3, 3, 2] 2) :=
  term_of_host_run (M := Host0.products) (v := line0441) (P := run0441.par_0) (T := run0441.table)
    (ps := run0441.parts) (i := 1) (j := 2) (e := 4) (FY := run0441.FY) (FX := run0441.FX)
    (qs := run0441.labels) Host0.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0441.gram_ok
    (by decide +kernel) (by decide +kernel) run0441.reg_zero run0441.tested (by decide +kernel)
    run0441.entry_1 run0441.entry_2 run0441.entry_4 run0441.clean_1 run0441.clean_2
    run0441.labels_tested run0441.labels_ok d

/-- The electron line of the word `ABCADBDC` with the external vertex in line 5. -/
def line0447 : List Point := [.ph 0, .ph 1, .ph 2, .ph 0, .ph 3, .ph 1, .probe, .ph 3, .ph 2]
/-- The run of `ABCADBDC` with the external vertex in line 5 gives its term. -/
theorem term0447 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host5.num line0447 ++ run0447.par_0.ls)) :
      HostLabels) * labelValue d run0447.r_18 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 5) (hostDots 5) d
        (bare 2 [0, 1, 2, 0, 3, 1, 3, 2] 6) :=
  term_of_host_run (M := Host5.products) (v := line0447) (P := run0447.par_0) (T := run0447.table)
    (ps := run0447.parts) (i := 13) (j := 14) (e := 18) (FY := run0447.FY) (FX := run0447.FX)
    (qs := run0447.labels) Host5.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0447.gram_ok
    (by decide +kernel) (by decide +kernel) run0447.reg_zero run0447.tested (by decide +kernel)
    run0447.entry_13 run0447.entry_14 run0447.entry_18 run0447.clean_13 run0447.clean_14
    run0447.labels_tested run0447.labels_ok d

/-- The electron line of the word `ABACDBCD` with the external vertex in line 1. -/
def line0448 : List Point := [.ph 0, .ph 1, .probe, .ph 0, .ph 2, .ph 3, .ph 1, .ph 2, .ph 3]
/-- The run of `ABACDBCD` with the external vertex in line 1 gives its term. -/
theorem term0448 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host1.num line0448 ++ run0448.par_0.ls)) :
      HostLabels) * labelValue d run0448.r_11 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 1) (hostDots 1) d
        (bare 2 [0, 1, 0, 2, 3, 1, 2, 3] 2) :=
  term_of_host_run (M := Host1.products) (v := line0448) (P := run0448.par_0) (T := run0448.table)
    (ps := run0448.parts) (i := 6) (j := 7) (e := 11) (FY := run0448.FY) (FX := run0448.FX)
    (qs := run0448.labels) Host1.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0448.gram_ok
    (by decide +kernel) (by decide +kernel) run0448.reg_zero run0448.tested (by decide +kernel)
    run0448.entry_6 run0448.entry_7 run0448.entry_11 run0448.clean_6 run0448.clean_7
    run0448.labels_tested run0448.labels_ok d

/-- The electron line of the word `ABACDBDC` with the external vertex in line 1. -/
def line0449 : List Point := [.ph 0, .ph 1, .probe, .ph 0, .ph 2, .ph 3, .ph 1, .ph 3, .ph 2]
/-- The run of `ABACDBDC` with the external vertex in line 1 gives its term. -/
theorem term0449 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host2.num line0449 ++ run0449.par_0.ls)) :
      HostLabels) * labelValue d run0449.r_11 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 2) (hostDots 2) d
        (bare 2 [0, 1, 0, 2, 3, 1, 3, 2] 2) :=
  term_of_host_run (M := Host2.products) (v := line0449) (P := run0449.par_0) (T := run0449.table)
    (ps := run0449.parts) (i := 6) (j := 7) (e := 11) (FY := run0449.FY) (FX := run0449.FX)
    (qs := run0449.labels) Host2.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0449.gram_ok
    (by decide +kernel) (by decide +kernel) run0449.reg_zero run0449.tested (by decide +kernel)
    run0449.entry_6 run0449.entry_7 run0449.entry_11 run0449.clean_6 run0449.clean_7
    run0449.labels_tested run0449.labels_ok d

/-- The electron line of the word `ABACCDBD` with the external vertex in line 1. -/
def line0457 : List Point := [.ph 0, .ph 1, .probe, .ph 0, .ph 2, .ph 2, .ph 3, .ph 1, .ph 3]
/-- The run of `ABACCDBD` with the external vertex in line 1 gives its term. -/
theorem term0457 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host3.num line0457 ++ run0457.par_0.ls)) :
      HostLabels) * labelValue d run0457.r_4 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 3) (hostDots 3) d
        (bare 2 [0, 1, 0, 2, 2, 3, 1, 3] 2) :=
  term_of_host_run (M := Host3.products) (v := line0457) (P := run0457.par_0) (T := run0457.table)
    (ps := run0457.parts) (i := 1) (j := 2) (e := 4) (FY := run0457.FY) (FX := run0457.FX)
    (qs := run0457.labels) Host3.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0457.gram_ok
    (by decide +kernel) (by decide +kernel) run0457.reg_zero run0457.tested (by decide +kernel)
    run0457.entry_1 run0457.entry_2 run0457.entry_4 run0457.clean_1 run0457.clean_2
    run0457.labels_tested run0457.labels_ok d

/-- The electron line of the word `ABACDCBD` with the external vertex in line 1. -/
def line0458 : List Point := [.ph 0, .ph 1, .probe, .ph 0, .ph 2, .ph 3, .ph 2, .ph 1, .ph 3]
/-- The run of `ABACDCBD` with the external vertex in line 1 gives its term. -/
theorem term0458 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host3.num line0458 ++ run0458.par_0.ls)) :
      HostLabels) * labelValue d run0458.r_8 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 3) (hostDots 3) d
        (bare 2 [0, 1, 0, 2, 3, 2, 1, 3] 2) :=
  term_of_host_run (M := Host3.products) (v := line0458) (P := run0458.par_0) (T := run0458.table)
    (ps := run0458.parts) (i := 5) (j := 6) (e := 8) (FY := run0458.FY) (FX := run0458.FX)
    (qs := run0458.labels) Host3.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0458.gram_ok
    (by decide +kernel) (by decide +kernel) run0458.reg_zero run0458.tested (by decide +kernel)
    run0458.entry_5 run0458.entry_6 run0458.entry_8 run0458.clean_5 run0458.clean_6
    run0458.labels_tested run0458.labels_ok d

/-- The electron line of the word `ABACDDBC` with the external vertex in line 1. -/
def line0459 : List Point := [.ph 0, .ph 1, .probe, .ph 0, .ph 2, .ph 3, .ph 3, .ph 1, .ph 2]
/-- The run of `ABACDDBC` with the external vertex in line 1 gives its term. -/
theorem term0459 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host2.num line0459 ++ run0459.par_0.ls)) :
      HostLabels) * labelValue d run0459.r_4 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 2) (hostDots 2) d
        (bare 2 [0, 1, 0, 2, 3, 3, 1, 2] 2) :=
  term_of_host_run (M := Host2.products) (v := line0459) (P := run0459.par_0) (T := run0459.table)
    (ps := run0459.parts) (i := 1) (j := 2) (e := 4) (FY := run0459.FY) (FX := run0459.FX)
    (qs := run0459.labels) Host2.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0459.gram_ok
    (by decide +kernel) (by decide +kernel) run0459.reg_zero run0459.tested (by decide +kernel)
    run0459.entry_1 run0459.entry_2 run0459.entry_4 run0459.clean_1 run0459.clean_2
    run0459.labels_tested run0459.labels_ok d

/-- The electron line of the word `ABCADDBC` with the external vertex in line 5. -/
def line0467 : List Point := [.ph 0, .ph 1, .ph 2, .ph 0, .ph 3, .ph 3, .probe, .ph 1, .ph 2]
/-- The run of `ABCADDBC` with the external vertex in line 5 gives its term. -/
theorem term0467 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host5.num line0467 ++ run0467.par_0.ls)) :
      HostLabels) * labelValue d run0467.r_6 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 5) (hostDots 5) d
        (bare 2 [0, 1, 2, 0, 3, 3, 1, 2] 6) :=
  term_of_host_run (M := Host5.products) (v := line0467) (P := run0467.par_0) (T := run0467.table)
    (ps := run0467.parts) (i := 3) (j := 4) (e := 6) (FY := run0467.FY) (FX := run0467.FX)
    (qs := run0467.labels) Host5.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0467.gram_ok
    (by decide +kernel) (by decide +kernel) run0467.reg_zero run0467.tested (by decide +kernel)
    run0467.entry_3 run0467.entry_4 run0467.entry_6 run0467.clean_3 run0467.clean_4
    run0467.labels_tested run0467.labels_ok d

/-- The electron line of the word `ABACCDDB` with the external vertex in line 1. -/
def line0469 : List Point := [.ph 0, .ph 1, .probe, .ph 0, .ph 2, .ph 2, .ph 3, .ph 3, .ph 1]
/-- The run of `ABACCDDB` with the external vertex in line 1 gives its term. -/
theorem term0469 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host3.num line0469 ++ run0469.par_0.ls)) :
      HostLabels) * labelValue d run0469.r_4 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 3) (hostDots 3) d
        (bare 2 [0, 1, 0, 2, 2, 3, 3, 1] 2) :=
  term_of_host_run (M := Host3.products) (v := line0469) (P := run0469.par_0) (T := run0469.table)
    (ps := run0469.parts) (i := 1) (j := 2) (e := 4) (FY := run0469.FY) (FX := run0469.FX)
    (qs := run0469.labels) Host3.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0469.gram_ok
    (by decide +kernel) (by decide +kernel) run0469.reg_zero run0469.tested (by decide +kernel)
    run0469.entry_1 run0469.entry_2 run0469.entry_4 run0469.clean_1 run0469.clean_2
    run0469.labels_tested run0469.labels_ok d

/-- The electron line of the word `ABACDCDB` with the external vertex in line 1. -/
def line0470 : List Point := [.ph 0, .ph 1, .probe, .ph 0, .ph 2, .ph 3, .ph 2, .ph 3, .ph 1]
/-- The run of `ABACDCDB` with the external vertex in line 1 gives its term. -/
theorem term0470 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host3.num line0470 ++ run0470.par_0.ls)) :
      HostLabels) * labelValue d run0470.r_4 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 3) (hostDots 3) d
        (bare 2 [0, 1, 0, 2, 3, 2, 3, 1] 2) :=
  term_of_host_run (M := Host3.products) (v := line0470) (P := run0470.par_0) (T := run0470.table)
    (ps := run0470.parts) (i := 1) (j := 2) (e := 4) (FY := run0470.FY) (FX := run0470.FX)
    (qs := run0470.labels) Host3.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0470.gram_ok
    (by decide +kernel) (by decide +kernel) run0470.reg_zero run0470.tested (by decide +kernel)
    run0470.entry_1 run0470.entry_2 run0470.entry_4 run0470.clean_1 run0470.clean_2
    run0470.labels_tested run0470.labels_ok d

end QED.FourLoop.GroupV.SetTwo.Runs
