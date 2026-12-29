/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.TraceLabels.HostData
public import QED.FourLoop.GroupV.TraceLabels.HostRunTerm
public import QED.FourLoop.GroupV.SetFive.Runs.Run0874
public import QED.FourLoop.GroupV.SetFive.Runs.Run0883
public import QED.FourLoop.GroupV.SetFive.Runs.Run0886
public import QED.FourLoop.GroupV.SetFive.Runs.Run0889

/-!
# Terms of set five from their runs, part 6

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

/-- The electron line of the word `BACDDACB` with the external vertex in line 2. -/
def line0874 : List Point := [.ph 1, .ph 0, .ph 2, .probe, .ph 3, .ph 3, .ph 0, .ph 2, .ph 1]
/-- The run of `BACDDACB` with the external vertex in line 2 gives its term. -/
theorem term0874 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host13.num line0874 ++ run0874.par_0.ls)) :
      HostLabels) * labelValue d run0874.r_6 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 13) (hostDots 13) d
        (bare 2 [1, 0, 2, 3, 3, 0, 2, 1] 3) :=
  term_of_host_run (M := Host13.products) (v := line0874) (P := run0874.par_0) (T := run0874.table)
    (ps := run0874.parts) (i := 3) (j := 4) (e := 6) (FY := run0874.FY) (FX := run0874.FX)
    (qs := run0874.labels) Host13.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0874.gram_ok
    (by decide +kernel) (by decide +kernel) run0874.reg_zero run0874.tested (by decide +kernel)
    run0874.entry_3 run0874.entry_4 run0874.entry_6 run0874.clean_3 run0874.clean_4
    run0874.labels_tested run0874.labels_ok d

/-- The electron line of the word `CBAADDBC` with the external vertex in line 2. -/
def line0883 : List Point := [.ph 2, .ph 1, .ph 0, .probe, .ph 0, .ph 3, .ph 3, .ph 1, .ph 2]
/-- The run of `CBAADDBC` with the external vertex in line 2 gives its term. -/
theorem term0883 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host5.num line0883 ++ run0883.par_0.ls)) :
      HostLabels) * labelValue d run0883.r_4 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 5) (hostDots 5) d
        (bare 2 [2, 1, 0, 0, 3, 3, 1, 2] 3) :=
  term_of_host_run (M := Host5.products) (v := line0883) (P := run0883.par_0) (T := run0883.table)
    (ps := run0883.parts) (i := 1) (j := 2) (e := 4) (FY := run0883.FY) (FX := run0883.FX)
    (qs := run0883.labels) Host5.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0883.gram_ok
    (by decide +kernel) (by decide +kernel) run0883.reg_zero run0883.tested (by decide +kernel)
    run0883.entry_1 run0883.entry_2 run0883.entry_4 run0883.clean_1 run0883.clean_2
    run0883.labels_tested run0883.labels_ok d

/-- The electron line of the word `CBADADBC` with the external vertex in line 2. -/
def line0886 : List Point := [.ph 2, .ph 1, .ph 0, .probe, .ph 3, .ph 0, .ph 3, .ph 1, .ph 2]
/-- The run of `CBADADBC` with the external vertex in line 2 gives its term. -/
theorem term0886 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host11.num line0886 ++ run0886.par_0.ls)) :
      HostLabels) * labelValue d run0886.r_6 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 11) (hostDots 11) d
        (bare 2 [2, 1, 0, 3, 0, 3, 1, 2] 3) :=
  term_of_host_run (M := Host11.products) (v := line0886) (P := run0886.par_0) (T := run0886.table)
    (ps := run0886.parts) (i := 3) (j := 4) (e := 6) (FY := run0886.FY) (FX := run0886.FX)
    (qs := run0886.labels) Host11.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0886.gram_ok
    (by decide +kernel) (by decide +kernel) run0886.reg_zero run0886.tested (by decide +kernel)
    run0886.entry_3 run0886.entry_4 run0886.entry_6 run0886.clean_3 run0886.clean_4
    run0886.labels_tested run0886.labels_ok d

/-- The electron line of the word `ABCDDCBA` with the external vertex in line 2. -/
def line0889 : List Point := [.ph 0, .ph 1, .ph 2, .probe, .ph 3, .ph 3, .ph 2, .ph 1, .ph 0]
/-- The run of `ABCDDCBA` with the external vertex in line 2 gives its term. -/
theorem term0889 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host8.num line0889 ++ run0889.par_0.ls)) :
      HostLabels) * labelValue d run0889.r_4 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 8) (hostDots 8) d
        (bare 2 [0, 1, 2, 3, 3, 2, 1, 0] 3) :=
  term_of_host_run (M := Host8.products) (v := line0889) (P := run0889.par_0) (T := run0889.table)
    (ps := run0889.parts) (i := 1) (j := 2) (e := 4) (FY := run0889.FY) (FX := run0889.FX)
    (qs := run0889.labels) Host8.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0889.gram_ok
    (by decide +kernel) (by decide +kernel) run0889.reg_zero run0889.tested (by decide +kernel)
    run0889.entry_1 run0889.entry_2 run0889.entry_4 run0889.clean_1 run0889.clean_2
    run0889.labels_tested run0889.labels_ok d

end QED.FourLoop.GroupV.SetFive.Runs
