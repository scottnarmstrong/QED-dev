/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.TraceLabels.HostData
public import QED.FourLoop.GroupV.TraceLabels.HostRunTerm
public import QED.FourLoop.GroupV.SetTwo.Runs.Run0864
public import QED.FourLoop.GroupV.SetTwo.Runs.Run0877
public import QED.FourLoop.GroupV.SetTwo.Runs.Run0878
public import QED.FourLoop.GroupV.SetTwo.Runs.Run0879

/-!
# Terms of set two from their runs, part 8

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

/-- The electron line of the word `BACDDACB` with the external vertex in line 1. -/
def line0864 : List Point := [.ph 1, .ph 0, .probe, .ph 2, .ph 3, .ph 3, .ph 0, .ph 2, .ph 1]
/-- The run of `BACDDACB` with the external vertex in line 1 gives its term. -/
theorem term0864 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host13.num line0864 ++ run0864.par_0.ls)) :
      HostLabels) * labelValue d run0864.r_4 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 13) (hostDots 13) d
        (bare 2 [1, 0, 2, 3, 3, 0, 2, 1] 2) :=
  term_of_host_run (M := Host13.products) (v := line0864) (P := run0864.par_0) (T := run0864.table)
    (ps := run0864.parts) (i := 1) (j := 2) (e := 4) (FY := run0864.FY) (FX := run0864.FX)
    (qs := run0864.labels) Host13.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0864.gram_ok
    (by decide +kernel) (by decide +kernel) run0864.reg_zero run0864.tested (by decide +kernel)
    run0864.entry_1 run0864.entry_2 run0864.entry_4 run0864.clean_1 run0864.clean_2
    run0864.labels_tested run0864.labels_ok d

/-- The electron line of the word `CBAADDBC` with the external vertex in line 1. -/
def line0877 : List Point := [.ph 2, .ph 1, .probe, .ph 0, .ph 0, .ph 3, .ph 3, .ph 1, .ph 2]
/-- The run of `CBAADDBC` with the external vertex in line 1 gives its term. -/
theorem term0877 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host5.num line0877 ++ run0877.par_0.ls)) :
      HostLabels) * labelValue d run0877.r_4 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 5) (hostDots 5) d
        (bare 2 [2, 1, 0, 0, 3, 3, 1, 2] 2) :=
  term_of_host_run (M := Host5.products) (v := line0877) (P := run0877.par_0) (T := run0877.table)
    (ps := run0877.parts) (i := 1) (j := 2) (e := 4) (FY := run0877.FY) (FX := run0877.FX)
    (qs := run0877.labels) Host5.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0877.gram_ok
    (by decide +kernel) (by decide +kernel) run0877.reg_zero run0877.tested (by decide +kernel)
    run0877.entry_1 run0877.entry_2 run0877.entry_4 run0877.clean_1 run0877.clean_2
    run0877.labels_tested run0877.labels_ok d

/-- The electron line of the word `CBADADBC` with the external vertex in line 1. -/
def line0878 : List Point := [.ph 2, .ph 1, .probe, .ph 0, .ph 3, .ph 0, .ph 3, .ph 1, .ph 2]
/-- The run of `CBADADBC` with the external vertex in line 1 gives its term. -/
theorem term0878 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host11.num line0878 ++ run0878.par_0.ls)) :
      HostLabels) * labelValue d run0878.r_4 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 11) (hostDots 11) d
        (bare 2 [2, 1, 0, 3, 0, 3, 1, 2] 2) :=
  term_of_host_run (M := Host11.products) (v := line0878) (P := run0878.par_0) (T := run0878.table)
    (ps := run0878.parts) (i := 1) (j := 2) (e := 4) (FY := run0878.FY) (FX := run0878.FX)
    (qs := run0878.labels) Host11.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0878.gram_ok
    (by decide +kernel) (by decide +kernel) run0878.reg_zero run0878.tested (by decide +kernel)
    run0878.entry_1 run0878.entry_2 run0878.entry_4 run0878.clean_1 run0878.clean_2
    run0878.labels_tested run0878.labels_ok d

/-- The electron line of the word `ABCDDCBA` with the external vertex in line 1. -/
def line0879 : List Point := [.ph 0, .ph 1, .probe, .ph 2, .ph 3, .ph 3, .ph 2, .ph 1, .ph 0]
/-- The run of `ABCDDCBA` with the external vertex in line 1 gives its term. -/
theorem term0879 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host8.num line0879 ++ run0879.par_0.ls)) :
      HostLabels) * labelValue d run0879.r_4 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 8) (hostDots 8) d
        (bare 2 [0, 1, 2, 3, 3, 2, 1, 0] 2) :=
  term_of_host_run (M := Host8.products) (v := line0879) (P := run0879.par_0) (T := run0879.table)
    (ps := run0879.parts) (i := 1) (j := 2) (e := 4) (FY := run0879.FY) (FX := run0879.FX)
    (qs := run0879.labels) Host8.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0879.gram_ok
    (by decide +kernel) (by decide +kernel) run0879.reg_zero run0879.tested (by decide +kernel)
    run0879.entry_1 run0879.entry_2 run0879.entry_4 run0879.clean_1 run0879.clean_2
    run0879.labels_tested run0879.labels_ok d

end QED.FourLoop.GroupV.SetTwo.Runs
