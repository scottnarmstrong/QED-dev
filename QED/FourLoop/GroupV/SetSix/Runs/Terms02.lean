/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.TraceLabels.HostData
public import QED.FourLoop.GroupV.TraceLabels.HostRunTerm
public import QED.FourLoop.GroupV.SetSix.Runs.Run0783
public import QED.FourLoop.GroupV.SetSix.Runs.Run0786
public import QED.FourLoop.GroupV.SetSix.Runs.Run0858
public import QED.FourLoop.GroupV.SetSix.Runs.Run0861
public import QED.FourLoop.GroupV.SetSix.Runs.Run0876
public import QED.FourLoop.GroupV.SetSix.Runs.Run0888
public import QED.FourLoop.GroupV.SetSix.Runs.Run0891

/-!
# Terms of set six from their runs, part 2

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

namespace QED.FourLoop.GroupV.SetSix.Runs

/-- The electron line of the word `ABCDCDAB` with the external vertex in line 3. -/
def line0783 : List Point := [.ph 0, .ph 1, .ph 2, .ph 3, .probe, .ph 2, .ph 3, .ph 0, .ph 1]
/-- The run of `ABCDCDAB` with the external vertex in line 3 gives its term. -/
theorem term0783 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host16.num line0783 ++ run0783.par_0.ls)) :
      HostLabels) * labelValue d run0783.r_11 =
      ((64 / (1 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 16) (hostDots 16) d
        (bare 1 [0, 1, 2, 3, 2, 3, 0, 1] 4) :=
  term_of_host_run (M := Host16.products) (v := line0783) (P := run0783.par_0) (T := run0783.table)
    (ps := run0783.parts) (i := 7) (j := 8) (e := 11) (FY := run0783.FY) (FX := run0783.FX)
    (qs := run0783.labels) Host16.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0783.gram_ok
    (by decide +kernel) (by decide +kernel) run0783.reg_zero run0783.tested (by decide +kernel)
    run0783.entry_7 run0783.entry_8 run0783.entry_11 run0783.clean_7 run0783.clean_8
    run0783.labels_tested run0783.labels_ok d

/-- The electron line of the word `ABCDDCAB` with the external vertex in line 3. -/
def line0786 : List Point := [.ph 0, .ph 1, .ph 2, .ph 3, .probe, .ph 3, .ph 2, .ph 0, .ph 1]
/-- The run of `ABCDDCAB` with the external vertex in line 3 gives its term. -/
theorem term0786 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host12.num line0786 ++ run0786.par_0.ls)) :
      HostLabels) * labelValue d run0786.r_10 =
      ((64 / (1 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 12) (hostDots 12) d
        (bare 1 [0, 1, 2, 3, 3, 2, 0, 1] 4) :=
  term_of_host_run (M := Host12.products) (v := line0786) (P := run0786.par_0) (T := run0786.table)
    (ps := run0786.parts) (i := 7) (j := 8) (e := 10) (FY := run0786.FY) (FX := run0786.FX)
    (qs := run0786.labels) Host12.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0786.gram_ok
    (by decide +kernel) (by decide +kernel) run0786.reg_zero run0786.tested (by decide +kernel)
    run0786.entry_7 run0786.entry_8 run0786.entry_10 run0786.clean_7 run0786.clean_8
    run0786.labels_tested run0786.labels_ok d

/-- The electron line of the word `BACDACDB` with the external vertex in line 3. -/
def line0858 : List Point := [.ph 1, .ph 0, .ph 2, .ph 3, .probe, .ph 0, .ph 2, .ph 3, .ph 1]
/-- The run of `BACDACDB` with the external vertex in line 3 gives its term. -/
theorem term0858 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host12.num line0858 ++ run0858.par_0.ls)) :
      HostLabels) * labelValue d run0858.r_16 =
      ((64 / (1 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 12) (hostDots 12) d
        (bare 1 [1, 0, 2, 3, 0, 2, 3, 1] 4) :=
  term_of_host_run (M := Host12.products) (v := line0858) (P := run0858.par_0) (T := run0858.table)
    (ps := run0858.parts) (i := 11) (j := 12) (e := 16) (FY := run0858.FY) (FX := run0858.FX)
    (qs := run0858.labels) Host12.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0858.gram_ok
    (by decide +kernel) (by decide +kernel) run0858.reg_zero run0858.tested (by decide +kernel)
    run0858.entry_11 run0858.entry_12 run0858.entry_16 run0858.clean_11 run0858.clean_12
    run0858.labels_tested run0858.labels_ok d

/-- The electron line of the word `BACDADCB` with the external vertex in line 3. -/
def line0861 : List Point := [.ph 1, .ph 0, .ph 2, .ph 3, .probe, .ph 0, .ph 3, .ph 2, .ph 1]
/-- The run of `BACDADCB` with the external vertex in line 3 gives its term. -/
theorem term0861 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host13.num line0861 ++ run0861.par_0.ls)) :
      HostLabels) * labelValue d run0861.r_14 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 13) (hostDots 13) d
        (bare 2 [1, 0, 2, 3, 0, 3, 2, 1] 4) :=
  term_of_host_run (M := Host13.products) (v := line0861) (P := run0861.par_0) (T := run0861.table)
    (ps := run0861.parts) (i := 9) (j := 10) (e := 14) (FY := run0861.FY) (FX := run0861.FX)
    (qs := run0861.labels) Host13.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0861.gram_ok
    (by decide +kernel) (by decide +kernel) run0861.reg_zero run0861.tested (by decide +kernel)
    run0861.entry_9 run0861.entry_10 run0861.entry_14 run0861.clean_9 run0861.clean_10
    run0861.labels_tested run0861.labels_ok d

/-- The electron line of the word `BACDDACB` with the external vertex in line 3. -/
def line0876 : List Point := [.ph 1, .ph 0, .ph 2, .ph 3, .probe, .ph 3, .ph 0, .ph 2, .ph 1]
/-- The run of `BACDDACB` with the external vertex in line 3 gives its term. -/
theorem term0876 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host13.num line0876 ++ run0876.par_0.ls)) :
      HostLabels) * labelValue d run0876.r_10 =
      ((64 / (1 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 13) (hostDots 13) d
        (bare 1 [1, 0, 2, 3, 3, 0, 2, 1] 4) :=
  term_of_host_run (M := Host13.products) (v := line0876) (P := run0876.par_0) (T := run0876.table)
    (ps := run0876.parts) (i := 7) (j := 8) (e := 10) (FY := run0876.FY) (FX := run0876.FX)
    (qs := run0876.labels) Host13.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0876.gram_ok
    (by decide +kernel) (by decide +kernel) run0876.reg_zero run0876.tested (by decide +kernel)
    run0876.entry_7 run0876.entry_8 run0876.entry_10 run0876.clean_7 run0876.clean_8
    run0876.labels_tested run0876.labels_ok d

/-- The electron line of the word `CBADADBC` with the external vertex in line 3. -/
def line0888 : List Point := [.ph 2, .ph 1, .ph 0, .ph 3, .probe, .ph 0, .ph 3, .ph 1, .ph 2]
/-- The run of `CBADADBC` with the external vertex in line 3 gives its term. -/
theorem term0888 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host11.num line0888 ++ run0888.par_0.ls)) :
      HostLabels) * labelValue d run0888.r_9 =
      ((64 / (1 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 11) (hostDots 11) d
        (bare 1 [2, 1, 0, 3, 0, 3, 1, 2] 4) :=
  term_of_host_run (M := Host11.products) (v := line0888) (P := run0888.par_0) (T := run0888.table)
    (ps := run0888.parts) (i := 5) (j := 6) (e := 9) (FY := run0888.FY) (FX := run0888.FX)
    (qs := run0888.labels) Host11.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0888.gram_ok
    (by decide +kernel) (by decide +kernel) run0888.reg_zero run0888.tested (by decide +kernel)
    run0888.entry_5 run0888.entry_6 run0888.entry_9 run0888.clean_5 run0888.clean_6
    run0888.labels_tested run0888.labels_ok d

/-- The electron line of the word `ABCDDCBA` with the external vertex in line 3. -/
def line0891 : List Point := [.ph 0, .ph 1, .ph 2, .ph 3, .probe, .ph 3, .ph 2, .ph 1, .ph 0]
/-- The run of `ABCDDCBA` with the external vertex in line 3 gives its term. -/
theorem term0891 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host8.num line0891 ++ run0891.par_0.ls)) :
      HostLabels) * labelValue d run0891.r_6 =
      ((64 / (1 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 8) (hostDots 8) d
        (bare 1 [0, 1, 2, 3, 3, 2, 1, 0] 4) :=
  term_of_host_run (M := Host8.products) (v := line0891) (P := run0891.par_0) (T := run0891.table)
    (ps := run0891.parts) (i := 3) (j := 4) (e := 6) (FY := run0891.FY) (FX := run0891.FX)
    (qs := run0891.labels) Host8.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0891.gram_ok
    (by decide +kernel) (by decide +kernel) run0891.reg_zero run0891.tested (by decide +kernel)
    run0891.entry_3 run0891.entry_4 run0891.entry_6 run0891.clean_3 run0891.clean_4
    run0891.labels_tested run0891.labels_ok d

end QED.FourLoop.GroupV.SetSix.Runs
