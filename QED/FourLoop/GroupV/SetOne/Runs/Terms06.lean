/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.TraceLabels.HostData
public import QED.FourLoop.GroupV.TraceLabels.HostRunTerm
public import QED.FourLoop.GroupV.SetOne.Runs.Run0625
public import QED.FourLoop.GroupV.SetOne.Runs.Run0627
public import QED.FourLoop.GroupV.SetOne.Runs.Run0630
public import QED.FourLoop.GroupV.SetOne.Runs.Run0631
public import QED.FourLoop.GroupV.SetOne.Runs.Run0632
public import QED.FourLoop.GroupV.SetOne.Runs.Run0633
public import QED.FourLoop.GroupV.SetOne.Runs.Run0709
public import QED.FourLoop.GroupV.SetOne.Runs.Run0710
public import QED.FourLoop.GroupV.SetOne.Runs.Run0711
public import QED.FourLoop.GroupV.SetOne.Runs.Run0787

/-!
# Terms of set one from their runs, part 6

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

/-- The electron line of the word `ABCBDADC` with the external vertex in line 0. -/
def line0625 : List Point := [.ph 0, .probe, .ph 1, .ph 2, .ph 1, .ph 3, .ph 0, .ph 3, .ph 2]
/-- The run of `ABCBDADC` with the external vertex in line 0 gives its term. -/
theorem term0625 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host14.num line0625 ++ run0625.par_0.ls)) :
      HostLabels) * labelValue d run0625.r_9 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 14) (hostDots 14) d
        (bare 2 [0, 1, 2, 1, 3, 0, 3, 2] 1) :=
  term_of_host_run (M := Host14.products) (v := line0625) (P := run0625.par_0) (T := run0625.table)
    (ps := run0625.parts) (i := 6) (j := 7) (e := 9) (FY := run0625.FY) (FX := run0625.FX)
    (qs := run0625.labels) Host14.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0625.gram_ok
    (by decide +kernel) (by decide +kernel) run0625.reg_zero run0625.tested (by decide +kernel)
    run0625.entry_6 run0625.entry_7 run0625.entry_9 run0625.clean_6 run0625.clean_7
    run0625.labels_tested run0625.labels_ok d

/-- The electron line of the word `ABCDBADC` with the external vertex in line 0. -/
def line0627 : List Point := [.ph 0, .probe, .ph 1, .ph 2, .ph 3, .ph 1, .ph 0, .ph 3, .ph 2]
/-- The run of `ABCDBADC` with the external vertex in line 0 gives its term. -/
theorem term0627 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host15.num line0627 ++ run0627.par_0.ls)) :
      HostLabels) * labelValue d run0627.r_13 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 15) (hostDots 15) d
        (bare 2 [0, 1, 2, 3, 1, 0, 3, 2] 1) :=
  term_of_host_run (M := Host15.products) (v := line0627) (P := run0627.par_0) (T := run0627.table)
    (ps := run0627.parts) (i := 8) (j := 9) (e := 13) (FY := run0627.FY) (FX := run0627.FX)
    (qs := run0627.labels) Host15.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0627.gram_ok
    (by decide +kernel) (by decide +kernel) run0627.reg_zero run0627.tested (by decide +kernel)
    run0627.entry_8 run0627.entry_9 run0627.entry_13 run0627.clean_8 run0627.clean_9
    run0627.labels_tested run0627.labels_ok d

/-- The electron line of the word `ABCDDABC` with the external vertex in line 0. -/
def line0630 : List Point := [.ph 0, .probe, .ph 1, .ph 2, .ph 3, .ph 3, .ph 0, .ph 1, .ph 2]
/-- The run of `ABCDDABC` with the external vertex in line 0 gives its term. -/
theorem term0630 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host11.num line0630 ++ run0630.par_0.ls)) :
      HostLabels) * labelValue d run0630.r_6 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 11) (hostDots 11) d
        (bare 2 [0, 1, 2, 3, 3, 0, 1, 2] 1) :=
  term_of_host_run (M := Host11.products) (v := line0630) (P := run0630.par_0) (T := run0630.table)
    (ps := run0630.parts) (i := 3) (j := 4) (e := 6) (FY := run0630.FY) (FX := run0630.FX)
    (qs := run0630.labels) Host11.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0630.gram_ok
    (by decide +kernel) (by decide +kernel) run0630.reg_zero run0630.tested (by decide +kernel)
    run0630.entry_3 run0630.entry_4 run0630.entry_6 run0630.clean_3 run0630.clean_4
    run0630.labels_tested run0630.labels_ok d

/-- The electron line of the word `ACBBDADC` with the external vertex in line 0. -/
def line0631 : List Point := [.ph 0, .probe, .ph 2, .ph 1, .ph 1, .ph 3, .ph 0, .ph 3, .ph 2]
/-- The run of `ACBBDADC` with the external vertex in line 0 gives its term. -/
theorem term0631 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host14.num line0631 ++ run0631.par_0.ls)) :
      HostLabels) * labelValue d run0631.r_4 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 14) (hostDots 14) d
        (bare 2 [0, 2, 1, 1, 3, 0, 3, 2] 1) :=
  term_of_host_run (M := Host14.products) (v := line0631) (P := run0631.par_0) (T := run0631.table)
    (ps := run0631.parts) (i := 1) (j := 2) (e := 4) (FY := run0631.FY) (FX := run0631.FX)
    (qs := run0631.labels) Host14.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0631.gram_ok
    (by decide +kernel) (by decide +kernel) run0631.reg_zero run0631.tested (by decide +kernel)
    run0631.entry_1 run0631.entry_2 run0631.entry_4 run0631.clean_1 run0631.clean_2
    run0631.labels_tested run0631.labels_ok d

/-- The electron line of the word `ABCDCADB` with the external vertex in line 0. -/
def line0632 : List Point := [.ph 0, .probe, .ph 1, .ph 2, .ph 3, .ph 2, .ph 0, .ph 3, .ph 1]
/-- The run of `ABCDCADB` with the external vertex in line 0 gives its term. -/
theorem term0632 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host16.num line0632 ++ run0632.par_0.ls)) :
      HostLabels) * labelValue d run0632.r_12 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 16) (hostDots 16) d
        (bare 2 [0, 1, 2, 3, 2, 0, 3, 1] 1) :=
  term_of_host_run (M := Host16.products) (v := line0632) (P := run0632.par_0) (T := run0632.table)
    (ps := run0632.parts) (i := 5) (j := 6) (e := 12) (FY := run0632.FY) (FX := run0632.FX)
    (qs := run0632.labels) Host16.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0632.gram_ok
    (by decide +kernel) (by decide +kernel) run0632.reg_zero run0632.tested (by decide +kernel)
    run0632.entry_5 run0632.entry_6 run0632.entry_12 run0632.clean_5 run0632.clean_6
    run0632.labels_tested run0632.labels_ok d

/-- The electron line of the word `ABCDDACB` with the external vertex in line 0. -/
def line0633 : List Point := [.ph 0, .probe, .ph 1, .ph 2, .ph 3, .ph 3, .ph 0, .ph 2, .ph 1]
/-- The run of `ABCDDACB` with the external vertex in line 0 gives its term. -/
theorem term0633 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host13.num line0633 ++ run0633.par_0.ls)) :
      HostLabels) * labelValue d run0633.r_4 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 13) (hostDots 13) d
        (bare 2 [0, 1, 2, 3, 3, 0, 2, 1] 1) :=
  term_of_host_run (M := Host13.products) (v := line0633) (P := run0633.par_0) (T := run0633.table)
    (ps := run0633.parts) (i := 1) (j := 2) (e := 4) (FY := run0633.FY) (FX := run0633.FX)
    (qs := run0633.labels) Host13.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0633.gram_ok
    (by decide +kernel) (by decide +kernel) run0633.reg_zero run0633.tested (by decide +kernel)
    run0633.entry_1 run0633.entry_2 run0633.entry_4 run0633.clean_1 run0633.clean_2
    run0633.labels_tested run0633.labels_ok d

/-- The electron line of the word `ACBBDDAC` with the external vertex in line 0. -/
def line0709 : List Point := [.ph 0, .probe, .ph 2, .ph 1, .ph 1, .ph 3, .ph 3, .ph 0, .ph 2]
/-- The run of `ACBBDDAC` with the external vertex in line 0 gives its term. -/
theorem term0709 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host14.num line0709 ++ run0709.par_0.ls)) :
      HostLabels) * labelValue d run0709.r_4 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 14) (hostDots 14) d
        (bare 2 [0, 2, 1, 1, 3, 3, 0, 2] 1) :=
  term_of_host_run (M := Host14.products) (v := line0709) (P := run0709.par_0) (T := run0709.table)
    (ps := run0709.parts) (i := 1) (j := 2) (e := 4) (FY := run0709.FY) (FX := run0709.FX)
    (qs := run0709.labels) Host14.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0709.gram_ok
    (by decide +kernel) (by decide +kernel) run0709.reg_zero run0709.tested (by decide +kernel)
    run0709.entry_1 run0709.entry_2 run0709.entry_4 run0709.clean_1 run0709.clean_2
    run0709.labels_tested run0709.labels_ok d

/-- The electron line of the word `ABCDCDAB` with the external vertex in line 0. -/
def line0710 : List Point := [.ph 0, .probe, .ph 1, .ph 2, .ph 3, .ph 2, .ph 3, .ph 0, .ph 1]
/-- The run of `ABCDCDAB` with the external vertex in line 0 gives its term. -/
theorem term0710 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host16.num line0710 ++ run0710.par_0.ls)) :
      HostLabels) * labelValue d run0710.r_4 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 16) (hostDots 16) d
        (bare 2 [0, 1, 2, 3, 2, 3, 0, 1] 1) :=
  term_of_host_run (M := Host16.products) (v := line0710) (P := run0710.par_0) (T := run0710.table)
    (ps := run0710.parts) (i := 1) (j := 2) (e := 4) (FY := run0710.FY) (FX := run0710.FX)
    (qs := run0710.labels) Host16.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0710.gram_ok
    (by decide +kernel) (by decide +kernel) run0710.reg_zero run0710.tested (by decide +kernel)
    run0710.entry_1 run0710.entry_2 run0710.entry_4 run0710.clean_1 run0710.clean_2
    run0710.labels_tested run0710.labels_ok d

/-- The electron line of the word `ABCDDCAB` with the external vertex in line 0. -/
def line0711 : List Point := [.ph 0, .probe, .ph 1, .ph 2, .ph 3, .ph 3, .ph 2, .ph 0, .ph 1]
/-- The run of `ABCDDCAB` with the external vertex in line 0 gives its term. -/
theorem term0711 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host12.num line0711 ++ run0711.par_0.ls)) :
      HostLabels) * labelValue d run0711.r_4 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 12) (hostDots 12) d
        (bare 2 [0, 1, 2, 3, 3, 2, 0, 1] 1) :=
  term_of_host_run (M := Host12.products) (v := line0711) (P := run0711.par_0) (T := run0711.table)
    (ps := run0711.parts) (i := 1) (j := 2) (e := 4) (FY := run0711.FY) (FX := run0711.FX)
    (qs := run0711.labels) Host12.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0711.gram_ok
    (by decide +kernel) (by decide +kernel) run0711.reg_zero run0711.tested (by decide +kernel)
    run0711.entry_1 run0711.entry_2 run0711.entry_4 run0711.clean_1 run0711.clean_2
    run0711.labels_tested run0711.labels_ok d

/-- The electron line of the word `BAACCDDB` with the external vertex in line 0. -/
def line0787 : List Point := [.ph 1, .probe, .ph 0, .ph 0, .ph 2, .ph 2, .ph 3, .ph 3, .ph 1]
/-- The run of `BAACCDDB` with the external vertex in line 0 gives its term. -/
theorem term0787 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host3.num line0787 ++ run0787.par_0.ls)) :
      HostLabels) * labelValue d run0787.r_4 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 3) (hostDots 3) d
        (bare 2 [1, 0, 0, 2, 2, 3, 3, 1] 1) :=
  term_of_host_run (M := Host3.products) (v := line0787) (P := run0787.par_0) (T := run0787.table)
    (ps := run0787.parts) (i := 1) (j := 2) (e := 4) (FY := run0787.FY) (FX := run0787.FX)
    (qs := run0787.labels) Host3.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0787.gram_ok
    (by decide +kernel) (by decide +kernel) run0787.reg_zero run0787.tested (by decide +kernel)
    run0787.entry_1 run0787.entry_2 run0787.entry_4 run0787.clean_1 run0787.clean_2
    run0787.labels_tested run0787.labels_ok d

end QED.FourLoop.GroupV.SetOne.Runs
