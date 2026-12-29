/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.TraceLabels.HostData
public import QED.FourLoop.GroupV.TraceLabels.HostRunTerm
public import QED.FourLoop.GroupV.SetTwo.Runs.Run0653
public import QED.FourLoop.GroupV.SetTwo.Runs.Run0662
public import QED.FourLoop.GroupV.SetTwo.Runs.Run0672
public import QED.FourLoop.GroupV.SetTwo.Runs.Run0682
public import QED.FourLoop.GroupV.SetTwo.Runs.Run0683
public import QED.FourLoop.GroupV.SetTwo.Runs.Run0684
public import QED.FourLoop.GroupV.SetTwo.Runs.Run0772
public import QED.FourLoop.GroupV.SetTwo.Runs.Run0773
public import QED.FourLoop.GroupV.SetTwo.Runs.Run0774
public import QED.FourLoop.GroupV.SetTwo.Runs.Run0810

/-!
# Terms of set two from their runs, part 6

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

/-- The electron line of the word `ABCBDADC` with the external vertex in line 1. -/
def line0653 : List Point := [.ph 0, .ph 1, .probe, .ph 2, .ph 1, .ph 3, .ph 0, .ph 3, .ph 2]
/-- The run of `ABCBDADC` with the external vertex in line 1 gives its term. -/
theorem term0653 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host14.num line0653 ++ run0653.par_0.ls)) :
      HostLabels) * labelValue d run0653.r_14 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 14) (hostDots 14) d
        (bare 2 [0, 1, 2, 1, 3, 0, 3, 2] 2) :=
  term_of_host_run (M := Host14.products) (v := line0653) (P := run0653.par_0) (T := run0653.table)
    (ps := run0653.parts) (i := 8) (j := 9) (e := 14) (FY := run0653.FY) (FX := run0653.FX)
    (qs := run0653.labels) Host14.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0653.gram_ok
    (by decide +kernel) (by decide +kernel) run0653.reg_zero run0653.tested (by decide +kernel)
    run0653.entry_8 run0653.entry_9 run0653.entry_14 run0653.clean_8 run0653.clean_9
    run0653.labels_tested run0653.labels_ok d

/-- The electron line of the word `ABCDBADC` with the external vertex in line 1. -/
def line0662 : List Point := [.ph 0, .ph 1, .probe, .ph 2, .ph 3, .ph 1, .ph 0, .ph 3, .ph 2]
/-- The run of `ABCDBADC` with the external vertex in line 1 gives its term. -/
theorem term0662 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host15.num line0662 ++ run0662.par_0.ls)) :
      HostLabels) * labelValue d run0662.r_16 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 15) (hostDots 15) d
        (bare 2 [0, 1, 2, 3, 1, 0, 3, 2] 2) :=
  term_of_host_run (M := Host15.products) (v := line0662) (P := run0662.par_0) (T := run0662.table)
    (ps := run0662.parts) (i := 11) (j := 12) (e := 16) (FY := run0662.FY) (FX := run0662.FX)
    (qs := run0662.labels) Host15.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0662.gram_ok
    (by decide +kernel) (by decide +kernel) run0662.reg_zero run0662.tested (by decide +kernel)
    run0662.entry_11 run0662.entry_12 run0662.entry_16 run0662.clean_11 run0662.clean_12
    run0662.labels_tested run0662.labels_ok d

/-- The electron line of the word `ABCDDABC` with the external vertex in line 1. -/
def line0672 : List Point := [.ph 0, .ph 1, .probe, .ph 2, .ph 3, .ph 3, .ph 0, .ph 1, .ph 2]
/-- The run of `ABCDDABC` with the external vertex in line 1 gives its term. -/
theorem term0672 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host11.num line0672 ++ run0672.par_0.ls)) :
      HostLabels) * labelValue d run0672.r_10 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 11) (hostDots 11) d
        (bare 2 [0, 1, 2, 3, 3, 0, 1, 2] 2) :=
  term_of_host_run (M := Host11.products) (v := line0672) (P := run0672.par_0) (T := run0672.table)
    (ps := run0672.parts) (i := 3) (j := 4) (e := 10) (FY := run0672.FY) (FX := run0672.FX)
    (qs := run0672.labels) Host11.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0672.gram_ok
    (by decide +kernel) (by decide +kernel) run0672.reg_zero run0672.tested (by decide +kernel)
    run0672.entry_3 run0672.entry_4 run0672.entry_10 run0672.clean_3 run0672.clean_4
    run0672.labels_tested run0672.labels_ok d

/-- The electron line of the word `ACBBDADC` with the external vertex in line 1. -/
def line0682 : List Point := [.ph 0, .ph 2, .probe, .ph 1, .ph 1, .ph 3, .ph 0, .ph 3, .ph 2]
/-- The run of `ACBBDADC` with the external vertex in line 1 gives its term. -/
theorem term0682 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host14.num line0682 ++ run0682.par_0.ls)) :
      HostLabels) * labelValue d run0682.r_6 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 14) (hostDots 14) d
        (bare 2 [0, 2, 1, 1, 3, 0, 3, 2] 2) :=
  term_of_host_run (M := Host14.products) (v := line0682) (P := run0682.par_0) (T := run0682.table)
    (ps := run0682.parts) (i := 3) (j := 4) (e := 6) (FY := run0682.FY) (FX := run0682.FX)
    (qs := run0682.labels) Host14.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0682.gram_ok
    (by decide +kernel) (by decide +kernel) run0682.reg_zero run0682.tested (by decide +kernel)
    run0682.entry_3 run0682.entry_4 run0682.entry_6 run0682.clean_3 run0682.clean_4
    run0682.labels_tested run0682.labels_ok d

/-- The electron line of the word `ABCDCADB` with the external vertex in line 1. -/
def line0683 : List Point := [.ph 0, .ph 1, .probe, .ph 2, .ph 3, .ph 2, .ph 0, .ph 3, .ph 1]
/-- The run of `ABCDCADB` with the external vertex in line 1 gives its term. -/
theorem term0683 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host16.num line0683 ++ run0683.par_0.ls)) :
      HostLabels) * labelValue d run0683.r_11 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 16) (hostDots 16) d
        (bare 2 [0, 1, 2, 3, 2, 0, 3, 1] 2) :=
  term_of_host_run (M := Host16.products) (v := line0683) (P := run0683.par_0) (T := run0683.table)
    (ps := run0683.parts) (i := 6) (j := 7) (e := 11) (FY := run0683.FY) (FX := run0683.FX)
    (qs := run0683.labels) Host16.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0683.gram_ok
    (by decide +kernel) (by decide +kernel) run0683.reg_zero run0683.tested (by decide +kernel)
    run0683.entry_6 run0683.entry_7 run0683.entry_11 run0683.clean_6 run0683.clean_7
    run0683.labels_tested run0683.labels_ok d

/-- The electron line of the word `ABCDDACB` with the external vertex in line 1. -/
def line0684 : List Point := [.ph 0, .ph 1, .probe, .ph 2, .ph 3, .ph 3, .ph 0, .ph 2, .ph 1]
/-- The run of `ABCDDACB` with the external vertex in line 1 gives its term. -/
theorem term0684 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host13.num line0684 ++ run0684.par_0.ls)) :
      HostLabels) * labelValue d run0684.r_6 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 13) (hostDots 13) d
        (bare 2 [0, 1, 2, 3, 3, 0, 2, 1] 2) :=
  term_of_host_run (M := Host13.products) (v := line0684) (P := run0684.par_0) (T := run0684.table)
    (ps := run0684.parts) (i := 3) (j := 4) (e := 6) (FY := run0684.FY) (FX := run0684.FX)
    (qs := run0684.labels) Host13.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0684.gram_ok
    (by decide +kernel) (by decide +kernel) run0684.reg_zero run0684.tested (by decide +kernel)
    run0684.entry_3 run0684.entry_4 run0684.entry_6 run0684.clean_3 run0684.clean_4
    run0684.labels_tested run0684.labels_ok d

/-- The electron line of the word `ACBBDDAC` with the external vertex in line 1. -/
def line0772 : List Point := [.ph 0, .ph 2, .probe, .ph 1, .ph 1, .ph 3, .ph 3, .ph 0, .ph 2]
/-- The run of `ACBBDDAC` with the external vertex in line 1 gives its term. -/
theorem term0772 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host14.num line0772 ++ run0772.par_0.ls)) :
      HostLabels) * labelValue d run0772.r_4 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 14) (hostDots 14) d
        (bare 2 [0, 2, 1, 1, 3, 3, 0, 2] 2) :=
  term_of_host_run (M := Host14.products) (v := line0772) (P := run0772.par_0) (T := run0772.table)
    (ps := run0772.parts) (i := 1) (j := 2) (e := 4) (FY := run0772.FY) (FX := run0772.FX)
    (qs := run0772.labels) Host14.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0772.gram_ok
    (by decide +kernel) (by decide +kernel) run0772.reg_zero run0772.tested (by decide +kernel)
    run0772.entry_1 run0772.entry_2 run0772.entry_4 run0772.clean_1 run0772.clean_2
    run0772.labels_tested run0772.labels_ok d

/-- The electron line of the word `ABCDCDAB` with the external vertex in line 1. -/
def line0773 : List Point := [.ph 0, .ph 1, .probe, .ph 2, .ph 3, .ph 2, .ph 3, .ph 0, .ph 1]
/-- The run of `ABCDCDAB` with the external vertex in line 1 gives its term. -/
theorem term0773 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host16.num line0773 ++ run0773.par_0.ls)) :
      HostLabels) * labelValue d run0773.r_6 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 16) (hostDots 16) d
        (bare 2 [0, 1, 2, 3, 2, 3, 0, 1] 2) :=
  term_of_host_run (M := Host16.products) (v := line0773) (P := run0773.par_0) (T := run0773.table)
    (ps := run0773.parts) (i := 3) (j := 4) (e := 6) (FY := run0773.FY) (FX := run0773.FX)
    (qs := run0773.labels) Host16.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0773.gram_ok
    (by decide +kernel) (by decide +kernel) run0773.reg_zero run0773.tested (by decide +kernel)
    run0773.entry_3 run0773.entry_4 run0773.entry_6 run0773.clean_3 run0773.clean_4
    run0773.labels_tested run0773.labels_ok d

/-- The electron line of the word `ABCDDCAB` with the external vertex in line 1. -/
def line0774 : List Point := [.ph 0, .ph 1, .probe, .ph 2, .ph 3, .ph 3, .ph 2, .ph 0, .ph 1]
/-- The run of `ABCDDCAB` with the external vertex in line 1 gives its term. -/
theorem term0774 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host12.num line0774 ++ run0774.par_0.ls)) :
      HostLabels) * labelValue d run0774.r_4 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 12) (hostDots 12) d
        (bare 2 [0, 1, 2, 3, 3, 2, 0, 1] 2) :=
  term_of_host_run (M := Host12.products) (v := line0774) (P := run0774.par_0) (T := run0774.table)
    (ps := run0774.parts) (i := 1) (j := 2) (e := 4) (FY := run0774.FY) (FX := run0774.FX)
    (qs := run0774.labels) Host12.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0774.gram_ok
    (by decide +kernel) (by decide +kernel) run0774.reg_zero run0774.tested (by decide +kernel)
    run0774.entry_1 run0774.entry_2 run0774.entry_4 run0774.clean_1 run0774.clean_2
    run0774.labels_tested run0774.labels_ok d

/-- The electron line of the word `BAACDCDB` with the external vertex in line 5. -/
def line0810 : List Point := [.ph 1, .ph 0, .ph 0, .ph 2, .ph 3, .ph 2, .probe, .ph 3, .ph 1]
/-- The run of `BAACDCDB` with the external vertex in line 5 gives its term. -/
theorem term0810 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host3.num line0810 ++ run0810.par_0.ls)) :
      HostLabels) * labelValue d run0810.r_4 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 3) (hostDots 3) d
        (bare 2 [1, 0, 0, 2, 3, 2, 3, 1] 6) :=
  term_of_host_run (M := Host3.products) (v := line0810) (P := run0810.par_0) (T := run0810.table)
    (ps := run0810.parts) (i := 1) (j := 2) (e := 4) (FY := run0810.FY) (FX := run0810.FX)
    (qs := run0810.labels) Host3.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0810.gram_ok
    (by decide +kernel) (by decide +kernel) run0810.reg_zero run0810.tested (by decide +kernel)
    run0810.entry_1 run0810.entry_2 run0810.entry_4 run0810.clean_1 run0810.clean_2
    run0810.labels_tested run0810.labels_ok d

end QED.FourLoop.GroupV.SetTwo.Runs
