/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.TraceLabels.HostData
public import QED.FourLoop.GroupV.TraceLabels.HostRunTerm
public import QED.FourLoop.GroupV.SetTwo.Runs.Run0586
public import QED.FourLoop.GroupV.SetTwo.Runs.Run0587
public import QED.FourLoop.GroupV.SetTwo.Runs.Run0596
public import QED.FourLoop.GroupV.SetTwo.Runs.Run0597
public import QED.FourLoop.GroupV.SetTwo.Runs.Run0607
public import QED.FourLoop.GroupV.SetTwo.Runs.Run0608
public import QED.FourLoop.GroupV.SetTwo.Runs.Run0609
public import QED.FourLoop.GroupV.SetTwo.Runs.Run0612
public import QED.FourLoop.GroupV.SetTwo.Runs.Run0615
public import QED.FourLoop.GroupV.SetTwo.Runs.Run0620

/-!
# Terms of set two from their runs, part 5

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

/-- The electron line of the word `ABCDABCD` with the external vertex in line 1. -/
def line0586 : List Point := [.ph 0, .ph 1, .probe, .ph 2, .ph 3, .ph 0, .ph 1, .ph 2, .ph 3]
/-- The run of `ABCDABCD` with the external vertex in line 1 gives its term. -/
theorem term0586 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host8.num line0586 ++ run0586.par_0.ls)) :
      HostLabels) * labelValue d run0586.r_18 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 8) (hostDots 8) d
        (bare 2 [0, 1, 2, 3, 0, 1, 2, 3] 2) :=
  term_of_host_run (M := Host8.products) (v := line0586) (P := run0586.par_0) (T := run0586.table)
    (ps := run0586.parts) (i := 11) (j := 12) (e := 18) (FY := run0586.FY) (FX := run0586.FX)
    (qs := run0586.labels) Host8.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0586.gram_ok
    (by decide +kernel) (by decide +kernel) run0586.reg_zero run0586.tested (by decide +kernel)
    run0586.entry_11 run0586.entry_12 run0586.entry_18 run0586.clean_11 run0586.clean_12
    run0586.labels_tested run0586.labels_ok d

/-- The electron line of the word `ABCDABDC` with the external vertex in line 1. -/
def line0587 : List Point := [.ph 0, .ph 1, .probe, .ph 2, .ph 3, .ph 0, .ph 1, .ph 3, .ph 2]
/-- The run of `ABCDABDC` with the external vertex in line 1 gives its term. -/
theorem term0587 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host9.num line0587 ++ run0587.par_0.ls)) :
      HostLabels) * labelValue d run0587.r_16 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 9) (hostDots 9) d
        (bare 2 [0, 1, 2, 3, 0, 1, 3, 2] 2) :=
  term_of_host_run (M := Host9.products) (v := line0587) (P := run0587.par_0) (T := run0587.table)
    (ps := run0587.parts) (i := 11) (j := 12) (e := 16) (FY := run0587.FY) (FX := run0587.FX)
    (qs := run0587.labels) Host9.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0587.gram_ok
    (by decide +kernel) (by decide +kernel) run0587.reg_zero run0587.tested (by decide +kernel)
    run0587.entry_11 run0587.entry_12 run0587.entry_16 run0587.clean_11 run0587.clean_12
    run0587.labels_tested run0587.labels_ok d

/-- The electron line of the word `ABCDACBD` with the external vertex in line 1. -/
def line0596 : List Point := [.ph 0, .ph 1, .probe, .ph 2, .ph 3, .ph 0, .ph 2, .ph 1, .ph 3]
/-- The run of `ABCDACBD` with the external vertex in line 1 gives its term. -/
theorem term0596 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host10.num line0596 ++ run0596.par_0.ls)) :
      HostLabels) * labelValue d run0596.r_21 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 10) (hostDots 10) d
        (bare 2 [0, 1, 2, 3, 0, 2, 1, 3] 2) :=
  term_of_host_run (M := Host10.products) (v := line0596) (P := run0596.par_0) (T := run0596.table)
    (ps := run0596.parts) (i := 14) (j := 15) (e := 21) (FY := run0596.FY) (FX := run0596.FX)
    (qs := run0596.labels) Host10.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0596.gram_ok
    (by decide +kernel) (by decide +kernel) run0596.reg_zero run0596.tested (by decide +kernel)
    run0596.entry_14 run0596.entry_15 run0596.entry_21 run0596.clean_14 run0596.clean_15
    run0596.labels_tested run0596.labels_ok d

/-- The electron line of the word `ABCDADBC` with the external vertex in line 1. -/
def line0597 : List Point := [.ph 0, .ph 1, .probe, .ph 2, .ph 3, .ph 0, .ph 3, .ph 1, .ph 2]
/-- The run of `ABCDADBC` with the external vertex in line 1 gives its term. -/
theorem term0597 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host11.num line0597 ++ run0597.par_0.ls)) :
      HostLabels) * labelValue d run0597.r_14 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 11) (hostDots 11) d
        (bare 2 [0, 1, 2, 3, 0, 3, 1, 2] 2) :=
  term_of_host_run (M := Host11.products) (v := line0597) (P := run0597.par_0) (T := run0597.table)
    (ps := run0597.parts) (i := 8) (j := 9) (e := 14) (FY := run0597.FY) (FX := run0597.FX)
    (qs := run0597.labels) Host11.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0597.gram_ok
    (by decide +kernel) (by decide +kernel) run0597.reg_zero run0597.tested (by decide +kernel)
    run0597.entry_8 run0597.entry_9 run0597.entry_14 run0597.clean_8 run0597.clean_9
    run0597.labels_tested run0597.labels_ok d

/-- The electron line of the word `CBDDCAAB` with the external vertex in line 1. -/
def line0607 : List Point := [.ph 2, .ph 1, .probe, .ph 3, .ph 3, .ph 2, .ph 0, .ph 0, .ph 1]
/-- The run of `CBDDCAAB` with the external vertex in line 1 gives its term. -/
theorem term0607 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host2.num line0607 ++ run0607.par_0.ls)) :
      HostLabels) * labelValue d run0607.r_4 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 2) (hostDots 2) d
        (bare 2 [2, 1, 3, 3, 2, 0, 0, 1] 2) :=
  term_of_host_run (M := Host2.products) (v := line0607) (P := run0607.par_0) (T := run0607.table)
    (ps := run0607.parts) (i := 1) (j := 2) (e := 4) (FY := run0607.FY) (FX := run0607.FX)
    (qs := run0607.labels) Host2.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0607.gram_ok
    (by decide +kernel) (by decide +kernel) run0607.reg_zero run0607.tested (by decide +kernel)
    run0607.entry_1 run0607.entry_2 run0607.entry_4 run0607.clean_1 run0607.clean_2
    run0607.labels_tested run0607.labels_ok d

/-- The electron line of the word `ABCDACDB` with the external vertex in line 1. -/
def line0608 : List Point := [.ph 0, .ph 1, .probe, .ph 2, .ph 3, .ph 0, .ph 2, .ph 3, .ph 1]
/-- The run of `ABCDACDB` with the external vertex in line 1 gives its term. -/
theorem term0608 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host12.num line0608 ++ run0608.par_0.ls)) :
      HostLabels) * labelValue d run0608.r_12 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 12) (hostDots 12) d
        (bare 2 [0, 1, 2, 3, 0, 2, 3, 1] 2) :=
  term_of_host_run (M := Host12.products) (v := line0608) (P := run0608.par_0) (T := run0608.table)
    (ps := run0608.parts) (i := 7) (j := 8) (e := 12) (FY := run0608.FY) (FX := run0608.FX)
    (qs := run0608.labels) Host12.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0608.gram_ok
    (by decide +kernel) (by decide +kernel) run0608.reg_zero run0608.tested (by decide +kernel)
    run0608.entry_7 run0608.entry_8 run0608.entry_12 run0608.clean_7 run0608.clean_8
    run0608.labels_tested run0608.labels_ok d

/-- The electron line of the word `ABCDADCB` with the external vertex in line 1. -/
def line0609 : List Point := [.ph 0, .ph 1, .probe, .ph 2, .ph 3, .ph 0, .ph 3, .ph 2, .ph 1]
/-- The run of `ABCDADCB` with the external vertex in line 1 gives its term. -/
theorem term0609 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host13.num line0609 ++ run0609.par_0.ls)) :
      HostLabels) * labelValue d run0609.r_13 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 13) (hostDots 13) d
        (bare 2 [0, 1, 2, 3, 0, 3, 2, 1] 2) :=
  term_of_host_run (M := Host13.products) (v := line0609) (P := run0609.par_0) (T := run0609.table)
    (ps := run0609.parts) (i := 7) (j := 8) (e := 13) (FY := run0609.FY) (FX := run0609.FX)
    (qs := run0609.labels) Host13.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0609.gram_ok
    (by decide +kernel) (by decide +kernel) run0609.reg_zero run0609.tested (by decide +kernel)
    run0609.entry_7 run0609.entry_8 run0609.entry_13 run0609.clean_7 run0609.clean_8
    run0609.labels_tested run0609.labels_ok d

/-- The electron line of the word `ACBBDADC` with the external vertex in line 5. -/
def line0612 : List Point := [.ph 0, .ph 2, .ph 1, .ph 1, .ph 3, .ph 0, .probe, .ph 3, .ph 2]
/-- The run of `ACBBDADC` with the external vertex in line 5 gives its term. -/
theorem term0612 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host14.num line0612 ++ run0612.par_0.ls)) :
      HostLabels) * labelValue d run0612.r_6 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 14) (hostDots 14) d
        (bare 2 [0, 2, 1, 1, 3, 0, 3, 2] 6) :=
  term_of_host_run (M := Host14.products) (v := line0612) (P := run0612.par_0) (T := run0612.table)
    (ps := run0612.parts) (i := 3) (j := 4) (e := 6) (FY := run0612.FY) (FX := run0612.FX)
    (qs := run0612.labels) Host14.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0612.gram_ok
    (by decide +kernel) (by decide +kernel) run0612.reg_zero run0612.tested (by decide +kernel)
    run0612.entry_3 run0612.entry_4 run0612.entry_6 run0612.clean_3 run0612.clean_4
    run0612.labels_tested run0612.labels_ok d

/-- The electron line of the word `ABCDCADB` with the external vertex in line 5. -/
def line0615 : List Point := [.ph 0, .ph 1, .ph 2, .ph 3, .ph 2, .ph 0, .probe, .ph 3, .ph 1]
/-- The run of `ABCDCADB` with the external vertex in line 5 gives its term. -/
theorem term0615 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host16.num line0615 ++ run0615.par_0.ls)) :
      HostLabels) * labelValue d run0615.r_15 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 16) (hostDots 16) d
        (bare 2 [0, 1, 2, 3, 2, 0, 3, 1] 6) :=
  term_of_host_run (M := Host16.products) (v := line0615) (P := run0615.par_0) (T := run0615.table)
    (ps := run0615.parts) (i := 9) (j := 10) (e := 15) (FY := run0615.FY) (FX := run0615.FX)
    (qs := run0615.labels) Host16.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0615.gram_ok
    (by decide +kernel) (by decide +kernel) run0615.reg_zero run0615.tested (by decide +kernel)
    run0615.entry_9 run0615.entry_10 run0615.entry_15 run0615.clean_9 run0615.clean_10
    run0615.labels_tested run0615.labels_ok d

/-- The electron line of the word `ABCDDACB` with the external vertex in line 5. -/
def line0620 : List Point := [.ph 0, .ph 1, .ph 2, .ph 3, .ph 3, .ph 0, .probe, .ph 2, .ph 1]
/-- The run of `ABCDDACB` with the external vertex in line 5 gives its term. -/
theorem term0620 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host13.num line0620 ++ run0620.par_0.ls)) :
      HostLabels) * labelValue d run0620.r_8 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 13) (hostDots 13) d
        (bare 2 [0, 1, 2, 3, 3, 0, 2, 1] 6) :=
  term_of_host_run (M := Host13.products) (v := line0620) (P := run0620.par_0) (T := run0620.table)
    (ps := run0620.parts) (i := 5) (j := 6) (e := 8) (FY := run0620.FY) (FX := run0620.FX)
    (qs := run0620.labels) Host13.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0620.gram_ok
    (by decide +kernel) (by decide +kernel) run0620.reg_zero run0620.tested (by decide +kernel)
    run0620.entry_5 run0620.entry_6 run0620.entry_8 run0620.clean_5 run0620.clean_6
    run0620.labels_tested run0620.labels_ok d

end QED.FourLoop.GroupV.SetTwo.Runs
