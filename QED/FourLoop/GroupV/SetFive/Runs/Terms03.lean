/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.TraceLabels.HostData
public import QED.FourLoop.GroupV.TraceLabels.HostRunTerm
public import QED.FourLoop.GroupV.SetFive.Runs.Run0547
public import QED.FourLoop.GroupV.SetFive.Runs.Run0549
public import QED.FourLoop.GroupV.SetFive.Runs.Run0583
public import QED.FourLoop.GroupV.SetFive.Runs.Run0590
public import QED.FourLoop.GroupV.SetFive.Runs.Run0592
public import QED.FourLoop.GroupV.SetFive.Runs.Run0602
public import QED.FourLoop.GroupV.SetFive.Runs.Run0604
public import QED.FourLoop.GroupV.SetFive.Runs.Run0613
public import QED.FourLoop.GroupV.SetFive.Runs.Run0616
public import QED.FourLoop.GroupV.SetFive.Runs.Run0619

/-!
# Terms of set five from their runs, part 3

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

/-- The electron line of the word `ABCADDCB` with the external vertex in line 2. -/
def line0547 : List Point := [.ph 0, .ph 1, .ph 2, .probe, .ph 0, .ph 3, .ph 3, .ph 2, .ph 1]
/-- The run of `ABCADDCB` with the external vertex in line 2 gives its term. -/
theorem term0547 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host7.num line0547 ++ run0547.par_0.ls)) :
      HostLabels) * labelValue d run0547.r_8 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 7) (hostDots 7) d
        (bare 2 [0, 1, 2, 0, 3, 3, 2, 1] 3) :=
  term_of_host_run (M := Host7.products) (v := line0547) (P := run0547.par_0) (T := run0547.table)
    (ps := run0547.parts) (i := 5) (j := 6) (e := 8) (FY := run0547.FY) (FX := run0547.FX)
    (qs := run0547.labels) Host7.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0547.gram_ok
    (by decide +kernel) (by decide +kernel) run0547.reg_zero run0547.tested (by decide +kernel)
    run0547.entry_5 run0547.entry_6 run0547.entry_8 run0547.clean_5 run0547.clean_6
    run0547.labels_tested run0547.labels_ok d

/-- The electron line of the word `ABCDADCB` with the external vertex in line 4. -/
def line0549 : List Point := [.ph 0, .ph 1, .ph 2, .ph 3, .ph 0, .probe, .ph 3, .ph 2, .ph 1]
/-- The run of `ABCDADCB` with the external vertex in line 4 gives its term. -/
theorem term0549 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host13.num line0549 ++ run0549.par_0.ls)) :
      HostLabels) * labelValue d run0549.r_18 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 13) (hostDots 13) d
        (bare 2 [0, 1, 2, 3, 0, 3, 2, 1] 5) :=
  term_of_host_run (M := Host13.products) (v := line0549) (P := run0549.par_0) (T := run0549.table)
    (ps := run0549.parts) (i := 13) (j := 14) (e := 18) (FY := run0549.FY) (FX := run0549.FX)
    (qs := run0549.labels) Host13.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0549.gram_ok
    (by decide +kernel) (by decide +kernel) run0549.reg_zero run0549.tested (by decide +kernel)
    run0549.entry_13 run0549.entry_14 run0549.entry_18 run0549.clean_13 run0549.clean_14
    run0549.labels_tested run0549.labels_ok d

/-- The electron line of the word `CDBDCAAB` with the external vertex in line 2. -/
def line0583 : List Point := [.ph 2, .ph 3, .ph 1, .probe, .ph 3, .ph 2, .ph 0, .ph 0, .ph 1]
/-- The run of `CDBDCAAB` with the external vertex in line 2 gives its term. -/
theorem term0583 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host2.num line0583 ++ run0583.par_0.ls)) :
      HostLabels) * labelValue d run0583.r_6 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 2) (hostDots 2) d
        (bare 2 [2, 3, 1, 3, 2, 0, 0, 1] 3) :=
  term_of_host_run (M := Host2.products) (v := line0583) (P := run0583.par_0) (T := run0583.table)
    (ps := run0583.parts) (i := 3) (j := 4) (e := 6) (FY := run0583.FY) (FX := run0583.FX)
    (qs := run0583.labels) Host2.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0583.gram_ok
    (by decide +kernel) (by decide +kernel) run0583.reg_zero run0583.tested (by decide +kernel)
    run0583.entry_3 run0583.entry_4 run0583.entry_6 run0583.clean_3 run0583.clean_4
    run0583.labels_tested run0583.labels_ok d

/-- The electron line of the word `ABCDABCD` with the external vertex in line 2. -/
def line0590 : List Point := [.ph 0, .ph 1, .ph 2, .probe, .ph 3, .ph 0, .ph 1, .ph 2, .ph 3]
/-- The run of `ABCDABCD` with the external vertex in line 2 gives its term. -/
theorem term0590 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host8.num line0590 ++ run0590.par_0.ls)) :
      HostLabels) * labelValue d run0590.r_27 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 8) (hostDots 8) d
        (bare 2 [0, 1, 2, 3, 0, 1, 2, 3] 3) :=
  term_of_host_run (M := Host8.products) (v := line0590) (P := run0590.par_0) (T := run0590.table)
    (ps := run0590.parts) (i := 15) (j := 16) (e := 27) (FY := run0590.FY) (FX := run0590.FX)
    (qs := run0590.labels) Host8.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0590.gram_ok
    (by decide +kernel) (by decide +kernel) run0590.reg_zero run0590.tested (by decide +kernel)
    run0590.entry_15 run0590.entry_16 run0590.entry_27 run0590.clean_15 run0590.clean_16
    run0590.labels_tested run0590.labels_ok d

/-- The electron line of the word `ABCDABDC` with the external vertex in line 2. -/
def line0592 : List Point := [.ph 0, .ph 1, .ph 2, .probe, .ph 3, .ph 0, .ph 1, .ph 3, .ph 2]
/-- The run of `ABCDABDC` with the external vertex in line 2 gives its term. -/
theorem term0592 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host9.num line0592 ++ run0592.par_0.ls)) :
      HostLabels) * labelValue d run0592.r_21 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 9) (hostDots 9) d
        (bare 2 [0, 1, 2, 3, 0, 1, 3, 2] 3) :=
  term_of_host_run (M := Host9.products) (v := line0592) (P := run0592.par_0) (T := run0592.table)
    (ps := run0592.parts) (i := 15) (j := 16) (e := 21) (FY := run0592.FY) (FX := run0592.FX)
    (qs := run0592.labels) Host9.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0592.gram_ok
    (by decide +kernel) (by decide +kernel) run0592.reg_zero run0592.tested (by decide +kernel)
    run0592.entry_15 run0592.entry_16 run0592.entry_21 run0592.clean_15 run0592.clean_16
    run0592.labels_tested run0592.labels_ok d

/-- The electron line of the word `ABCDACBD` with the external vertex in line 2. -/
def line0602 : List Point := [.ph 0, .ph 1, .ph 2, .probe, .ph 3, .ph 0, .ph 2, .ph 1, .ph 3]
/-- The run of `ABCDACBD` with the external vertex in line 2 gives its term. -/
theorem term0602 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host10.num line0602 ++ run0602.par_0.ls)) :
      HostLabels) * labelValue d run0602.r_22 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 10) (hostDots 10) d
        (bare 2 [0, 1, 2, 3, 0, 2, 1, 3] 3) :=
  term_of_host_run (M := Host10.products) (v := line0602) (P := run0602.par_0) (T := run0602.table)
    (ps := run0602.parts) (i := 14) (j := 15) (e := 22) (FY := run0602.FY) (FX := run0602.FX)
    (qs := run0602.labels) Host10.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0602.gram_ok
    (by decide +kernel) (by decide +kernel) run0602.reg_zero run0602.tested (by decide +kernel)
    run0602.entry_14 run0602.entry_15 run0602.entry_22 run0602.clean_14 run0602.clean_15
    run0602.labels_tested run0602.labels_ok d

/-- The electron line of the word `ABCDADBC` with the external vertex in line 2. -/
def line0604 : List Point := [.ph 0, .ph 1, .ph 2, .probe, .ph 3, .ph 0, .ph 3, .ph 1, .ph 2]
/-- The run of `ABCDADBC` with the external vertex in line 2 gives its term. -/
theorem term0604 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host11.num line0604 ++ run0604.par_0.ls)) :
      HostLabels) * labelValue d run0604.r_14 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 11) (hostDots 11) d
        (bare 2 [0, 1, 2, 3, 0, 3, 1, 2] 3) :=
  term_of_host_run (M := Host11.products) (v := line0604) (P := run0604.par_0) (T := run0604.table)
    (ps := run0604.parts) (i := 8) (j := 9) (e := 14) (FY := run0604.FY) (FX := run0604.FX)
    (qs := run0604.labels) Host11.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0604.gram_ok
    (by decide +kernel) (by decide +kernel) run0604.reg_zero run0604.tested (by decide +kernel)
    run0604.entry_8 run0604.entry_9 run0604.entry_14 run0604.clean_8 run0604.clean_9
    run0604.labels_tested run0604.labels_ok d

/-- The electron line of the word `CBDDCAAB` with the external vertex in line 2. -/
def line0613 : List Point := [.ph 2, .ph 1, .ph 3, .probe, .ph 3, .ph 2, .ph 0, .ph 0, .ph 1]
/-- The run of `CBDDCAAB` with the external vertex in line 2 gives its term. -/
theorem term0613 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host2.num line0613 ++ run0613.par_0.ls)) :
      HostLabels) * labelValue d run0613.r_4 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 2) (hostDots 2) d
        (bare 2 [2, 1, 3, 3, 2, 0, 0, 1] 3) :=
  term_of_host_run (M := Host2.products) (v := line0613) (P := run0613.par_0) (T := run0613.table)
    (ps := run0613.parts) (i := 1) (j := 2) (e := 4) (FY := run0613.FY) (FX := run0613.FX)
    (qs := run0613.labels) Host2.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0613.gram_ok
    (by decide +kernel) (by decide +kernel) run0613.reg_zero run0613.tested (by decide +kernel)
    run0613.entry_1 run0613.entry_2 run0613.entry_4 run0613.clean_1 run0613.clean_2
    run0613.labels_tested run0613.labels_ok d

/-- The electron line of the word `ABCDACDB` with the external vertex in line 2. -/
def line0616 : List Point := [.ph 0, .ph 1, .ph 2, .probe, .ph 3, .ph 0, .ph 2, .ph 3, .ph 1]
/-- The run of `ABCDACDB` with the external vertex in line 2 gives its term. -/
theorem term0616 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host12.num line0616 ++ run0616.par_0.ls)) :
      HostLabels) * labelValue d run0616.r_16 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 12) (hostDots 12) d
        (bare 2 [0, 1, 2, 3, 0, 2, 3, 1] 3) :=
  term_of_host_run (M := Host12.products) (v := line0616) (P := run0616.par_0) (T := run0616.table)
    (ps := run0616.parts) (i := 11) (j := 12) (e := 16) (FY := run0616.FY) (FX := run0616.FX)
    (qs := run0616.labels) Host12.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0616.gram_ok
    (by decide +kernel) (by decide +kernel) run0616.reg_zero run0616.tested (by decide +kernel)
    run0616.entry_11 run0616.entry_12 run0616.entry_16 run0616.clean_11 run0616.clean_12
    run0616.labels_tested run0616.labels_ok d

/-- The electron line of the word `ABCDADCB` with the external vertex in line 2. -/
def line0619 : List Point := [.ph 0, .ph 1, .ph 2, .probe, .ph 3, .ph 0, .ph 3, .ph 2, .ph 1]
/-- The run of `ABCDADCB` with the external vertex in line 2 gives its term. -/
theorem term0619 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host13.num line0619 ++ run0619.par_0.ls)) :
      HostLabels) * labelValue d run0619.r_14 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 13) (hostDots 13) d
        (bare 2 [0, 1, 2, 3, 0, 3, 2, 1] 3) :=
  term_of_host_run (M := Host13.products) (v := line0619) (P := run0619.par_0) (T := run0619.table)
    (ps := run0619.parts) (i := 9) (j := 10) (e := 14) (FY := run0619.FY) (FX := run0619.FX)
    (qs := run0619.labels) Host13.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0619.gram_ok
    (by decide +kernel) (by decide +kernel) run0619.reg_zero run0619.tested (by decide +kernel)
    run0619.entry_9 run0619.entry_10 run0619.entry_14 run0619.clean_9 run0619.clean_10
    run0619.labels_tested run0619.labels_ok d

end QED.FourLoop.GroupV.SetFive.Runs
