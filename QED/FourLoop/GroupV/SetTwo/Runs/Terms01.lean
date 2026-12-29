/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.TraceLabels.HostData
public import QED.FourLoop.GroupV.TraceLabels.HostRunTerm
public import QED.FourLoop.GroupV.SetTwo.Runs.Run0379
public import QED.FourLoop.GroupV.SetTwo.Runs.Run0384
public import QED.FourLoop.GroupV.SetTwo.Runs.Run0387
public import QED.FourLoop.GroupV.SetTwo.Runs.Run0403
public import QED.FourLoop.GroupV.SetTwo.Runs.Run0407
public import QED.FourLoop.GroupV.SetTwo.Runs.Run0414
public import QED.FourLoop.GroupV.SetTwo.Runs.Run0417
public import QED.FourLoop.GroupV.SetTwo.Runs.Run0422
public import QED.FourLoop.GroupV.SetTwo.Runs.Run0439
public import QED.FourLoop.GroupV.SetTwo.Runs.Run0440

/-!
# Terms of set two from their runs, part 1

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

/-- The electron line of the word `ABACBDDC` with the external vertex in line 5. -/
def line0379 : List Point := [.ph 0, .ph 1, .ph 0, .ph 2, .ph 1, .ph 3, .probe, .ph 3, .ph 2]
/-- The run of `ABACBDDC` with the external vertex in line 5 gives its term. -/
theorem term0379 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host0.num line0379 ++ run0379.par_0.ls)) :
      HostLabels) * labelValue d run0379.r_7 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 0) (hostDots 0) d
        (bare 2 [0, 1, 0, 2, 1, 3, 3, 2] 6) :=
  term_of_host_run (M := Host0.products) (v := line0379) (P := run0379.par_0) (T := run0379.table)
    (ps := run0379.parts) (i := 4) (j := 5) (e := 7) (FY := run0379.FY) (FX := run0379.FX)
    (qs := run0379.labels) Host0.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0379.gram_ok
    (by decide +kernel) (by decide +kernel) run0379.reg_zero run0379.tested (by decide +kernel)
    run0379.entry_4 run0379.entry_5 run0379.entry_7 run0379.clean_4 run0379.clean_5
    run0379.labels_tested run0379.labels_ok d

/-- The electron line of the word `ABACDBCD` with the external vertex in line 5. -/
def line0384 : List Point := [.ph 0, .ph 1, .ph 0, .ph 2, .ph 3, .ph 1, .probe, .ph 2, .ph 3]
/-- The run of `ABACDBCD` with the external vertex in line 5 gives its term. -/
theorem term0384 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host1.num line0384 ++ run0384.par_0.ls)) :
      HostLabels) * labelValue d run0384.r_11 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 1) (hostDots 1) d
        (bare 2 [0, 1, 0, 2, 3, 1, 2, 3] 6) :=
  term_of_host_run (M := Host1.products) (v := line0384) (P := run0384.par_0) (T := run0384.table)
    (ps := run0384.parts) (i := 6) (j := 7) (e := 11) (FY := run0384.FY) (FX := run0384.FX)
    (qs := run0384.labels) Host1.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0384.gram_ok
    (by decide +kernel) (by decide +kernel) run0384.reg_zero run0384.tested (by decide +kernel)
    run0384.entry_6 run0384.entry_7 run0384.entry_11 run0384.clean_6 run0384.clean_7
    run0384.labels_tested run0384.labels_ok d

/-- The electron line of the word `ABACDBDC` with the external vertex in line 5. -/
def line0387 : List Point := [.ph 0, .ph 1, .ph 0, .ph 2, .ph 3, .ph 1, .probe, .ph 3, .ph 2]
/-- The run of `ABACDBDC` with the external vertex in line 5 gives its term. -/
theorem term0387 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host2.num line0387 ++ run0387.par_0.ls)) :
      HostLabels) * labelValue d run0387.r_9 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 2) (hostDots 2) d
        (bare 2 [0, 1, 0, 2, 3, 1, 3, 2] 6) :=
  term_of_host_run (M := Host2.products) (v := line0387) (P := run0387.par_0) (T := run0387.table)
    (ps := run0387.parts) (i := 5) (j := 6) (e := 9) (FY := run0387.FY) (FX := run0387.FX)
    (qs := run0387.labels) Host2.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0387.gram_ok
    (by decide +kernel) (by decide +kernel) run0387.reg_zero run0387.tested (by decide +kernel)
    run0387.entry_5 run0387.entry_6 run0387.entry_9 run0387.clean_5 run0387.clean_6
    run0387.labels_tested run0387.labels_ok d

/-- The electron line of the word `ABACDCBD` with the external vertex in line 5. -/
def line0403 : List Point := [.ph 0, .ph 1, .ph 0, .ph 2, .ph 3, .ph 2, .probe, .ph 1, .ph 3]
/-- The run of `ABACDCBD` with the external vertex in line 5 gives its term. -/
theorem term0403 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host3.num line0403 ++ run0403.par_0.ls)) :
      HostLabels) * labelValue d run0403.r_11 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 3) (hostDots 3) d
        (bare 2 [0, 1, 0, 2, 3, 2, 1, 3] 6) :=
  term_of_host_run (M := Host3.products) (v := line0403) (P := run0403.par_0) (T := run0403.table)
    (ps := run0403.parts) (i := 8) (j := 9) (e := 11) (FY := run0403.FY) (FX := run0403.FX)
    (qs := run0403.labels) Host3.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0403.gram_ok
    (by decide +kernel) (by decide +kernel) run0403.reg_zero run0403.tested (by decide +kernel)
    run0403.entry_8 run0403.entry_9 run0403.entry_11 run0403.clean_8 run0403.clean_9
    run0403.labels_tested run0403.labels_ok d

/-- The electron line of the word `ABACDDBC` with the external vertex in line 5. -/
def line0407 : List Point := [.ph 0, .ph 1, .ph 0, .ph 2, .ph 3, .ph 3, .probe, .ph 1, .ph 2]
/-- The run of `ABACDDBC` with the external vertex in line 5 gives its term. -/
theorem term0407 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host2.num line0407 ++ run0407.par_0.ls)) :
      HostLabels) * labelValue d run0407.r_4 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 2) (hostDots 2) d
        (bare 2 [0, 1, 0, 2, 3, 3, 1, 2] 6) :=
  term_of_host_run (M := Host2.products) (v := line0407) (P := run0407.par_0) (T := run0407.table)
    (ps := run0407.parts) (i := 1) (j := 2) (e := 4) (FY := run0407.FY) (FX := run0407.FX)
    (qs := run0407.labels) Host2.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0407.gram_ok
    (by decide +kernel) (by decide +kernel) run0407.reg_zero run0407.tested (by decide +kernel)
    run0407.entry_1 run0407.entry_2 run0407.entry_4 run0407.clean_1 run0407.clean_2
    run0407.labels_tested run0407.labels_ok d

/-- The electron line of the word `ABACCDDB` with the external vertex in line 5. -/
def line0414 : List Point := [.ph 0, .ph 1, .ph 0, .ph 2, .ph 2, .ph 3, .probe, .ph 3, .ph 1]
/-- The run of `ABACCDDB` with the external vertex in line 5 gives its term. -/
theorem term0414 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host3.num line0414 ++ run0414.par_0.ls)) :
      HostLabels) * labelValue d run0414.r_4 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 3) (hostDots 3) d
        (bare 2 [0, 1, 0, 2, 2, 3, 3, 1] 6) :=
  term_of_host_run (M := Host3.products) (v := line0414) (P := run0414.par_0) (T := run0414.table)
    (ps := run0414.parts) (i := 1) (j := 2) (e := 4) (FY := run0414.FY) (FX := run0414.FX)
    (qs := run0414.labels) Host3.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0414.gram_ok
    (by decide +kernel) (by decide +kernel) run0414.reg_zero run0414.tested (by decide +kernel)
    run0414.entry_1 run0414.entry_2 run0414.entry_4 run0414.clean_1 run0414.clean_2
    run0414.labels_tested run0414.labels_ok d

/-- The electron line of the word `ABACDCDB` with the external vertex in line 5. -/
def line0417 : List Point := [.ph 0, .ph 1, .ph 0, .ph 2, .ph 3, .ph 2, .probe, .ph 3, .ph 1]
/-- The run of `ABACDCDB` with the external vertex in line 5 gives its term. -/
theorem term0417 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host3.num line0417 ++ run0417.par_0.ls)) :
      HostLabels) * labelValue d run0417.r_6 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 3) (hostDots 3) d
        (bare 2 [0, 1, 0, 2, 3, 2, 3, 1] 6) :=
  term_of_host_run (M := Host3.products) (v := line0417) (P := run0417.par_0) (T := run0417.table)
    (ps := run0417.parts) (i := 3) (j := 4) (e := 6) (FY := run0417.FY) (FX := run0417.FX)
    (qs := run0417.labels) Host3.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0417.gram_ok
    (by decide +kernel) (by decide +kernel) run0417.reg_zero run0417.tested (by decide +kernel)
    run0417.entry_3 run0417.entry_4 run0417.entry_6 run0417.clean_3 run0417.clean_4
    run0417.labels_tested run0417.labels_ok d

/-- The electron line of the word `ABACDDCB` with the external vertex in line 5. -/
def line0422 : List Point := [.ph 0, .ph 1, .ph 0, .ph 2, .ph 3, .ph 3, .probe, .ph 2, .ph 1]
/-- The run of `ABACDDCB` with the external vertex in line 5 gives its term. -/
theorem term0422 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host1.num line0422 ++ run0422.par_0.ls)) :
      HostLabels) * labelValue d run0422.r_4 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 1) (hostDots 1) d
        (bare 2 [0, 1, 0, 2, 3, 3, 2, 1] 6) :=
  term_of_host_run (M := Host1.products) (v := line0422) (P := run0422.par_0) (T := run0422.table)
    (ps := run0422.parts) (i := 1) (j := 2) (e := 4) (FY := run0422.FY) (FX := run0422.FX)
    (qs := run0422.labels) Host1.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0422.gram_ok
    (by decide +kernel) (by decide +kernel) run0422.reg_zero run0422.tested (by decide +kernel)
    run0422.entry_1 run0422.entry_2 run0422.entry_4 run0422.clean_1 run0422.clean_2
    run0422.labels_tested run0422.labels_ok d

/-- The electron line of the word `DCBDCAAB` with the external vertex in line 5. -/
def line0439 : List Point := [.ph 3, .ph 2, .ph 1, .ph 3, .ph 2, .ph 0, .probe, .ph 0, .ph 1]
/-- The run of `DCBDCAAB` with the external vertex in line 5 gives its term. -/
theorem term0439 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host1.num line0439 ++ run0439.par_0.ls)) :
      HostLabels) * labelValue d run0439.r_6 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 1) (hostDots 1) d
        (bare 2 [3, 2, 1, 3, 2, 0, 0, 1] 6) :=
  term_of_host_run (M := Host1.products) (v := line0439) (P := run0439.par_0) (T := run0439.table)
    (ps := run0439.parts) (i := 3) (j := 4) (e := 6) (FY := run0439.FY) (FX := run0439.FX)
    (qs := run0439.labels) Host1.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0439.gram_ok
    (by decide +kernel) (by decide +kernel) run0439.reg_zero run0439.tested (by decide +kernel)
    run0439.entry_3 run0439.entry_4 run0439.entry_6 run0439.clean_3 run0439.clean_4
    run0439.labels_tested run0439.labels_ok d

/-- The electron line of the word `ABACBDCD` with the external vertex in line 1. -/
def line0440 : List Point := [.ph 0, .ph 1, .probe, .ph 0, .ph 2, .ph 1, .ph 3, .ph 2, .ph 3]
/-- The run of `ABACBDCD` with the external vertex in line 1 gives its term. -/
theorem term0440 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host0.num line0440 ++ run0440.par_0.ls)) :
      HostLabels) * labelValue d run0440.r_6 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 0) (hostDots 0) d
        (bare 2 [0, 1, 0, 2, 1, 3, 2, 3] 2) :=
  term_of_host_run (M := Host0.products) (v := line0440) (P := run0440.par_0) (T := run0440.table)
    (ps := run0440.parts) (i := 3) (j := 4) (e := 6) (FY := run0440.FY) (FX := run0440.FX)
    (qs := run0440.labels) Host0.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0440.gram_ok
    (by decide +kernel) (by decide +kernel) run0440.reg_zero run0440.tested (by decide +kernel)
    run0440.entry_3 run0440.entry_4 run0440.entry_6 run0440.clean_3 run0440.clean_4
    run0440.labels_tested run0440.labels_ok d

end QED.FourLoop.GroupV.SetTwo.Runs
