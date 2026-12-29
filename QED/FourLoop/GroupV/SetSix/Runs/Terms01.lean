/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.TraceLabels.HostData
public import QED.FourLoop.GroupV.TraceLabels.HostRunTerm
public import QED.FourLoop.GroupV.SetSix.Runs.Run0591
public import QED.FourLoop.GroupV.SetSix.Runs.Run0594
public import QED.FourLoop.GroupV.SetSix.Runs.Run0603
public import QED.FourLoop.GroupV.SetSix.Runs.Run0606
public import QED.FourLoop.GroupV.SetSix.Runs.Run0618
public import QED.FourLoop.GroupV.SetSix.Runs.Run0621
public import QED.FourLoop.GroupV.SetSix.Runs.Run0669
public import QED.FourLoop.GroupV.SetSix.Runs.Run0681
public import QED.FourLoop.GroupV.SetSix.Runs.Run0693
public import QED.FourLoop.GroupV.SetSix.Runs.Run0696

/-!
# Terms of set six from their runs, part 1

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

/-- The electron line of the word `ABCDABCD` with the external vertex in line 3. -/
def line0591 : List Point := [.ph 0, .ph 1, .ph 2, .ph 3, .probe, .ph 0, .ph 1, .ph 2, .ph 3]
/-- The run of `ABCDABCD` with the external vertex in line 3 gives its term. -/
theorem term0591 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host8.num line0591 ++ run0591.par_0.ls)) :
      HostLabels) * labelValue d run0591.r_29 =
      ((64 / (1 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 8) (hostDots 8) d
        (bare 1 [0, 1, 2, 3, 0, 1, 2, 3] 4) :=
  term_of_host_run (M := Host8.products) (v := line0591) (P := run0591.par_0) (T := run0591.table)
    (ps := run0591.parts) (i := 17) (j := 18) (e := 29) (FY := run0591.FY) (FX := run0591.FX)
    (qs := run0591.labels) Host8.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0591.gram_ok
    (by decide +kernel) (by decide +kernel) run0591.reg_zero run0591.tested (by decide +kernel)
    run0591.entry_17 run0591.entry_18 run0591.entry_29 run0591.clean_17 run0591.clean_18
    run0591.labels_tested run0591.labels_ok d

/-- The electron line of the word `ABCDABDC` with the external vertex in line 3. -/
def line0594 : List Point := [.ph 0, .ph 1, .ph 2, .ph 3, .probe, .ph 0, .ph 1, .ph 3, .ph 2]
/-- The run of `ABCDABDC` with the external vertex in line 3 gives its term. -/
theorem term0594 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host9.num line0594 ++ run0594.par_0.ls)) :
      HostLabels) * labelValue d run0594.r_23 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 9) (hostDots 9) d
        (bare 2 [0, 1, 2, 3, 0, 1, 3, 2] 4) :=
  term_of_host_run (M := Host9.products) (v := line0594) (P := run0594.par_0) (T := run0594.table)
    (ps := run0594.parts) (i := 16) (j := 17) (e := 23) (FY := run0594.FY) (FX := run0594.FX)
    (qs := run0594.labels) Host9.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0594.gram_ok
    (by decide +kernel) (by decide +kernel) run0594.reg_zero run0594.tested (by decide +kernel)
    run0594.entry_16 run0594.entry_17 run0594.entry_23 run0594.clean_16 run0594.clean_17
    run0594.labels_tested run0594.labels_ok d

/-- The electron line of the word `ABCDACBD` with the external vertex in line 3. -/
def line0603 : List Point := [.ph 0, .ph 1, .ph 2, .ph 3, .probe, .ph 0, .ph 2, .ph 1, .ph 3]
/-- The run of `ABCDACBD` with the external vertex in line 3 gives its term. -/
theorem term0603 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host10.num line0603 ++ run0603.par_0.ls)) :
      HostLabels) * labelValue d run0603.r_22 =
      ((64 / (1 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 10) (hostDots 10) d
        (bare 1 [0, 1, 2, 3, 0, 2, 1, 3] 4) :=
  term_of_host_run (M := Host10.products) (v := line0603) (P := run0603.par_0) (T := run0603.table)
    (ps := run0603.parts) (i := 14) (j := 15) (e := 22) (FY := run0603.FY) (FX := run0603.FX)
    (qs := run0603.labels) Host10.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0603.gram_ok
    (by decide +kernel) (by decide +kernel) run0603.reg_zero run0603.tested (by decide +kernel)
    run0603.entry_14 run0603.entry_15 run0603.entry_22 run0603.clean_14 run0603.clean_15
    run0603.labels_tested run0603.labels_ok d

/-- The electron line of the word `ABCDADBC` with the external vertex in line 3. -/
def line0606 : List Point := [.ph 0, .ph 1, .ph 2, .ph 3, .probe, .ph 0, .ph 3, .ph 1, .ph 2]
/-- The run of `ABCDADBC` with the external vertex in line 3 gives its term. -/
theorem term0606 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host11.num line0606 ++ run0606.par_0.ls)) :
      HostLabels) * labelValue d run0606.r_21 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 11) (hostDots 11) d
        (bare 2 [0, 1, 2, 3, 0, 3, 1, 2] 4) :=
  term_of_host_run (M := Host11.products) (v := line0606) (P := run0606.par_0) (T := run0606.table)
    (ps := run0606.parts) (i := 15) (j := 16) (e := 21) (FY := run0606.FY) (FX := run0606.FX)
    (qs := run0606.labels) Host11.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0606.gram_ok
    (by decide +kernel) (by decide +kernel) run0606.reg_zero run0606.tested (by decide +kernel)
    run0606.entry_15 run0606.entry_16 run0606.entry_21 run0606.clean_15 run0606.clean_16
    run0606.labels_tested run0606.labels_ok d

/-- The electron line of the word `ABCDACDB` with the external vertex in line 3. -/
def line0618 : List Point := [.ph 0, .ph 1, .ph 2, .ph 3, .probe, .ph 0, .ph 2, .ph 3, .ph 1]
/-- The run of `ABCDACDB` with the external vertex in line 3 gives its term. -/
theorem term0618 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host12.num line0618 ++ run0618.par_0.ls)) :
      HostLabels) * labelValue d run0618.r_19 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 12) (hostDots 12) d
        (bare 2 [0, 1, 2, 3, 0, 2, 3, 1] 4) :=
  term_of_host_run (M := Host12.products) (v := line0618) (P := run0618.par_0) (T := run0618.table)
    (ps := run0618.parts) (i := 13) (j := 14) (e := 19) (FY := run0618.FY) (FX := run0618.FX)
    (qs := run0618.labels) Host12.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0618.gram_ok
    (by decide +kernel) (by decide +kernel) run0618.reg_zero run0618.tested (by decide +kernel)
    run0618.entry_13 run0618.entry_14 run0618.entry_19 run0618.clean_13 run0618.clean_14
    run0618.labels_tested run0618.labels_ok d

/-- The electron line of the word `ABCDADCB` with the external vertex in line 3. -/
def line0621 : List Point := [.ph 0, .ph 1, .ph 2, .ph 3, .probe, .ph 0, .ph 3, .ph 2, .ph 1]
/-- The run of `ABCDADCB` with the external vertex in line 3 gives its term. -/
theorem term0621 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host13.num line0621 ++ run0621.par_0.ls)) :
      HostLabels) * labelValue d run0621.r_17 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 13) (hostDots 13) d
        (bare 2 [0, 1, 2, 3, 0, 3, 2, 1] 4) :=
  term_of_host_run (M := Host13.products) (v := line0621) (P := run0621.par_0) (T := run0621.table)
    (ps := run0621.parts) (i := 12) (j := 13) (e := 17) (FY := run0621.FY) (FX := run0621.FX)
    (qs := run0621.labels) Host13.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0621.gram_ok
    (by decide +kernel) (by decide +kernel) run0621.reg_zero run0621.tested (by decide +kernel)
    run0621.entry_12 run0621.entry_13 run0621.entry_17 run0621.clean_12 run0621.clean_13
    run0621.labels_tested run0621.labels_ok d

/-- The electron line of the word `ABCDBADC` with the external vertex in line 3. -/
def line0669 : List Point := [.ph 0, .ph 1, .ph 2, .ph 3, .probe, .ph 1, .ph 0, .ph 3, .ph 2]
/-- The run of `ABCDBADC` with the external vertex in line 3 gives its term. -/
theorem term0669 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host15.num line0669 ++ run0669.par_0.ls)) :
      HostLabels) * labelValue d run0669.r_21 =
      ((64 / (1 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 15) (hostDots 15) d
        (bare 1 [0, 1, 2, 3, 1, 0, 3, 2] 4) :=
  term_of_host_run (M := Host15.products) (v := line0669) (P := run0669.par_0) (T := run0669.table)
    (ps := run0669.parts) (i := 16) (j := 17) (e := 21) (FY := run0669.FY) (FX := run0669.FX)
    (qs := run0669.labels) Host15.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0669.gram_ok
    (by decide +kernel) (by decide +kernel) run0669.reg_zero run0669.tested (by decide +kernel)
    run0669.entry_16 run0669.entry_17 run0669.entry_21 run0669.clean_16 run0669.clean_17
    run0669.labels_tested run0669.labels_ok d

/-- The electron line of the word `ABCDDABC` with the external vertex in line 3. -/
def line0681 : List Point := [.ph 0, .ph 1, .ph 2, .ph 3, .probe, .ph 3, .ph 0, .ph 1, .ph 2]
/-- The run of `ABCDDABC` with the external vertex in line 3 gives its term. -/
theorem term0681 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host11.num line0681 ++ run0681.par_0.ls)) :
      HostLabels) * labelValue d run0681.r_13 =
      ((64 / (1 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 11) (hostDots 11) d
        (bare 1 [0, 1, 2, 3, 3, 0, 1, 2] 4) :=
  term_of_host_run (M := Host11.products) (v := line0681) (P := run0681.par_0) (T := run0681.table)
    (ps := run0681.parts) (i := 8) (j := 9) (e := 13) (FY := run0681.FY) (FX := run0681.FX)
    (qs := run0681.labels) Host11.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0681.gram_ok
    (by decide +kernel) (by decide +kernel) run0681.reg_zero run0681.tested (by decide +kernel)
    run0681.entry_8 run0681.entry_9 run0681.entry_13 run0681.clean_8 run0681.clean_9
    run0681.labels_tested run0681.labels_ok d

/-- The electron line of the word `ABCDCADB` with the external vertex in line 3. -/
def line0693 : List Point := [.ph 0, .ph 1, .ph 2, .ph 3, .probe, .ph 2, .ph 0, .ph 3, .ph 1]
/-- The run of `ABCDCADB` with the external vertex in line 3 gives its term. -/
theorem term0693 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host16.num line0693 ++ run0693.par_0.ls)) :
      HostLabels) * labelValue d run0693.r_16 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 16) (hostDots 16) d
        (bare 2 [0, 1, 2, 3, 2, 0, 3, 1] 4) :=
  term_of_host_run (M := Host16.products) (v := line0693) (P := run0693.par_0) (T := run0693.table)
    (ps := run0693.parts) (i := 11) (j := 12) (e := 16) (FY := run0693.FY) (FX := run0693.FX)
    (qs := run0693.labels) Host16.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0693.gram_ok
    (by decide +kernel) (by decide +kernel) run0693.reg_zero run0693.tested (by decide +kernel)
    run0693.entry_11 run0693.entry_12 run0693.entry_16 run0693.clean_11 run0693.clean_12
    run0693.labels_tested run0693.labels_ok d

/-- The electron line of the word `ABCDDACB` with the external vertex in line 3. -/
def line0696 : List Point := [.ph 0, .ph 1, .ph 2, .ph 3, .probe, .ph 3, .ph 0, .ph 2, .ph 1]
/-- The run of `ABCDDACB` with the external vertex in line 3 gives its term. -/
theorem term0696 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host13.num line0696 ++ run0696.par_0.ls)) :
      HostLabels) * labelValue d run0696.r_13 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 13) (hostDots 13) d
        (bare 2 [0, 1, 2, 3, 3, 0, 2, 1] 4) :=
  term_of_host_run (M := Host13.products) (v := line0696) (P := run0696.par_0) (T := run0696.table)
    (ps := run0696.parts) (i := 9) (j := 10) (e := 13) (FY := run0696.FY) (FX := run0696.FX)
    (qs := run0696.labels) Host13.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0696.gram_ok
    (by decide +kernel) (by decide +kernel) run0696.reg_zero run0696.tested (by decide +kernel)
    run0696.entry_9 run0696.entry_10 run0696.entry_13 run0696.clean_9 run0696.clean_10
    run0696.labels_tested run0696.labels_ok d

end QED.FourLoop.GroupV.SetSix.Runs
