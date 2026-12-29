/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.TraceLabels.HostData
public import QED.FourLoop.GroupV.TraceLabels.HostRunTerm
public import QED.FourLoop.GroupV.SetFive.Runs.Run0658
public import QED.FourLoop.GroupV.SetFive.Runs.Run0667
public import QED.FourLoop.GroupV.SetFive.Runs.Run0679
public import QED.FourLoop.GroupV.SetFive.Runs.Run0687
public import QED.FourLoop.GroupV.SetFive.Runs.Run0688
public import QED.FourLoop.GroupV.SetFive.Runs.Run0690
public import QED.FourLoop.GroupV.SetFive.Runs.Run0691
public import QED.FourLoop.GroupV.SetFive.Runs.Run0694
public import QED.FourLoop.GroupV.SetFive.Runs.Run0695
public import QED.FourLoop.GroupV.SetFive.Runs.Run0778

/-!
# Terms of set five from their runs, part 4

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

/-- The electron line of the word `ABCBDADC` with the external vertex in line 2. -/
def line0658 : List Point := [.ph 0, .ph 1, .ph 2, .probe, .ph 1, .ph 3, .ph 0, .ph 3, .ph 2]
/-- The run of `ABCBDADC` with the external vertex in line 2 gives its term. -/
theorem term0658 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host14.num line0658 ++ run0658.par_0.ls)) :
      HostLabels) * labelValue d run0658.r_17 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 14) (hostDots 14) d
        (bare 2 [0, 1, 2, 1, 3, 0, 3, 2] 3) :=
  term_of_host_run (M := Host14.products) (v := line0658) (P := run0658.par_0) (T := run0658.table)
    (ps := run0658.parts) (i := 11) (j := 12) (e := 17) (FY := run0658.FY) (FX := run0658.FX)
    (qs := run0658.labels) Host14.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0658.gram_ok
    (by decide +kernel) (by decide +kernel) run0658.reg_zero run0658.tested (by decide +kernel)
    run0658.entry_11 run0658.entry_12 run0658.entry_17 run0658.clean_11 run0658.clean_12
    run0658.labels_tested run0658.labels_ok d

/-- The electron line of the word `ABCDBADC` with the external vertex in line 2. -/
def line0667 : List Point := [.ph 0, .ph 1, .ph 2, .probe, .ph 3, .ph 1, .ph 0, .ph 3, .ph 2]
/-- The run of `ABCDBADC` with the external vertex in line 2 gives its term. -/
theorem term0667 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host15.num line0667 ++ run0667.par_0.ls)) :
      HostLabels) * labelValue d run0667.r_20 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 15) (hostDots 15) d
        (bare 2 [0, 1, 2, 3, 1, 0, 3, 2] 3) :=
  term_of_host_run (M := Host15.products) (v := line0667) (P := run0667.par_0) (T := run0667.table)
    (ps := run0667.parts) (i := 15) (j := 16) (e := 20) (FY := run0667.FY) (FX := run0667.FX)
    (qs := run0667.labels) Host15.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0667.gram_ok
    (by decide +kernel) (by decide +kernel) run0667.reg_zero run0667.tested (by decide +kernel)
    run0667.entry_15 run0667.entry_16 run0667.entry_20 run0667.clean_15 run0667.clean_16
    run0667.labels_tested run0667.labels_ok d

/-- The electron line of the word `ABCDDABC` with the external vertex in line 2. -/
def line0679 : List Point := [.ph 0, .ph 1, .ph 2, .probe, .ph 3, .ph 3, .ph 0, .ph 1, .ph 2]
/-- The run of `ABCDDABC` with the external vertex in line 2 gives its term. -/
theorem term0679 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host11.num line0679 ++ run0679.par_0.ls)) :
      HostLabels) * labelValue d run0679.r_8 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 11) (hostDots 11) d
        (bare 2 [0, 1, 2, 3, 3, 0, 1, 2] 3) :=
  term_of_host_run (M := Host11.products) (v := line0679) (P := run0679.par_0) (T := run0679.table)
    (ps := run0679.parts) (i := 4) (j := 5) (e := 8) (FY := run0679.FY) (FX := run0679.FX)
    (qs := run0679.labels) Host11.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0679.gram_ok
    (by decide +kernel) (by decide +kernel) run0679.reg_zero run0679.tested (by decide +kernel)
    run0679.entry_4 run0679.entry_5 run0679.entry_8 run0679.clean_4 run0679.clean_5
    run0679.labels_tested run0679.labels_ok d

/-- The electron line of the word `ACBBDADC` with the external vertex in line 4. -/
def line0687 : List Point := [.ph 0, .ph 2, .ph 1, .ph 1, .ph 3, .probe, .ph 0, .ph 3, .ph 2]
/-- The run of `ACBBDADC` with the external vertex in line 4 gives its term. -/
theorem term0687 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host14.num line0687 ++ run0687.par_0.ls)) :
      HostLabels) * labelValue d run0687.r_7 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 14) (hostDots 14) d
        (bare 2 [0, 2, 1, 1, 3, 0, 3, 2] 5) :=
  term_of_host_run (M := Host14.products) (v := line0687) (P := run0687.par_0) (T := run0687.table)
    (ps := run0687.parts) (i := 4) (j := 5) (e := 7) (FY := run0687.FY) (FX := run0687.FX)
    (qs := run0687.labels) Host14.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0687.gram_ok
    (by decide +kernel) (by decide +kernel) run0687.reg_zero run0687.tested (by decide +kernel)
    run0687.entry_4 run0687.entry_5 run0687.entry_7 run0687.clean_4 run0687.clean_5
    run0687.labels_tested run0687.labels_ok d

/-- The electron line of the word `ACBBDADC` with the external vertex in line 2. -/
def line0688 : List Point := [.ph 0, .ph 2, .ph 1, .probe, .ph 1, .ph 3, .ph 0, .ph 3, .ph 2]
/-- The run of `ACBBDADC` with the external vertex in line 2 gives its term. -/
theorem term0688 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host14.num line0688 ++ run0688.par_0.ls)) :
      HostLabels) * labelValue d run0688.r_11 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 14) (hostDots 14) d
        (bare 2 [0, 2, 1, 1, 3, 0, 3, 2] 3) :=
  term_of_host_run (M := Host14.products) (v := line0688) (P := run0688.par_0) (T := run0688.table)
    (ps := run0688.parts) (i := 8) (j := 9) (e := 11) (FY := run0688.FY) (FX := run0688.FX)
    (qs := run0688.labels) Host14.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0688.gram_ok
    (by decide +kernel) (by decide +kernel) run0688.reg_zero run0688.tested (by decide +kernel)
    run0688.entry_8 run0688.entry_9 run0688.entry_11 run0688.clean_8 run0688.clean_9
    run0688.labels_tested run0688.labels_ok d

/-- The electron line of the word `ABCDCADB` with the external vertex in line 4. -/
def line0690 : List Point := [.ph 0, .ph 1, .ph 2, .ph 3, .ph 2, .probe, .ph 0, .ph 3, .ph 1]
/-- The run of `ABCDCADB` with the external vertex in line 4 gives its term. -/
theorem term0690 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host16.num line0690 ++ run0690.par_0.ls)) :
      HostLabels) * labelValue d run0690.r_16 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 16) (hostDots 16) d
        (bare 2 [0, 1, 2, 3, 2, 0, 3, 1] 5) :=
  term_of_host_run (M := Host16.products) (v := line0690) (P := run0690.par_0) (T := run0690.table)
    (ps := run0690.parts) (i := 10) (j := 11) (e := 16) (FY := run0690.FY) (FX := run0690.FX)
    (qs := run0690.labels) Host16.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0690.gram_ok
    (by decide +kernel) (by decide +kernel) run0690.reg_zero run0690.tested (by decide +kernel)
    run0690.entry_10 run0690.entry_11 run0690.entry_16 run0690.clean_10 run0690.clean_11
    run0690.labels_tested run0690.labels_ok d

/-- The electron line of the word `ABCDCADB` with the external vertex in line 2. -/
def line0691 : List Point := [.ph 0, .ph 1, .ph 2, .probe, .ph 3, .ph 2, .ph 0, .ph 3, .ph 1]
/-- The run of `ABCDCADB` with the external vertex in line 2 gives its term. -/
theorem term0691 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host16.num line0691 ++ run0691.par_0.ls)) :
      HostLabels) * labelValue d run0691.r_16 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 16) (hostDots 16) d
        (bare 2 [0, 1, 2, 3, 2, 0, 3, 1] 3) :=
  term_of_host_run (M := Host16.products) (v := line0691) (P := run0691.par_0) (T := run0691.table)
    (ps := run0691.parts) (i := 11) (j := 12) (e := 16) (FY := run0691.FY) (FX := run0691.FX)
    (qs := run0691.labels) Host16.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0691.gram_ok
    (by decide +kernel) (by decide +kernel) run0691.reg_zero run0691.tested (by decide +kernel)
    run0691.entry_11 run0691.entry_12 run0691.entry_16 run0691.clean_11 run0691.clean_12
    run0691.labels_tested run0691.labels_ok d

/-- The electron line of the word `ABCDDACB` with the external vertex in line 2. -/
def line0694 : List Point := [.ph 0, .ph 1, .ph 2, .probe, .ph 3, .ph 3, .ph 0, .ph 2, .ph 1]
/-- The run of `ABCDDACB` with the external vertex in line 2 gives its term. -/
theorem term0694 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host13.num line0694 ++ run0694.par_0.ls)) :
      HostLabels) * labelValue d run0694.r_6 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 13) (hostDots 13) d
        (bare 2 [0, 1, 2, 3, 3, 0, 2, 1] 3) :=
  term_of_host_run (M := Host13.products) (v := line0694) (P := run0694.par_0) (T := run0694.table)
    (ps := run0694.parts) (i := 3) (j := 4) (e := 6) (FY := run0694.FY) (FX := run0694.FX)
    (qs := run0694.labels) Host13.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0694.gram_ok
    (by decide +kernel) (by decide +kernel) run0694.reg_zero run0694.tested (by decide +kernel)
    run0694.entry_3 run0694.entry_4 run0694.entry_6 run0694.clean_3 run0694.clean_4
    run0694.labels_tested run0694.labels_ok d

/-- The electron line of the word `ABCDDACB` with the external vertex in line 4. -/
def line0695 : List Point := [.ph 0, .ph 1, .ph 2, .ph 3, .ph 3, .probe, .ph 0, .ph 2, .ph 1]
/-- The run of `ABCDDACB` with the external vertex in line 4 gives its term. -/
theorem term0695 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host13.num line0695 ++ run0695.par_0.ls)) :
      HostLabels) * labelValue d run0695.r_6 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 13) (hostDots 13) d
        (bare 2 [0, 1, 2, 3, 3, 0, 2, 1] 5) :=
  term_of_host_run (M := Host13.products) (v := line0695) (P := run0695.par_0) (T := run0695.table)
    (ps := run0695.parts) (i := 3) (j := 4) (e := 6) (FY := run0695.FY) (FX := run0695.FX)
    (qs := run0695.labels) Host13.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0695.gram_ok
    (by decide +kernel) (by decide +kernel) run0695.reg_zero run0695.tested (by decide +kernel)
    run0695.entry_3 run0695.entry_4 run0695.entry_6 run0695.clean_3 run0695.clean_4
    run0695.labels_tested run0695.labels_ok d

/-- The electron line of the word `ACBBDDAC` with the external vertex in line 2. -/
def line0778 : List Point := [.ph 0, .ph 2, .ph 1, .probe, .ph 1, .ph 3, .ph 3, .ph 0, .ph 2]
/-- The run of `ACBBDDAC` with the external vertex in line 2 gives its term. -/
theorem term0778 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host14.num line0778 ++ run0778.par_0.ls)) :
      HostLabels) * labelValue d run0778.r_6 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 14) (hostDots 14) d
        (bare 2 [0, 2, 1, 1, 3, 3, 0, 2] 3) :=
  term_of_host_run (M := Host14.products) (v := line0778) (P := run0778.par_0) (T := run0778.table)
    (ps := run0778.parts) (i := 3) (j := 4) (e := 6) (FY := run0778.FY) (FX := run0778.FX)
    (qs := run0778.labels) Host14.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0778.gram_ok
    (by decide +kernel) (by decide +kernel) run0778.reg_zero run0778.tested (by decide +kernel)
    run0778.entry_3 run0778.entry_4 run0778.entry_6 run0778.clean_3 run0778.clean_4
    run0778.labels_tested run0778.labels_ok d

end QED.FourLoop.GroupV.SetFive.Runs
