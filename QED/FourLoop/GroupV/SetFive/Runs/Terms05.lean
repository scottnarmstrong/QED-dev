/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.TraceLabels.HostData
public import QED.FourLoop.GroupV.TraceLabels.HostRunTerm
public import QED.FourLoop.GroupV.SetFive.Runs.Run0781
public import QED.FourLoop.GroupV.SetFive.Runs.Run0784
public import QED.FourLoop.GroupV.SetFive.Runs.Run0813
public import QED.FourLoop.GroupV.SetFive.Runs.Run0816
public import QED.FourLoop.GroupV.SetFive.Runs.Run0831
public import QED.FourLoop.GroupV.SetFive.Runs.Run0841
public import QED.FourLoop.GroupV.SetFive.Runs.Run0844
public import QED.FourLoop.GroupV.SetFive.Runs.Run0846
public import QED.FourLoop.GroupV.SetFive.Runs.Run0856
public import QED.FourLoop.GroupV.SetFive.Runs.Run0859

/-!
# Terms of set five from their runs, part 5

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

/-- The electron line of the word `ABCDCDAB` with the external vertex in line 2. -/
def line0781 : List Point := [.ph 0, .ph 1, .ph 2, .probe, .ph 3, .ph 2, .ph 3, .ph 0, .ph 1]
/-- The run of `ABCDCDAB` with the external vertex in line 2 gives its term. -/
theorem term0781 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host16.num line0781 ++ run0781.par_0.ls)) :
      HostLabels) * labelValue d run0781.r_9 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 16) (hostDots 16) d
        (bare 2 [0, 1, 2, 3, 2, 3, 0, 1] 3) :=
  term_of_host_run (M := Host16.products) (v := line0781) (P := run0781.par_0) (T := run0781.table)
    (ps := run0781.parts) (i := 6) (j := 7) (e := 9) (FY := run0781.FY) (FX := run0781.FX)
    (qs := run0781.labels) Host16.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0781.gram_ok
    (by decide +kernel) (by decide +kernel) run0781.reg_zero run0781.tested (by decide +kernel)
    run0781.entry_6 run0781.entry_7 run0781.entry_9 run0781.clean_6 run0781.clean_7
    run0781.labels_tested run0781.labels_ok d

/-- The electron line of the word `ABCDDCAB` with the external vertex in line 2. -/
def line0784 : List Point := [.ph 0, .ph 1, .ph 2, .probe, .ph 3, .ph 3, .ph 2, .ph 0, .ph 1]
/-- The run of `ABCDDCAB` with the external vertex in line 2 gives its term. -/
theorem term0784 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host12.num line0784 ++ run0784.par_0.ls)) :
      HostLabels) * labelValue d run0784.r_6 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 12) (hostDots 12) d
        (bare 2 [0, 1, 2, 3, 3, 2, 0, 1] 3) :=
  term_of_host_run (M := Host12.products) (v := line0784) (P := run0784.par_0) (T := run0784.table)
    (ps := run0784.parts) (i := 3) (j := 4) (e := 6) (FY := run0784.FY) (FX := run0784.FX)
    (qs := run0784.labels) Host12.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0784.gram_ok
    (by decide +kernel) (by decide +kernel) run0784.reg_zero run0784.tested (by decide +kernel)
    run0784.entry_3 run0784.entry_4 run0784.entry_6 run0784.clean_3 run0784.clean_4
    run0784.labels_tested run0784.labels_ok d

/-- The electron line of the word `BAACDCDB` with the external vertex in line 4. -/
def line0813 : List Point := [.ph 1, .ph 0, .ph 0, .ph 2, .ph 3, .probe, .ph 2, .ph 3, .ph 1]
/-- The run of `BAACDCDB` with the external vertex in line 4 gives its term. -/
theorem term0813 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host3.num line0813 ++ run0813.par_0.ls)) :
      HostLabels) * labelValue d run0813.r_6 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 3) (hostDots 3) d
        (bare 2 [1, 0, 0, 2, 3, 2, 3, 1] 5) :=
  term_of_host_run (M := Host3.products) (v := line0813) (P := run0813.par_0) (T := run0813.table)
    (ps := run0813.parts) (i := 3) (j := 4) (e := 6) (FY := run0813.FY) (FX := run0813.FX)
    (qs := run0813.labels) Host3.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0813.gram_ok
    (by decide +kernel) (by decide +kernel) run0813.reg_zero run0813.tested (by decide +kernel)
    run0813.entry_3 run0813.entry_4 run0813.entry_6 run0813.clean_3 run0813.clean_4
    run0813.labels_tested run0813.labels_ok d

/-- The electron line of the word `BAACDDCB` with the external vertex in line 4. -/
def line0816 : List Point := [.ph 1, .ph 0, .ph 0, .ph 2, .ph 3, .probe, .ph 3, .ph 2, .ph 1]
/-- The run of `BAACDDCB` with the external vertex in line 4 gives its term. -/
theorem term0816 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host1.num line0816 ++ run0816.par_0.ls)) :
      HostLabels) * labelValue d run0816.r_4 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 1) (hostDots 1) d
        (bare 2 [1, 0, 0, 2, 3, 3, 2, 1] 5) :=
  term_of_host_run (M := Host1.products) (v := line0816) (P := run0816.par_0) (T := run0816.table)
    (ps := run0816.parts) (i := 1) (j := 2) (e := 4) (FY := run0816.FY) (FX := run0816.FX)
    (qs := run0816.labels) Host1.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0816.gram_ok
    (by decide +kernel) (by decide +kernel) run0816.reg_zero run0816.tested (by decide +kernel)
    run0816.entry_1 run0816.entry_2 run0816.entry_4 run0816.clean_1 run0816.clean_2
    run0816.labels_tested run0816.labels_ok d

/-- The electron line of the word `CDBDAABC` with the external vertex in line 4. -/
def line0831 : List Point := [.ph 2, .ph 3, .ph 1, .ph 3, .ph 0, .probe, .ph 0, .ph 1, .ph 2]
/-- The run of `CDBDAABC` with the external vertex in line 4 gives its term. -/
theorem term0831 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host5.num line0831 ++ run0831.par_0.ls)) :
      HostLabels) * labelValue d run0831.r_8 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 5) (hostDots 5) d
        (bare 2 [2, 3, 1, 3, 0, 0, 1, 2] 5) :=
  term_of_host_run (M := Host5.products) (v := line0831) (P := run0831.par_0) (T := run0831.table)
    (ps := run0831.parts) (i := 5) (j := 6) (e := 8) (FY := run0831.FY) (FX := run0831.FX)
    (qs := run0831.labels) Host5.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0831.gram_ok
    (by decide +kernel) (by decide +kernel) run0831.reg_zero run0831.tested (by decide +kernel)
    run0831.entry_5 run0831.entry_6 run0831.entry_8 run0831.clean_5 run0831.clean_6
    run0831.labels_tested run0831.labels_ok d

/-- The electron line of the word `BACADCDB` with the external vertex in line 2. -/
def line0841 : List Point := [.ph 1, .ph 0, .ph 2, .probe, .ph 0, .ph 3, .ph 2, .ph 3, .ph 1]
/-- The run of `BACADCDB` with the external vertex in line 2 gives its term. -/
theorem term0841 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host7.num line0841 ++ run0841.par_0.ls)) :
      HostLabels) * labelValue d run0841.r_10 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 7) (hostDots 7) d
        (bare 2 [1, 0, 2, 0, 3, 2, 3, 1] 3) :=
  term_of_host_run (M := Host7.products) (v := line0841) (P := run0841.par_0) (T := run0841.table)
    (ps := run0841.parts) (i := 5) (j := 6) (e := 10) (FY := run0841.FY) (FX := run0841.FX)
    (qs := run0841.labels) Host7.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0841.gram_ok
    (by decide +kernel) (by decide +kernel) run0841.reg_zero run0841.tested (by decide +kernel)
    run0841.entry_5 run0841.entry_6 run0841.entry_10 run0841.clean_5 run0841.clean_6
    run0841.labels_tested run0841.labels_ok d

/-- The electron line of the word `CDBDAABC` with the external vertex in line 2. -/
def line0844 : List Point := [.ph 2, .ph 3, .ph 1, .probe, .ph 3, .ph 0, .ph 0, .ph 1, .ph 2]
/-- The run of `CDBDAABC` with the external vertex in line 2 gives its term. -/
theorem term0844 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host5.num line0844 ++ run0844.par_0.ls)) :
      HostLabels) * labelValue d run0844.r_6 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 5) (hostDots 5) d
        (bare 2 [2, 3, 1, 3, 0, 0, 1, 2] 3) :=
  term_of_host_run (M := Host5.products) (v := line0844) (P := run0844.par_0) (T := run0844.table)
    (ps := run0844.parts) (i := 3) (j := 4) (e := 6) (FY := run0844.FY) (FX := run0844.FX)
    (qs := run0844.labels) Host5.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0844.gram_ok
    (by decide +kernel) (by decide +kernel) run0844.reg_zero run0844.tested (by decide +kernel)
    run0844.entry_3 run0844.entry_4 run0844.entry_6 run0844.clean_3 run0844.clean_4
    run0844.labels_tested run0844.labels_ok d

/-- The electron line of the word `BACDADCB` with the external vertex in line 4. -/
def line0846 : List Point := [.ph 1, .ph 0, .ph 2, .ph 3, .ph 0, .probe, .ph 3, .ph 2, .ph 1]
/-- The run of `BACDADCB` with the external vertex in line 4 gives its term. -/
theorem term0846 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host13.num line0846 ++ run0846.par_0.ls)) :
      HostLabels) * labelValue d run0846.r_12 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 13) (hostDots 13) d
        (bare 2 [1, 0, 2, 3, 0, 3, 2, 1] 5) :=
  term_of_host_run (M := Host13.products) (v := line0846) (P := run0846.par_0) (T := run0846.table)
    (ps := run0846.parts) (i := 8) (j := 9) (e := 12) (FY := run0846.FY) (FX := run0846.FX)
    (qs := run0846.labels) Host13.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0846.gram_ok
    (by decide +kernel) (by decide +kernel) run0846.reg_zero run0846.tested (by decide +kernel)
    run0846.entry_8 run0846.entry_9 run0846.entry_12 run0846.clean_8 run0846.clean_9
    run0846.labels_tested run0846.labels_ok d

/-- The electron line of the word `BACDACDB` with the external vertex in line 2. -/
def line0856 : List Point := [.ph 1, .ph 0, .ph 2, .probe, .ph 3, .ph 0, .ph 2, .ph 3, .ph 1]
/-- The run of `BACDACDB` with the external vertex in line 2 gives its term. -/
theorem term0856 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host12.num line0856 ++ run0856.par_0.ls)) :
      HostLabels) * labelValue d run0856.r_15 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 12) (hostDots 12) d
        (bare 2 [1, 0, 2, 3, 0, 2, 3, 1] 3) :=
  term_of_host_run (M := Host12.products) (v := line0856) (P := run0856.par_0) (T := run0856.table)
    (ps := run0856.parts) (i := 10) (j := 11) (e := 15) (FY := run0856.FY) (FX := run0856.FX)
    (qs := run0856.labels) Host12.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0856.gram_ok
    (by decide +kernel) (by decide +kernel) run0856.reg_zero run0856.tested (by decide +kernel)
    run0856.entry_10 run0856.entry_11 run0856.entry_15 run0856.clean_10 run0856.clean_11
    run0856.labels_tested run0856.labels_ok d

/-- The electron line of the word `BACDADCB` with the external vertex in line 2. -/
def line0859 : List Point := [.ph 1, .ph 0, .ph 2, .probe, .ph 3, .ph 0, .ph 3, .ph 2, .ph 1]
/-- The run of `BACDADCB` with the external vertex in line 2 gives its term. -/
theorem term0859 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host13.num line0859 ++ run0859.par_0.ls)) :
      HostLabels) * labelValue d run0859.r_13 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 13) (hostDots 13) d
        (bare 2 [1, 0, 2, 3, 0, 3, 2, 1] 3) :=
  term_of_host_run (M := Host13.products) (v := line0859) (P := run0859.par_0) (T := run0859.table)
    (ps := run0859.parts) (i := 9) (j := 10) (e := 13) (FY := run0859.FY) (FX := run0859.FX)
    (qs := run0859.labels) Host13.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0859.gram_ok
    (by decide +kernel) (by decide +kernel) run0859.reg_zero run0859.tested (by decide +kernel)
    run0859.entry_9 run0859.entry_10 run0859.entry_13 run0859.clean_9 run0859.clean_10
    run0859.labels_tested run0859.labels_ok d

end QED.FourLoop.GroupV.SetFive.Runs
