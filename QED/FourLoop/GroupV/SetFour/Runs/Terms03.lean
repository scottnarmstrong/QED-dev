/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.TraceLabels.HostData
public import QED.FourLoop.GroupV.TraceLabels.HostRunTerm
public import QED.FourLoop.GroupV.SetFour.Runs.Run0610
public import QED.FourLoop.GroupV.SetFour.Runs.Run0649
public import QED.FourLoop.GroupV.SetFour.Runs.Run0685
public import QED.FourLoop.GroupV.SetFour.Runs.Run0775
public import QED.FourLoop.GroupV.SetFour.Runs.Run0808
public import QED.FourLoop.GroupV.SetFour.Runs.Run0811
public import QED.FourLoop.GroupV.SetFour.Runs.Run0814
public import QED.FourLoop.GroupV.SetFour.Runs.Run0826
public import QED.FourLoop.GroupV.SetFour.Runs.Run0829
public import QED.FourLoop.GroupV.SetFour.Runs.Run0880

/-!
# Terms of set four from their runs, part 3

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

namespace QED.FourLoop.GroupV.SetFour.Runs

/-- The electron line of the word `CBDDCAAB` with the external vertex in line 3. -/
def line0610 : List Point := [.ph 2, .ph 1, .ph 3, .ph 3, .probe, .ph 2, .ph 0, .ph 0, .ph 1]
/-- The run of `CBDDCAAB` with the external vertex in line 3 gives its term. -/
theorem term0610 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host2.num line0610 ++ run0610.par_0.ls)) :
      HostLabels) * labelValue d run0610.r_4 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 2) (hostDots 2) d
        (bare 2 [2, 1, 3, 3, 2, 0, 0, 1] 4) :=
  term_of_host_run (M := Host2.products) (v := line0610) (P := run0610.par_0) (T := run0610.table)
    (ps := run0610.parts) (i := 1) (j := 2) (e := 4) (FY := run0610.FY) (FX := run0610.FX)
    (qs := run0610.labels) Host2.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0610.gram_ok
    (by decide +kernel) (by decide +kernel) run0610.reg_zero run0610.tested (by decide +kernel)
    run0610.entry_1 run0610.entry_2 run0610.entry_4 run0610.clean_1 run0610.clean_2
    run0610.labels_tested run0610.labels_ok d

/-- The electron line of the word `ABCBDADC` with the external vertex in line 3. -/
def line0649 : List Point := [.ph 0, .ph 1, .ph 2, .ph 1, .probe, .ph 3, .ph 0, .ph 3, .ph 2]
/-- The run of `ABCBDADC` with the external vertex in line 3 gives its term. -/
theorem term0649 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host14.num line0649 ++ run0649.par_0.ls)) :
      HostLabels) * labelValue d run0649.r_12 =
      ((64 / (1 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 14) (hostDots 14) d
        (bare 1 [0, 1, 2, 1, 3, 0, 3, 2] 4) :=
  term_of_host_run (M := Host14.products) (v := line0649) (P := run0649.par_0) (T := run0649.table)
    (ps := run0649.parts) (i := 8) (j := 9) (e := 12) (FY := run0649.FY) (FX := run0649.FX)
    (qs := run0649.labels) Host14.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0649.gram_ok
    (by decide +kernel) (by decide +kernel) run0649.reg_zero run0649.tested (by decide +kernel)
    run0649.entry_8 run0649.entry_9 run0649.entry_12 run0649.clean_8 run0649.clean_9
    run0649.labels_tested run0649.labels_ok d

/-- The electron line of the word `ACBBDADC` with the external vertex in line 3. -/
def line0685 : List Point := [.ph 0, .ph 2, .ph 1, .ph 1, .probe, .ph 3, .ph 0, .ph 3, .ph 2]
/-- The run of `ACBBDADC` with the external vertex in line 3 gives its term. -/
theorem term0685 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host14.num line0685 ++ run0685.par_0.ls)) :
      HostLabels) * labelValue d run0685.r_6 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 14) (hostDots 14) d
        (bare 2 [0, 2, 1, 1, 3, 0, 3, 2] 4) :=
  term_of_host_run (M := Host14.products) (v := line0685) (P := run0685.par_0) (T := run0685.table)
    (ps := run0685.parts) (i := 3) (j := 4) (e := 6) (FY := run0685.FY) (FX := run0685.FX)
    (qs := run0685.labels) Host14.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0685.gram_ok
    (by decide +kernel) (by decide +kernel) run0685.reg_zero run0685.tested (by decide +kernel)
    run0685.entry_3 run0685.entry_4 run0685.entry_6 run0685.clean_3 run0685.clean_4
    run0685.labels_tested run0685.labels_ok d

/-- The electron line of the word `ACBBDDAC` with the external vertex in line 3. -/
def line0775 : List Point := [.ph 0, .ph 2, .ph 1, .ph 1, .probe, .ph 3, .ph 3, .ph 0, .ph 2]
/-- The run of `ACBBDDAC` with the external vertex in line 3 gives its term. -/
theorem term0775 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host14.num line0775 ++ run0775.par_0.ls)) :
      HostLabels) * labelValue d run0775.r_4 =
      ((64 / (1 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 14) (hostDots 14) d
        (bare 1 [0, 2, 1, 1, 3, 3, 0, 2] 4) :=
  term_of_host_run (M := Host14.products) (v := line0775) (P := run0775.par_0) (T := run0775.table)
    (ps := run0775.parts) (i := 1) (j := 2) (e := 4) (FY := run0775.FY) (FX := run0775.FX)
    (qs := run0775.labels) Host14.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0775.gram_ok
    (by decide +kernel) (by decide +kernel) run0775.reg_zero run0775.tested (by decide +kernel)
    run0775.entry_1 run0775.entry_2 run0775.entry_4 run0775.clean_1 run0775.clean_2
    run0775.labels_tested run0775.labels_ok d

/-- The electron line of the word `BAACCDDB` with the external vertex in line 3. -/
def line0808 : List Point := [.ph 1, .ph 0, .ph 0, .ph 2, .probe, .ph 2, .ph 3, .ph 3, .ph 1]
/-- The run of `BAACCDDB` with the external vertex in line 3 gives its term. -/
theorem term0808 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host3.num line0808 ++ run0808.par_0.ls)) :
      HostLabels) * labelValue d run0808.r_4 =
      ((64 / (1 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 3) (hostDots 3) d
        (bare 1 [1, 0, 0, 2, 2, 3, 3, 1] 4) :=
  term_of_host_run (M := Host3.products) (v := line0808) (P := run0808.par_0) (T := run0808.table)
    (ps := run0808.parts) (i := 1) (j := 2) (e := 4) (FY := run0808.FY) (FX := run0808.FX)
    (qs := run0808.labels) Host3.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0808.gram_ok
    (by decide +kernel) (by decide +kernel) run0808.reg_zero run0808.tested (by decide +kernel)
    run0808.entry_1 run0808.entry_2 run0808.entry_4 run0808.clean_1 run0808.clean_2
    run0808.labels_tested run0808.labels_ok d

/-- The electron line of the word `BAACDCDB` with the external vertex in line 3. -/
def line0811 : List Point := [.ph 1, .ph 0, .ph 0, .ph 2, .probe, .ph 3, .ph 2, .ph 3, .ph 1]
/-- The run of `BAACDCDB` with the external vertex in line 3 gives its term. -/
theorem term0811 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host3.num line0811 ++ run0811.par_0.ls)) :
      HostLabels) * labelValue d run0811.r_4 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 3) (hostDots 3) d
        (bare 2 [1, 0, 0, 2, 3, 2, 3, 1] 4) :=
  term_of_host_run (M := Host3.products) (v := line0811) (P := run0811.par_0) (T := run0811.table)
    (ps := run0811.parts) (i := 1) (j := 2) (e := 4) (FY := run0811.FY) (FX := run0811.FX)
    (qs := run0811.labels) Host3.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0811.gram_ok
    (by decide +kernel) (by decide +kernel) run0811.reg_zero run0811.tested (by decide +kernel)
    run0811.entry_1 run0811.entry_2 run0811.entry_4 run0811.clean_1 run0811.clean_2
    run0811.labels_tested run0811.labels_ok d

/-- The electron line of the word `BAACDDCB` with the external vertex in line 3. -/
def line0814 : List Point := [.ph 1, .ph 0, .ph 0, .ph 2, .probe, .ph 3, .ph 3, .ph 2, .ph 1]
/-- The run of `BAACDDCB` with the external vertex in line 3 gives its term. -/
theorem term0814 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host1.num line0814 ++ run0814.par_0.ls)) :
      HostLabels) * labelValue d run0814.r_4 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 1) (hostDots 1) d
        (bare 2 [1, 0, 0, 2, 3, 3, 2, 1] 4) :=
  term_of_host_run (M := Host1.products) (v := line0814) (P := run0814.par_0) (T := run0814.table)
    (ps := run0814.parts) (i := 1) (j := 2) (e := 4) (FY := run0814.FY) (FX := run0814.FX)
    (qs := run0814.labels) Host1.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0814.gram_ok
    (by decide +kernel) (by decide +kernel) run0814.reg_zero run0814.tested (by decide +kernel)
    run0814.entry_1 run0814.entry_2 run0814.entry_4 run0814.clean_1 run0814.clean_2
    run0814.labels_tested run0814.labels_ok d

/-- The electron line of the word `BACADCDB` with the external vertex in line 3. -/
def line0826 : List Point := [.ph 1, .ph 0, .ph 2, .ph 0, .probe, .ph 3, .ph 2, .ph 3, .ph 1]
/-- The run of `BACADCDB` with the external vertex in line 3 gives its term. -/
theorem term0826 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host7.num line0826 ++ run0826.par_0.ls)) :
      HostLabels) * labelValue d run0826.r_7 =
      ((64 / (1 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 7) (hostDots 7) d
        (bare 1 [1, 0, 2, 0, 3, 2, 3, 1] 4) :=
  term_of_host_run (M := Host7.products) (v := line0826) (P := run0826.par_0) (T := run0826.table)
    (ps := run0826.parts) (i := 4) (j := 5) (e := 7) (FY := run0826.FY) (FX := run0826.FX)
    (qs := run0826.labels) Host7.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0826.gram_ok
    (by decide +kernel) (by decide +kernel) run0826.reg_zero run0826.tested (by decide +kernel)
    run0826.entry_4 run0826.entry_5 run0826.entry_7 run0826.clean_4 run0826.clean_5
    run0826.labels_tested run0826.labels_ok d

/-- The electron line of the word `CDBDAABC` with the external vertex in line 3. -/
def line0829 : List Point := [.ph 2, .ph 3, .ph 1, .ph 3, .probe, .ph 0, .ph 0, .ph 1, .ph 2]
/-- The run of `CDBDAABC` with the external vertex in line 3 gives its term. -/
theorem term0829 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host5.num line0829 ++ run0829.par_0.ls)) :
      HostLabels) * labelValue d run0829.r_4 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 5) (hostDots 5) d
        (bare 2 [2, 3, 1, 3, 0, 0, 1, 2] 4) :=
  term_of_host_run (M := Host5.products) (v := line0829) (P := run0829.par_0) (T := run0829.table)
    (ps := run0829.parts) (i := 1) (j := 2) (e := 4) (FY := run0829.FY) (FX := run0829.FX)
    (qs := run0829.labels) Host5.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0829.gram_ok
    (by decide +kernel) (by decide +kernel) run0829.reg_zero run0829.tested (by decide +kernel)
    run0829.entry_1 run0829.entry_2 run0829.entry_4 run0829.clean_1 run0829.clean_2
    run0829.labels_tested run0829.labels_ok d

/-- The electron line of the word `CBAADDBC` with the external vertex in line 3. -/
def line0880 : List Point := [.ph 2, .ph 1, .ph 0, .ph 0, .probe, .ph 3, .ph 3, .ph 1, .ph 2]
/-- The run of `CBAADDBC` with the external vertex in line 3 gives its term. -/
theorem term0880 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host5.num line0880 ++ run0880.par_0.ls)) :
      HostLabels) * labelValue d run0880.r_4 =
      ((64 / (1 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 5) (hostDots 5) d
        (bare 1 [2, 1, 0, 0, 3, 3, 1, 2] 4) :=
  term_of_host_run (M := Host5.products) (v := line0880) (P := run0880.par_0) (T := run0880.table)
    (ps := run0880.parts) (i := 1) (j := 2) (e := 4) (FY := run0880.FY) (FX := run0880.FX)
    (qs := run0880.labels) Host5.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0880.gram_ok
    (by decide +kernel) (by decide +kernel) run0880.reg_zero run0880.tested (by decide +kernel)
    run0880.entry_1 run0880.entry_2 run0880.entry_4 run0880.clean_1 run0880.clean_2
    run0880.labels_tested run0880.labels_ok d

end QED.FourLoop.GroupV.SetFour.Runs
