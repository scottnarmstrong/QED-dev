/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.TraceLabels.HostData
public import QED.FourLoop.GroupV.TraceLabels.HostRunTerm
public import QED.FourLoop.GroupV.SetOne.Runs.Run0809
public import QED.FourLoop.GroupV.SetOne.Runs.Run0812
public import QED.FourLoop.GroupV.SetOne.Runs.Run0827
public import QED.FourLoop.GroupV.SetOne.Runs.Run0842

/-!
# Terms of set one from their runs, part 8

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

/-- The electron line of the word `BAACDCDB` with the external vertex in line 6. -/
def line0809 : List Point := [.ph 1, .ph 0, .ph 0, .ph 2, .ph 3, .ph 2, .ph 3, .probe, .ph 1]
/-- The run of `BAACDCDB` with the external vertex in line 6 gives its term. -/
theorem term0809 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host3.num line0809 ++ run0809.par_0.ls)) :
      HostLabels) * labelValue d run0809.r_4 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 3) (hostDots 3) d
        (bare 2 [1, 0, 0, 2, 3, 2, 3, 1] 7) :=
  term_of_host_run (M := Host3.products) (v := line0809) (P := run0809.par_0) (T := run0809.table)
    (ps := run0809.parts) (i := 1) (j := 2) (e := 4) (FY := run0809.FY) (FX := run0809.FX)
    (qs := run0809.labels) Host3.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0809.gram_ok
    (by decide +kernel) (by decide +kernel) run0809.reg_zero run0809.tested (by decide +kernel)
    run0809.entry_1 run0809.entry_2 run0809.entry_4 run0809.clean_1 run0809.clean_2
    run0809.labels_tested run0809.labels_ok d

/-- The electron line of the word `BAACDDCB` with the external vertex in line 6. -/
def line0812 : List Point := [.ph 1, .ph 0, .ph 0, .ph 2, .ph 3, .ph 3, .ph 2, .probe, .ph 1]
/-- The run of `BAACDDCB` with the external vertex in line 6 gives its term. -/
theorem term0812 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host1.num line0812 ++ run0812.par_0.ls)) :
      HostLabels) * labelValue d run0812.r_4 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 1) (hostDots 1) d
        (bare 2 [1, 0, 0, 2, 3, 3, 2, 1] 7) :=
  term_of_host_run (M := Host1.products) (v := line0812) (P := run0812.par_0) (T := run0812.table)
    (ps := run0812.parts) (i := 1) (j := 2) (e := 4) (FY := run0812.FY) (FX := run0812.FX)
    (qs := run0812.labels) Host1.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0812.gram_ok
    (by decide +kernel) (by decide +kernel) run0812.reg_zero run0812.tested (by decide +kernel)
    run0812.entry_1 run0812.entry_2 run0812.entry_4 run0812.clean_1 run0812.clean_2
    run0812.labels_tested run0812.labels_ok d

/-- The electron line of the word `CDBDAABC` with the external vertex in line 6. -/
def line0827 : List Point := [.ph 2, .ph 3, .ph 1, .ph 3, .ph 0, .ph 0, .ph 1, .probe, .ph 2]
/-- The run of `CDBDAABC` with the external vertex in line 6 gives its term. -/
theorem term0827 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host5.num line0827 ++ run0827.par_0.ls)) :
      HostLabels) * labelValue d run0827.r_4 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 5) (hostDots 5) d
        (bare 2 [2, 3, 1, 3, 0, 0, 1, 2] 7) :=
  term_of_host_run (M := Host5.products) (v := line0827) (P := run0827.par_0) (T := run0827.table)
    (ps := run0827.parts) (i := 1) (j := 2) (e := 4) (FY := run0827.FY) (FX := run0827.FX)
    (qs := run0827.labels) Host5.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0827.gram_ok
    (by decide +kernel) (by decide +kernel) run0827.reg_zero run0827.tested (by decide +kernel)
    run0827.entry_1 run0827.entry_2 run0827.entry_4 run0827.clean_1 run0827.clean_2
    run0827.labels_tested run0827.labels_ok d

/-- The electron line of the word `BACDADCB` with the external vertex in line 6. -/
def line0842 : List Point := [.ph 1, .ph 0, .ph 2, .ph 3, .ph 0, .ph 3, .ph 2, .probe, .ph 1]
/-- The run of `BACDADCB` with the external vertex in line 6 gives its term. -/
theorem term0842 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host13.num line0842 ++ run0842.par_0.ls)) :
      HostLabels) * labelValue d run0842.r_6 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 13) (hostDots 13) d
        (bare 2 [1, 0, 2, 3, 0, 3, 2, 1] 7) :=
  term_of_host_run (M := Host13.products) (v := line0842) (P := run0842.par_0) (T := run0842.table)
    (ps := run0842.parts) (i := 3) (j := 4) (e := 6) (FY := run0842.FY) (FX := run0842.FX)
    (qs := run0842.labels) Host13.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0842.gram_ok
    (by decide +kernel) (by decide +kernel) run0842.reg_zero run0842.tested (by decide +kernel)
    run0842.entry_3 run0842.entry_4 run0842.entry_6 run0842.clean_3 run0842.clean_4
    run0842.labels_tested run0842.labels_ok d

end QED.FourLoop.GroupV.SetOne.Runs
