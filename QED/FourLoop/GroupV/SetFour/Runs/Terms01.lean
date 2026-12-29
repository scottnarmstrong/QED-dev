/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.TraceLabels.HostData
public import QED.FourLoop.GroupV.TraceLabels.HostRunTerm
public import QED.FourLoop.GroupV.SetFour.Runs.Run0383
public import QED.FourLoop.GroupV.SetFour.Runs.Run0385
public import QED.FourLoop.GroupV.SetFour.Runs.Run0392
public import QED.FourLoop.GroupV.SetFour.Runs.Run0394
public import QED.FourLoop.GroupV.SetFour.Runs.Run0402
public import QED.FourLoop.GroupV.SetFour.Runs.Run0404
public import QED.FourLoop.GroupV.SetFour.Runs.Run0406
public import QED.FourLoop.GroupV.SetFour.Runs.Run0415
public import QED.FourLoop.GroupV.SetFour.Runs.Run0418
public import QED.FourLoop.GroupV.SetFour.Runs.Run0421

/-!
# Terms of set four from their runs, part 1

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

/-- The electron line of the word `ABACBDCD` with the external vertex in line 3. -/
def line0383 : List Point := [.ph 0, .ph 1, .ph 0, .ph 2, .probe, .ph 1, .ph 3, .ph 2, .ph 3]
/-- The run of `ABACBDCD` with the external vertex in line 3 gives its term. -/
theorem term0383 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host0.num line0383 ++ run0383.par_0.ls)) :
      HostLabels) * labelValue d run0383.r_8 =
      ((64 / (1 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 0) (hostDots 0) d
        (bare 1 [0, 1, 0, 2, 1, 3, 2, 3] 4) :=
  term_of_host_run (M := Host0.products) (v := line0383) (P := run0383.par_0) (T := run0383.table)
    (ps := run0383.parts) (i := 5) (j := 6) (e := 8) (FY := run0383.FY) (FX := run0383.FX)
    (qs := run0383.labels) Host0.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0383.gram_ok
    (by decide +kernel) (by decide +kernel) run0383.reg_zero run0383.tested (by decide +kernel)
    run0383.entry_5 run0383.entry_6 run0383.entry_8 run0383.clean_5 run0383.clean_6
    run0383.labels_tested run0383.labels_ok d

/-- The electron line of the word `ABACBDDC` with the external vertex in line 3. -/
def line0385 : List Point := [.ph 0, .ph 1, .ph 0, .ph 2, .probe, .ph 1, .ph 3, .ph 3, .ph 2]
/-- The run of `ABACBDDC` with the external vertex in line 3 gives its term. -/
theorem term0385 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host0.num line0385 ++ run0385.par_0.ls)) :
      HostLabels) * labelValue d run0385.r_4 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 0) (hostDots 0) d
        (bare 2 [0, 1, 0, 2, 1, 3, 3, 2] 4) :=
  term_of_host_run (M := Host0.products) (v := line0385) (P := run0385.par_0) (T := run0385.table)
    (ps := run0385.parts) (i := 1) (j := 2) (e := 4) (FY := run0385.FY) (FX := run0385.FX)
    (qs := run0385.labels) Host0.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0385.gram_ok
    (by decide +kernel) (by decide +kernel) run0385.reg_zero run0385.tested (by decide +kernel)
    run0385.entry_1 run0385.entry_2 run0385.entry_4 run0385.clean_1 run0385.clean_2
    run0385.labels_tested run0385.labels_ok d

/-- The electron line of the word `ABACDBCD` with the external vertex in line 3. -/
def line0392 : List Point := [.ph 0, .ph 1, .ph 0, .ph 2, .probe, .ph 3, .ph 1, .ph 2, .ph 3]
/-- The run of `ABACDBCD` with the external vertex in line 3 gives its term. -/
theorem term0392 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host1.num line0392 ++ run0392.par_0.ls)) :
      HostLabels) * labelValue d run0392.r_16 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 1) (hostDots 1) d
        (bare 2 [0, 1, 0, 2, 3, 1, 2, 3] 4) :=
  term_of_host_run (M := Host1.products) (v := line0392) (P := run0392.par_0) (T := run0392.table)
    (ps := run0392.parts) (i := 8) (j := 9) (e := 16) (FY := run0392.FY) (FX := run0392.FX)
    (qs := run0392.labels) Host1.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0392.gram_ok
    (by decide +kernel) (by decide +kernel) run0392.reg_zero run0392.tested (by decide +kernel)
    run0392.entry_8 run0392.entry_9 run0392.entry_16 run0392.clean_8 run0392.clean_9
    run0392.labels_tested run0392.labels_ok d

/-- The electron line of the word `ABACDBDC` with the external vertex in line 3. -/
def line0394 : List Point := [.ph 0, .ph 1, .ph 0, .ph 2, .probe, .ph 3, .ph 1, .ph 3, .ph 2]
/-- The run of `ABACDBDC` with the external vertex in line 3 gives its term. -/
theorem term0394 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host2.num line0394 ++ run0394.par_0.ls)) :
      HostLabels) * labelValue d run0394.r_9 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 2) (hostDots 2) d
        (bare 2 [0, 1, 0, 2, 3, 1, 3, 2] 4) :=
  term_of_host_run (M := Host2.products) (v := line0394) (P := run0394.par_0) (T := run0394.table)
    (ps := run0394.parts) (i := 6) (j := 7) (e := 9) (FY := run0394.FY) (FX := run0394.FX)
    (qs := run0394.labels) Host2.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0394.gram_ok
    (by decide +kernel) (by decide +kernel) run0394.reg_zero run0394.tested (by decide +kernel)
    run0394.entry_6 run0394.entry_7 run0394.entry_9 run0394.clean_6 run0394.clean_7
    run0394.labels_tested run0394.labels_ok d

/-- The electron line of the word `ABACCDBD` with the external vertex in line 3. -/
def line0402 : List Point := [.ph 0, .ph 1, .ph 0, .ph 2, .probe, .ph 2, .ph 3, .ph 1, .ph 3]
/-- The run of `ABACCDBD` with the external vertex in line 3 gives its term. -/
theorem term0402 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host3.num line0402 ++ run0402.par_0.ls)) :
      HostLabels) * labelValue d run0402.r_6 =
      ((64 / (1 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 3) (hostDots 3) d
        (bare 1 [0, 1, 0, 2, 2, 3, 1, 3] 4) :=
  term_of_host_run (M := Host3.products) (v := line0402) (P := run0402.par_0) (T := run0402.table)
    (ps := run0402.parts) (i := 3) (j := 4) (e := 6) (FY := run0402.FY) (FX := run0402.FX)
    (qs := run0402.labels) Host3.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0402.gram_ok
    (by decide +kernel) (by decide +kernel) run0402.reg_zero run0402.tested (by decide +kernel)
    run0402.entry_3 run0402.entry_4 run0402.entry_6 run0402.clean_3 run0402.clean_4
    run0402.labels_tested run0402.labels_ok d

/-- The electron line of the word `ABACDCBD` with the external vertex in line 3. -/
def line0404 : List Point := [.ph 0, .ph 1, .ph 0, .ph 2, .probe, .ph 3, .ph 2, .ph 1, .ph 3]
/-- The run of `ABACDCBD` with the external vertex in line 3 gives its term. -/
theorem term0404 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host3.num line0404 ++ run0404.par_0.ls)) :
      HostLabels) * labelValue d run0404.r_12 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 3) (hostDots 3) d
        (bare 2 [0, 1, 0, 2, 3, 2, 1, 3] 4) :=
  term_of_host_run (M := Host3.products) (v := line0404) (P := run0404.par_0) (T := run0404.table)
    (ps := run0404.parts) (i := 8) (j := 9) (e := 12) (FY := run0404.FY) (FX := run0404.FX)
    (qs := run0404.labels) Host3.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0404.gram_ok
    (by decide +kernel) (by decide +kernel) run0404.reg_zero run0404.tested (by decide +kernel)
    run0404.entry_8 run0404.entry_9 run0404.entry_12 run0404.clean_8 run0404.clean_9
    run0404.labels_tested run0404.labels_ok d

/-- The electron line of the word `ABACDDBC` with the external vertex in line 3. -/
def line0406 : List Point := [.ph 0, .ph 1, .ph 0, .ph 2, .probe, .ph 3, .ph 3, .ph 1, .ph 2]
/-- The run of `ABACDDBC` with the external vertex in line 3 gives its term. -/
theorem term0406 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host2.num line0406 ++ run0406.par_0.ls)) :
      HostLabels) * labelValue d run0406.r_4 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 2) (hostDots 2) d
        (bare 2 [0, 1, 0, 2, 3, 3, 1, 2] 4) :=
  term_of_host_run (M := Host2.products) (v := line0406) (P := run0406.par_0) (T := run0406.table)
    (ps := run0406.parts) (i := 1) (j := 2) (e := 4) (FY := run0406.FY) (FX := run0406.FX)
    (qs := run0406.labels) Host2.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0406.gram_ok
    (by decide +kernel) (by decide +kernel) run0406.reg_zero run0406.tested (by decide +kernel)
    run0406.entry_1 run0406.entry_2 run0406.entry_4 run0406.clean_1 run0406.clean_2
    run0406.labels_tested run0406.labels_ok d

/-- The electron line of the word `ABACCDDB` with the external vertex in line 3. -/
def line0415 : List Point := [.ph 0, .ph 1, .ph 0, .ph 2, .probe, .ph 2, .ph 3, .ph 3, .ph 1]
/-- The run of `ABACCDDB` with the external vertex in line 3 gives its term. -/
theorem term0415 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host3.num line0415 ++ run0415.par_0.ls)) :
      HostLabels) * labelValue d run0415.r_4 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 3) (hostDots 3) d
        (bare 2 [0, 1, 0, 2, 2, 3, 3, 1] 4) :=
  term_of_host_run (M := Host3.products) (v := line0415) (P := run0415.par_0) (T := run0415.table)
    (ps := run0415.parts) (i := 1) (j := 2) (e := 4) (FY := run0415.FY) (FX := run0415.FX)
    (qs := run0415.labels) Host3.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0415.gram_ok
    (by decide +kernel) (by decide +kernel) run0415.reg_zero run0415.tested (by decide +kernel)
    run0415.entry_1 run0415.entry_2 run0415.entry_4 run0415.clean_1 run0415.clean_2
    run0415.labels_tested run0415.labels_ok d

/-- The electron line of the word `ABACDCDB` with the external vertex in line 3. -/
def line0418 : List Point := [.ph 0, .ph 1, .ph 0, .ph 2, .probe, .ph 3, .ph 2, .ph 3, .ph 1]
/-- The run of `ABACDCDB` with the external vertex in line 3 gives its term. -/
theorem term0418 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host3.num line0418 ++ run0418.par_0.ls)) :
      HostLabels) * labelValue d run0418.r_6 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 3) (hostDots 3) d
        (bare 2 [0, 1, 0, 2, 3, 2, 3, 1] 4) :=
  term_of_host_run (M := Host3.products) (v := line0418) (P := run0418.par_0) (T := run0418.table)
    (ps := run0418.parts) (i := 3) (j := 4) (e := 6) (FY := run0418.FY) (FX := run0418.FX)
    (qs := run0418.labels) Host3.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0418.gram_ok
    (by decide +kernel) (by decide +kernel) run0418.reg_zero run0418.tested (by decide +kernel)
    run0418.entry_3 run0418.entry_4 run0418.entry_6 run0418.clean_3 run0418.clean_4
    run0418.labels_tested run0418.labels_ok d

/-- The electron line of the word `ABACDDCB` with the external vertex in line 3. -/
def line0421 : List Point := [.ph 0, .ph 1, .ph 0, .ph 2, .probe, .ph 3, .ph 3, .ph 2, .ph 1]
/-- The run of `ABACDDCB` with the external vertex in line 3 gives its term. -/
theorem term0421 (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host1.num line0421 ++ run0421.par_0.ls)) :
      HostLabels) * labelValue d run0421.r_4 =
      ((64 / (2 : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons 1) (hostDots 1) d
        (bare 2 [0, 1, 0, 2, 3, 3, 2, 1] 4) :=
  term_of_host_run (M := Host1.products) (v := line0421) (P := run0421.par_0) (T := run0421.table)
    (ps := run0421.parts) (i := 1) (j := 2) (e := 4) (FY := run0421.FY) (FX := run0421.FX)
    (qs := run0421.labels) Host1.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl run0421.gram_ok
    (by decide +kernel) (by decide +kernel) run0421.reg_zero run0421.tested (by decide +kernel)
    run0421.entry_1 run0421.entry_2 run0421.entry_4 run0421.clean_1 run0421.clean_2
    run0421.labels_tested run0421.labels_ok d

end QED.FourLoop.GroupV.SetFour.Runs
