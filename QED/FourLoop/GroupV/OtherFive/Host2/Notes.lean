/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.FactorRuns.Lines14
public import QED.FourLoop.GroupV.FactorRuns.Lines15
public import QED.FourLoop.GroupV.FactorRuns.Lines16
public import QED.FourLoop.GroupV.FactorRuns.Lines17
public import QED.FourLoop.GroupV.FactorRuns.Lines18
public import QED.FourLoop.GroupV.FactorRuns.Lines19
public import QED.FourLoop.GroupV.FactorRuns.Lines20
public import QED.FourLoop.GroupV.FactorRuns.Lines21
public import QED.FourLoop.GroupV.FactorRuns.Lines22
public import QED.FourLoop.GroupV.FactorRuns.Lines23
public import QED.FourLoop.GroupV.OtherFive.Host2.Long
public import QED.FourLoop.GroupV.SetFive.Runs.Terms01
public import QED.FourLoop.GroupV.SetFive.Runs.Terms03
public import QED.FourLoop.GroupV.SetFour.Runs.Terms01
public import QED.FourLoop.GroupV.SetFour.Runs.Terms02
public import QED.FourLoop.GroupV.SetFour.Runs.Terms03
public import QED.FourLoop.GroupV.SetOne.Runs.Terms01
public import QED.FourLoop.GroupV.SetOne.Runs.Terms02
public import QED.FourLoop.GroupV.SetOne.Runs.Terms04
public import QED.FourLoop.GroupV.SetOne.Runs.Terms05
public import QED.FourLoop.GroupV.SetTwo.Runs.Terms01
public import QED.FourLoop.GroupV.SetTwo.Runs.Terms02
public import QED.FourLoop.GroupV.SetTwo.Runs.Terms03
public import QED.FourLoop.GroupV.SetTwo.Runs.Terms04
public import QED.FourLoop.GroupV.SetTwo.Runs.Terms05
public import QED.FourLoop.GroupV.OtherFive.Host2.Small
public import QED.FourLoop.GroupV.OtherFive.Host2.Blocks
public meta import QED.FourLoop.GroupV.ListText

/-!
# The sources of the host 2

`note..`: the shifts and factors of each source; `source..`: what the source stands for;
`table..`: the small products of the terms with the same long factor. Written by a program.
-/

@[expose] public section

open QED.DimReg QED.DimReg.GaussCert
open QED.FourLoop.LineTrace.PackedSound QED.FourLoop.LineTrace.PackedSound.Groups
open QED.FourLoop.GroupV QED.FourLoop.GroupV.TraceLabels
open QED.FourLoop.GroupV.Word hiding Point

namespace QED.FourLoop.GroupV.OtherFive.Host2
noncomputable section

/-- The shift and the factor of the word with the run `run0427`. -/
def note0427 : List (ℕ × List ℤ) := [(2742000650871781990664, [2])]
/-- What this source stands for. -/
theorem source0427 (d : ℝ) : factorOf d note0427 * labelValue d SetOne.Runs.run0427.r_6 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 2) (hostDots 2) d (bare 2 [0, 1, 0, 2, 3, 1,
        3, 2] 1)) :=
  word_source (SetOne.Runs.term0427 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0386`. -/
def note0386 : List (ℕ × List ℤ) := [(2742000650871781990664, [2])]
/-- What this source stands for. -/
theorem source0386 (d : ℝ) : factorOf d note0386 * labelValue d SetOne.Runs.run0386.r_6 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 2) (hostDots 2) d (bare 2 [0, 1, 0, 2, 3, 1,
        3, 2] 7)) :=
  word_source (SetOne.Runs.term0386 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0430`. -/
def note0430 : List (ℕ × List ℤ) := [(2742001213787375673608, [2])]
/-- What this source stands for. -/
theorem source0430 (d : ℝ) : factorOf d note0430 * labelValue d SetOne.Runs.run0430.r_4 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 2) (hostDots 2) d (bare 2 [0, 1, 0, 2, 3, 3,
        1, 2] 1)) :=
  word_source (SetOne.Runs.term0430 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0395`. -/
def note0395 : List (ℕ × List ℤ) := [(2742001213787375673608, [2])]
/-- What this source stands for. -/
theorem source0395 (d : ℝ) : factorOf d note0395 * labelValue d SetOne.Runs.run0395.r_4 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 2) (hostDots 2) d (bare 2 [0, 1, 0, 2, 3, 3,
        1, 2] 7)) :=
  word_source (SetOne.Runs.term0395 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0553`. -/
def note0553 : List (ℕ × List ℤ) := [(2742000650870710345992, [2])]
/-- What this source stands for. -/
theorem source0553 (d : ℝ) : factorOf d note0553 * labelValue d SetOne.Runs.run0553.r_4 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 2) (hostDots 2) d (bare 2 [2, 3, 1, 3, 2, 0,
        0, 1] 1)) :=
  word_source (SetOne.Runs.term0553 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0504`. -/
def note0504 : List (ℕ × List ℤ) := [(2742000650869636604168, [2])]
/-- What this source stands for. -/
theorem source0504 (d : ℝ) : factorOf d note0504 * labelValue d SetOne.Runs.run0504.r_4 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 2) (hostDots 2) d (bare 2 [2, 3, 1, 3, 2, 0,
        0, 1] 7)) :=
  word_source (SetOne.Runs.term0504 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0559`. -/
def note0559 : List (ℕ × List ℤ) := [(2742001213786304028936, [2])]
/-- What this source stands for. -/
theorem source0559 (d : ℝ) : factorOf d note0559 * labelValue d SetOne.Runs.run0559.r_4 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 2) (hostDots 2) d (bare 2 [2, 1, 3, 3, 2, 0,
        0, 1] 1)) :=
  word_source (SetOne.Runs.term0559 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0539`. -/
def note0539 : List (ℕ × List ℤ) := [(2742001213785230287112, [2])]
/-- What this source stands for. -/
theorem source0539 (d : ℝ) : factorOf d note0539 * labelValue d SetOne.Runs.run0539.r_4 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 2) (hostDots 2) d (bare 2 [2, 1, 3, 3, 2, 0,
        0, 1] 7)) :=
  word_source (SetOne.Runs.term0539 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0449`. -/
def note0449 : List (ℕ × List ℤ) := [(2742000650871781990664, [2])]
/-- What this source stands for. -/
theorem source0449 (d : ℝ) : factorOf d note0449 * labelValue d SetTwo.Runs.run0449.r_11 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 2) (hostDots 2) d (bare 2 [0, 1, 0, 2, 3, 1,
        3, 2] 2)) :=
  word_source (SetTwo.Runs.term0449 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0387`. -/
def note0387 : List (ℕ × List ℤ) := [(2742000650871781990664, [2])]
/-- What this source stands for. -/
theorem source0387 (d : ℝ) : factorOf d note0387 * labelValue d SetTwo.Runs.run0387.r_9 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 2) (hostDots 2) d (bare 2 [0, 1, 0, 2, 3, 1,
        3, 2] 6)) :=
  word_source (SetTwo.Runs.term0387 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0459`. -/
def note0459 : List (ℕ × List ℤ) := [(2742001213787375673608, [2])]
/-- What this source stands for. -/
theorem source0459 (d : ℝ) : factorOf d note0459 * labelValue d SetTwo.Runs.run0459.r_4 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 2) (hostDots 2) d (bare 2 [0, 1, 0, 2, 3, 3,
        1, 2] 2)) :=
  word_source (SetTwo.Runs.term0459 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0407`. -/
def note0407 : List (ℕ × List ℤ) := [(2742001213753015935240, [2])]
/-- What this source stands for. -/
theorem source0407 (d : ℝ) : factorOf d note0407 * labelValue d SetTwo.Runs.run0407.r_4 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 2) (hostDots 2) d (bare 2 [0, 1, 0, 2, 3, 3,
        1, 2] 6)) :=
  word_source (SetTwo.Runs.term0407 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0579`. -/
def note0579 : List (ℕ × List ℤ) := [(2742000650870710345992, [2])]
/-- What this source stands for. -/
theorem source0579 (d : ℝ) : factorOf d note0579 * labelValue d SetTwo.Runs.run0579.r_6 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 2) (hostDots 2) d (bare 2 [2, 3, 1, 3, 2, 0,
        0, 1] 2)) :=
  word_source (SetTwo.Runs.term0579 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0505`. -/
def note0505 : List (ℕ × List ℤ) := [(2742000650871784087816, [2])]
/-- What this source stands for. -/
theorem source0505 (d : ℝ) : factorOf d note0505 * labelValue d SetTwo.Runs.run0505.r_6 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 2) (hostDots 2) d (bare 2 [2, 3, 1, 3, 2, 0,
        0, 1] 6)) :=
  word_source (SetTwo.Runs.term0505 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0607`. -/
def note0607 : List (ℕ × List ℤ) := [(2742001213751944290568, [2])]
/-- What this source stands for. -/
theorem source0607 (d : ℝ) : factorOf d note0607 * labelValue d SetTwo.Runs.run0607.r_4 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 2) (hostDots 2) d (bare 2 [2, 1, 3, 3, 2, 0,
        0, 1] 2)) :=
  word_source (SetTwo.Runs.term0607 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0540`. -/
def note0540 : List (ℕ × List ℤ) := [(2742001213787377770760, [2])]
/-- What this source stands for. -/
theorem source0540 (d : ℝ) : factorOf d note0540 * labelValue d SetTwo.Runs.run0540.r_4 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 2) (hostDots 2) d (bare 2 [2, 1, 3, 3, 2, 0,
        0, 1] 6)) :=
  word_source (SetTwo.Runs.term0540 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0394`. -/
def note0394 : List (ℕ × List ℤ) := [(2742000650871781990664, [2])]
/-- What this source stands for. -/
theorem source0394 (d : ℝ) : factorOf d note0394 * labelValue d SetFour.Runs.run0394.r_9 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 2) (hostDots 2) d (bare 2 [0, 1, 0, 2, 3, 1,
        3, 2] 4)) :=
  word_source (SetFour.Runs.term0394 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0406`. -/
def note0406 : List (ℕ × List ℤ) := [(2742001213753015935240, [2])]
/-- What this source stands for. -/
theorem source0406 (d : ℝ) : factorOf d note0406 * labelValue d SetFour.Runs.run0406.r_4 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 2) (hostDots 2) d (bare 2 [0, 1, 0, 2, 3, 3,
        1, 2] 4)) :=
  word_source (SetFour.Runs.term0406 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0575`. -/
def note0575 : List (ℕ × List ℤ) := [(2742000650870710345992, [2])]
/-- What this source stands for. -/
theorem source0575 (d : ℝ) : factorOf d note0575 * labelValue d SetFour.Runs.run0575.r_6 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 2) (hostDots 2) d (bare 2 [2, 3, 1, 3, 2, 0,
        0, 1] 4)) :=
  word_source (SetFour.Runs.term0575 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0610`. -/
def note0610 : List (ℕ × List ℤ) := [(2742001213751944290568, [2])]
/-- What this source stands for. -/
theorem source0610 (d : ℝ) : factorOf d note0610 * labelValue d SetFour.Runs.run0610.r_4 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 2) (hostDots 2) d (bare 2 [2, 1, 3, 3, 2, 0,
        0, 1] 4)) :=
  word_source (SetFour.Runs.term0610 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0396`. -/
def note0396 : List (ℕ × List ℤ) := [(2742000650871781990664, [2])]
/-- What this source stands for. -/
theorem source0396 (d : ℝ) : factorOf d note0396 * labelValue d SetFive.Runs.run0396.r_11 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 2) (hostDots 2) d (bare 2 [0, 1, 0, 2, 3, 1,
        3, 2] 5)) :=
  word_source (SetFive.Runs.term0396 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0408`. -/
def note0408 : List (ℕ × List ℤ) := [(2742001213821735411976, [2])]
/-- What this source stands for. -/
theorem source0408 (d : ℝ) : factorOf d note0408 * labelValue d SetFive.Runs.run0408.r_8 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 2) (hostDots 2) d (bare 2 [0, 1, 0, 2, 3, 3,
        1, 2] 5)) :=
  word_source (SetFive.Runs.term0408 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0583`. -/
def note0583 : List (ℕ × List ℤ) := [(2742000650870710345992, [2])]
/-- What this source stands for. -/
theorem source0583 (d : ℝ) : factorOf d note0583 * labelValue d SetFive.Runs.run0583.r_6 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 2) (hostDots 2) d (bare 2 [2, 3, 1, 3, 2, 0,
        0, 1] 3)) :=
  word_source (SetFive.Runs.term0583 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0613`. -/
def note0613 : List (ℕ × List ℤ) := [(2742001213820663767304, [2])]
/-- What this source stands for. -/
theorem source0613 (d : ℝ) : factorOf d note0613 * labelValue d SetFive.Runs.run0613.r_4 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 2) (hostDots 2) d (bare 2 [2, 1, 3, 3, 2, 0,
        0, 1] 3)) :=
  word_source (SetFive.Runs.term0613 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The small products of the group with the long factor `.mass [1, 2, 3, 1, 3, 2] 0`. -/
label_list table252 "
28823037615236711:-4096,-7168,-3584,-512 28823037615302246:20480,27648,11776,1536
28823037615367781:-16384,-20480,-8192,-1024 28823037615367782:-40960,-36864,-8192"
/-- The test of the group. -/
theorem group252_ok : group252.ok small = true := by decide +kernel
/-- The list has the value of the small products. -/
theorem table252_value (d : ℝ) : HasValue d table252 group252.q (group252.rest (hostPhotons 2)
    (hostDots 2) d small) :=
  Group.merged_value (small_holds d) group252_ok (by decide +kernel)

/-- The shifts and factors of the line `123132`. -/
label_list note252_0 "
2742009948377608102152:-64,-112,-56,-8 2742009948377607053577:320,432,184,24
2742009948377606005002:-256,-320,-128,-16 2742009948377606005001:-640,-576,-128"
/-- What this source stands for. -/
theorem source252_0 (d : ℝ) : factorOf d note252_0 * labelValue d FactorRuns.run252_0.r_2 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group252.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group252.x FactorRuns.line252_0)) :=
  line_source_list (table252_value d) (FactorRuns.value252_0 d) (M := [0, 1, 1, 1, 0, 0, 1, 1, 1, 1,
      1, 0, 0, 0]) (by decide +kernel)
    (o := 1) (a := 64) (by decide) (by decide +kernel) (by norm_num [group252])

/-- The small products of the group with the long factor `.mass [1, 2, 3, 3, 1, 2] 0`. -/
label_list table253 "
28823037615236711:-4096,-7168,-3584,-512 28823037615302246:20480,27648,11776,1536
28823037615367781:-16384,-20480,-8192,-1024 28823037615367782:-40960,-36864,-8192"
/-- The test of the group. -/
theorem group253_ok : group253.ok small = true := by decide +kernel
/-- The list has the value of the small products. -/
theorem table253_value (d : ℝ) : HasValue d table253 group253.q (group253.rest (hostPhotons 2)
    (hostDots 2) d small) :=
  Group.merged_value (small_holds d) group253_ok (by decide +kernel)

/-- The shifts and factors of the line `123312`. -/
label_list note253_0 "
2742010229818225074440:-64,-112,-56,-8 2742010229818224025865:320,432,184,24
2742010229818222977290:-256,-320,-128,-16 2742010229818222977289:-640,-576,-128"
/-- What this source stands for. -/
theorem source253_0 (d : ℝ) : factorOf d note253_0 * labelValue d FactorRuns.run253_0.r_2 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group253.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group253.x FactorRuns.line253_0)) :=
  line_source_list (table253_value d) (FactorRuns.value253_0 d) (M := [0, 1, 1, 1, 0, 0, 1, 2, 1, 0,
      1, 0, 0, 0]) (by decide +kernel)
    (o := 1) (a := 64) (by decide) (by decide +kernel) (by norm_num [group253])

/-- The small products of the group with the long factor `.mass [2, 1, 3, 1, 3, 2] 0`. -/
label_list table254 "
28823037615236711:-4096,-7168,-3584,-512 28823037615302246:20480,27648,11776,1536
28823037615367781:-16384,-20480,-8192,-1024 28823037615367782:-40960,-36864,-8192"
/-- The test of the group. -/
theorem group254_ok : group254.ok small = true := by decide +kernel
/-- The list has the value of the small products. -/
theorem table254_value (d : ℝ) : HasValue d table254 group254.q (group254.rest (hostPhotons 2)
    (hostDots 2) d small) :=
  Group.merged_value (small_holds d) group254_ok (by decide +kernel)

/-- The shifts and factors of the line `213132`. -/
label_list note254_0 "
2742000941179427102984:-64,-112,-56,-8 2742000941179426054409:320,432,184,24
2742000941179425005834:-256,-320,-128,-16 2742000941179425005833:-640,-576,-128"
/-- What this source stands for. -/
theorem source254_0 (d : ℝ) : factorOf d note254_0 * labelValue d FactorRuns.run254_0.r_2 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group254.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group254.x FactorRuns.line254_0)) :=
  line_source_list (table254_value d) (FactorRuns.value254_0 d) (M := [0, 1, 1, 1, 0, 0, 0, 1, 1, 1,
      2, 0, 0, 0]) (by decide +kernel)
    (o := 1) (a := 64) (by decide) (by decide +kernel) (by norm_num [group254])

/-- The small products of the group with the long factor `.mass [2, 3, 1, 3, 2, 1] 0`. -/
label_list table255 "
28823037615236711:-4096,-7168,-3584,-512 28823037615302246:20480,27648,11776,1536
28823037615367781:-16384,-20480,-8192,-1024 28823037615367782:-40960,-36864,-8192"
/-- The test of the group. -/
theorem group255_ok : group255.ok small = true := by decide +kernel
/-- The list has the value of the small products. -/
theorem table255_value (d : ℝ) : HasValue d table255 group255.q (group255.rest (hostPhotons 2)
    (hostDots 2) d small) :=
  Group.merged_value (small_holds d) group255_ok (by decide +kernel)

/-- The shifts and factors of the line `231321`. -/
label_list note255_0 "
2742009948377608102152:-64,-112,-56,-8 2742009948377607053577:320,432,184,24
2742009948377606005002:-256,-320,-128,-16 2742009948377606005001:-640,-576,-128"
/-- What this source stands for. -/
theorem source255_0 (d : ℝ) : factorOf d note255_0 * labelValue d FactorRuns.run255_0.r_2 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group255.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group255.x FactorRuns.line255_0)) :=
  line_source_list (table255_value d) (FactorRuns.value255_0 d) (M := [0, 1, 1, 1, 0, 0, 1, 1, 1, 1,
      1, 0, 0, 0]) (by decide +kernel)
    (o := 1) (a := 64) (by decide) (by decide +kernel) (by norm_num [group255])

/-- The small products of the group with the long factor `.vertex false [1, 2, 3, 1, 3, 2] 1 0 0`.
    -/
label_list table257 "
28823037615171175:4096,5120,2048,256 28823037615236710:-8192,-10240,-4096,-512
28823037615236711:-6144,-5120,-1024 28823037615302245:4096,5120,2048,256
28823037615302246:10240,9216,2048"
/-- The test of the group. -/
theorem group257_ok : group257.ok small = true := by decide +kernel
/-- The list has the value of the small products. -/
theorem table257_value (d : ℝ) : HasValue d table257 group257.q (group257.rest (hostPhotons 2)
    (hostDots 2) d small) :=
  Group.merged_value (small_holds d) group257_ok (by decide +kernel)

/-- The shifts and factors of the line `1*23132`. -/
label_list note257_0 "
2742009948376535408904:64,80,32,4 2742009948376534360329:-128,-160,-64,-8
2742009948376534360328:-96,-80,-16 2742009948376533311754:64,80,32,4
2742009948376533311753:160,144,32"
/-- What this source stands for. -/
theorem source257_0 (d : ℝ) : factorOf d note257_0 * labelValue d FactorRuns.run257_0.r_2 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group257.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group257.x FactorRuns.line257_0)) :=
  line_source_list (table257_value d) (FactorRuns.value257_0 d) (M := [0, 1, 1, 1, 0, 0, 2, 1, 1, 1,
      1, 0, 0, 0]) (by decide +kernel)
    (o := 1) (a := 64) (by decide) (by decide +kernel) (by norm_num [group257])

/-- The small products of the group with the long factor `.vertex false [1, 2, 3, 1, 3, 2] 2 0 0`.
    -/
label_list table258 "
28823037615171175:4096,5120,2048,256 28823037615236710:-8192,-10240,-4096,-512
28823037615236711:-6144,-5120,-1024 28823037615302245:4096,5120,2048,256
28823037615302246:10240,9216,2048"
/-- The test of the group. -/
theorem group258_ok : group258.ok small = true := by decide +kernel
/-- The list has the value of the small products. -/
theorem table258_value (d : ℝ) : HasValue d table258 group258.q (group258.rest (hostPhotons 2)
    (hostDots 2) d small) :=
  Group.merged_value (small_holds d) group258_ok (by decide +kernel)

/-- The shifts and factors of the line `12*3132`. -/
label_list note258_0 "
2742009948343249412360:64,80,32,4 2742009948343248363785:-128,-160,-64,-8
2742009948343248363784:-96,-80,-16 2742009948343247315210:64,80,32,4
2742009948343247315209:160,144,32"
/-- What this source stands for. -/
theorem source258_0 (d : ℝ) : factorOf d note258_0 * labelValue d FactorRuns.run258_0.r_2 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group258.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group258.x FactorRuns.line258_0)) :=
  line_source_list (table258_value d) (FactorRuns.value258_0 d) (M := [0, 1, 1, 1, 0, 0, 1, 2, 1, 1,
      1, 0, 0, 0]) (by decide +kernel)
    (o := 1) (a := 64) (by decide) (by decide +kernel) (by norm_num [group258])

/-- The small products of the group with the long factor `.vertex false [1, 2, 3, 1, 3, 2] 3 0 0`.
    -/
label_list table259 "
28823037615171175:4096,5120,2048,256 28823037615236710:-8192,-10240,-4096,-512
28823037615236711:-6144,-5120,-1024 28823037615302245:4096,5120,2048,256
28823037615302246:10240,9216,2048"
/-- The test of the group. -/
theorem group259_ok : group259.ok small = true := by decide +kernel
/-- The list has the value of the small products. -/
theorem table259_value (d : ℝ) : HasValue d table259 group259.q (group259.rest (hostPhotons 2)
    (hostDots 2) d small) :=
  Group.merged_value (small_holds d) group259_ok (by decide +kernel)

/-- The shifts and factors of the line `123*132`. -/
label_list note259_0 "
2742009939581516128520:64,80,32,4 2742009939581515079945:-128,-160,-64,-8
2742009939581515079944:-96,-80,-16 2742009939581514031370:64,80,32,4
2742009939581514031369:160,144,32"
/-- What this source stands for. -/
theorem source259_0 (d : ℝ) : factorOf d note259_0 * labelValue d FactorRuns.run259_0.r_2 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group259.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group259.x FactorRuns.line259_0)) :=
  line_source_list (table259_value d) (FactorRuns.value259_0 d) (M := [0, 1, 1, 1, 0, 0, 1, 1, 2, 1,
      1, 0, 0, 0]) (by decide +kernel)
    (o := 1) (a := 64) (by decide) (by decide +kernel) (by norm_num [group259])

/-- The small products of the group with the long factor `.vertex false [1, 2, 3, 1, 3, 2] 4 0 0`.
    -/
label_list table260 "
28823037615171175:4096,5120,2048,256 28823037615236710:-8192,-10240,-4096,-512
28823037615236711:-6144,-5120,-1024 28823037615302245:4096,5120,2048,256
28823037615302246:10240,9216,2048"
/-- The test of the group. -/
theorem group260_ok : group260.ok small = true := by decide +kernel
/-- The list has the value of the small products. -/
theorem table260_value (d : ℝ) : HasValue d table260 group260.q (group260.rest (hostPhotons 2)
    (hostDots 2) d small) :=
  Group.merged_value (small_holds d) group260_ok (by decide +kernel)

/-- The shifts and factors of the line `1231*32`. -/
label_list note260_0 "
2742009666902632440072:64,80,32,4 2742009666902631391497:-128,-160,-64,-8
2742009666902631391496:-96,-80,-16 2742009666902630342922:64,80,32,4
2742009666902630342921:160,144,32"
/-- What this source stands for. -/
theorem source260_0 (d : ℝ) : factorOf d note260_0 * labelValue d FactorRuns.run260_0.r_2 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group260.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group260.x FactorRuns.line260_0)) :=
  line_source_list (table260_value d) (FactorRuns.value260_0 d) (M := [0, 1, 1, 1, 0, 0, 1, 1, 1, 2,
      1, 0, 0, 0]) (by decide +kernel)
    (o := 1) (a := 64) (by decide) (by decide +kernel) (by norm_num [group260])

/-- The small products of the group with the long factor `.vertex false [1, 2, 3, 1, 3, 2] 5 0 0`.
    -/
label_list table261 "
28823037615171175:4096,5120,2048,256 28823037615236710:-8192,-10240,-4096,-512
28823037615236711:-6144,-5120,-1024 28823037615302245:4096,5120,2048,256
28823037615302246:10240,9216,2048"
/-- The test of the group. -/
theorem group261_ok : group261.ok small = true := by decide +kernel
/-- The list has the value of the small products. -/
theorem table261_value (d : ℝ) : HasValue d table261 group261.q (group261.rest (hostPhotons 2)
    (hostDots 2) d small) :=
  Group.merged_value (small_holds d) group261_ok (by decide +kernel)

/-- The shifts and factors of the line `12313*2`. -/
label_list note261_0 "
2742000941178354409736:64,80,32,4 2742000941178353361161:-128,-160,-64,-8
2742000941178353361160:-96,-80,-16 2742000941178352312586:64,80,32,4
2742000941178352312585:160,144,32"
/-- What this source stands for. -/
theorem source261_0 (d : ℝ) : factorOf d note261_0 * labelValue d FactorRuns.run261_0.r_2 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group261.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group261.x FactorRuns.line261_0)) :=
  line_source_list (table261_value d) (FactorRuns.value261_0 d) (M := [0, 1, 1, 1, 0, 0, 1, 1, 1, 1,
      2, 0, 0, 0]) (by decide +kernel)
    (o := 1) (a := 64) (by decide) (by decide +kernel) (by norm_num [group261])

/-- The small products of the group with the long factor `.vertex false [1, 2, 3, 3, 1, 2] 1 0 0`.
    -/
label_list table262 "
28823037615171175:4096,5120,2048,256 28823037615236710:-8192,-10240,-4096,-512
28823037615236711:-6144,-5120,-1024 28823037615302245:4096,5120,2048,256
28823037615302246:10240,9216,2048"
/-- The test of the group. -/
theorem group262_ok : group262.ok small = true := by decide +kernel
/-- The list has the value of the small products. -/
theorem table262_value (d : ℝ) : HasValue d table262 group262.q (group262.rest (hostPhotons 2)
    (hostDots 2) d small) :=
  Group.merged_value (small_holds d) group262_ok (by decide +kernel)

/-- The shifts and factors of the line `1*23312`. -/
label_list note262_0 "
2742010229817152381192:64,80,32,4 2742010229817151332617:-128,-160,-64,-8
2742010229817151332616:-96,-80,-16 2742010229817150284042:64,80,32,4
2742010229817150284041:160,144,32"
/-- What this source stands for. -/
theorem source262_0 (d : ℝ) : factorOf d note262_0 * labelValue d FactorRuns.run262_0.r_2 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group262.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group262.x FactorRuns.line262_0)) :=
  line_source_list (table262_value d) (FactorRuns.value262_0 d) (M := [0, 1, 1, 1, 0, 0, 2, 2, 1, 0,
      1, 0, 0, 0]) (by decide +kernel)
    (o := 1) (a := 64) (by decide) (by decide +kernel) (by norm_num [group262])

/-- The small products of the group with the long factor `.vertex false [1, 2, 3, 3, 1, 2] 2 0 0`.
    -/
label_list table263 "
28823037615171175:4096,5120,2048,256 28823037615236710:-8192,-10240,-4096,-512
28823037615236711:-6144,-5120,-1024 28823037615302245:4096,5120,2048,256
28823037615302246:10240,9216,2048"
/-- The test of the group. -/
theorem group263_ok : group263.ok small = true := by decide +kernel
/-- The list has the value of the small products. -/
theorem table263_value (d : ℝ) : HasValue d table263 group263.q (group263.rest (hostPhotons 2)
    (hostDots 2) d small) :=
  Group.merged_value (small_holds d) group263_ok (by decide +kernel)

/-- The shifts and factors of the line `12*3312`. -/
label_list note263_0 "
2742010229783866384648:64,80,32,4 2742010229783865336073:-128,-160,-64,-8
2742010229783865336072:-96,-80,-16 2742010229783864287498:64,80,32,4
2742010229783864287497:160,144,32"
/-- What this source stands for. -/
theorem source263_0 (d : ℝ) : factorOf d note263_0 * labelValue d FactorRuns.run263_0.r_2 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group263.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group263.x FactorRuns.line263_0)) :=
  line_source_list (table263_value d) (FactorRuns.value263_0 d) (M := [0, 1, 1, 1, 0, 0, 1, 3, 1, 0,
      1, 0, 0, 0]) (by decide +kernel)
    (o := 1) (a := 64) (by decide) (by decide +kernel) (by norm_num [group263])

/-- The small products of the group with the long factor `.vertex false [1, 2, 3, 3, 1, 2] 3 0 0`.
    -/
label_list table264 "
28823037615171175:4096,5120,2048,256 28823037615236710:-8192,-10240,-4096,-512
28823037615236711:-6144,-5120,-1024 28823037615302245:4096,5120,2048,256
28823037615302246:10240,9216,2048"
/-- The test of the group. -/
theorem group264_ok : group264.ok small = true := by decide +kernel
/-- The list has the value of the small products. -/
theorem table264_value (d : ℝ) : HasValue d table264 group264.q (group264.rest (hostPhotons 2)
    (hostDots 2) d small) :=
  Group.merged_value (small_holds d) group264_ok (by decide +kernel)

/-- The shifts and factors of the line `123*312`. -/
label_list note264_0 "
2742010221022133100808:64,80,32,4 2742010221022132052233:-128,-160,-64,-8
2742010221022132052232:-96,-80,-16 2742010221022131003658:64,80,32,4
2742010221022131003657:160,144,32"
/-- What this source stands for. -/
theorem source264_0 (d : ℝ) : factorOf d note264_0 * labelValue d FactorRuns.run264_0.r_2 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group264.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group264.x FactorRuns.line264_0)) :=
  line_source_list (table264_value d) (FactorRuns.value264_0 d) (M := [0, 1, 1, 1, 0, 0, 1, 2, 2, 0,
      1, 0, 0, 0]) (by decide +kernel)
    (o := 1) (a := 64) (by decide) (by decide +kernel) (by norm_num [group264])

/-- The small products of the group with the long factor `.vertex false [1, 2, 3, 3, 1, 2] 4 0 0`.
    -/
label_list table265 "
28823037615171175:4096,5120,2048,256 28823037615236710:-8192,-10240,-4096,-512
28823037615236711:-6144,-5120,-1024 28823037615302245:4096,5120,2048,256
28823037615302246:10240,9216,2048"
/-- The test of the group. -/
theorem group265_ok : group265.ok small = true := by decide +kernel
/-- The list has the value of the small products. -/
theorem table265_value (d : ℝ) : HasValue d table265 group265.q (group265.rest (hostPhotons 2)
    (hostDots 2) d small) :=
  Group.merged_value (small_holds d) group265_ok (by decide +kernel)

/-- The shifts and factors of the line `1233*12`. -/
label_list note265_0 "
2742010229783866384648:64,80,32,4 2742010229783865336073:-128,-160,-64,-8
2742010229783865336072:-96,-80,-16 2742010229783864287498:64,80,32,4
2742010229783864287497:160,144,32"
/-- What this source stands for. -/
theorem source265_0 (d : ℝ) : factorOf d note265_0 * labelValue d FactorRuns.run265_0.r_2 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group265.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group265.x FactorRuns.line265_0)) :=
  line_source_list (table265_value d) (FactorRuns.value265_0 d) (M := [0, 1, 1, 1, 0, 0, 1, 3, 1, 0,
      1, 0, 0, 0]) (by decide +kernel)
    (o := 1) (a := 64) (by decide) (by decide +kernel) (by norm_num [group265])

/-- The small products of the group with the long factor `.vertex false [1, 2, 3, 3, 1, 2] 5 0 0`.
    -/
label_list table266 "
28823037615171175:4096,5120,2048,256 28823037615236710:-8192,-10240,-4096,-512
28823037615236711:-6144,-5120,-1024 28823037615302245:4096,5120,2048,256
28823037615302246:10240,9216,2048"
/-- The test of the group. -/
theorem group266_ok : group266.ok small = true := by decide +kernel
/-- The list has the value of the small products. -/
theorem table266_value (d : ℝ) : HasValue d table266 group266.q (group266.rest (hostPhotons 2)
    (hostDots 2) d small) :=
  Group.merged_value (small_holds d) group266_ok (by decide +kernel)

/-- The shifts and factors of the line `12331*2`. -/
label_list note266_0 "
2742001222618971382024:64,80,32,4 2742001222618970333449:-128,-160,-64,-8
2742001222618970333448:-96,-80,-16 2742001222618969284874:64,80,32,4
2742001222618969284873:160,144,32"
/-- What this source stands for. -/
theorem source266_0 (d : ℝ) : factorOf d note266_0 * labelValue d FactorRuns.run266_0.r_2 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group266.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group266.x FactorRuns.line266_0)) :=
  line_source_list (table266_value d) (FactorRuns.value266_0 d) (M := [0, 1, 1, 1, 0, 0, 1, 2, 1, 0,
      2, 0, 0, 0]) (by decide +kernel)
    (o := 1) (a := 64) (by decide) (by decide +kernel) (by norm_num [group266])

/-- The small products of the group with the long factor `.vertex false [2, 1, 3, 1, 3, 2] 1 0 0`.
    -/
label_list table267 "
28823037615171175:4096,5120,2048,256 28823037615236710:-8192,-10240,-4096,-512
28823037615236711:-6144,-5120,-1024 28823037615302245:4096,5120,2048,256
28823037615302246:10240,9216,2048"
/-- The test of the group. -/
theorem group267_ok : group267.ok small = true := by decide +kernel
/-- The list has the value of the small products. -/
theorem table267_value (d : ℝ) : HasValue d table267 group267.q (group267.rest (hostPhotons 2)
    (hostDots 2) d small) :=
  Group.merged_value (small_holds d) group267_ok (by decide +kernel)

/-- The shifts and factors of the line `2*13132`. -/
label_list note267_0 "
2741991933980173410568:64,80,32,4 2741991933980172361993:-128,-160,-64,-8
2741991933980172361992:-96,-80,-16 2741991933980171313418:64,80,32,4
2741991933980171313417:160,144,32"
/-- What this source stands for. -/
theorem source267_0 (d : ℝ) : factorOf d note267_0 * labelValue d FactorRuns.run267_0.r_2 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group267.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group267.x FactorRuns.line267_0)) :=
  line_source_list (table267_value d) (FactorRuns.value267_0 d) (M := [0, 1, 1, 1, 0, 0, 0, 1, 1, 1,
      3, 0, 0, 0]) (by decide +kernel)
    (o := 1) (a := 64) (by decide) (by decide +kernel) (by norm_num [group267])

/-- The small products of the group with the long factor `.vertex false [2, 1, 3, 1, 3, 2] 2 0 0`.
    -/
label_list table268 "
28823037615171175:4096,5120,2048,256 28823037615236710:-8192,-10240,-4096,-512
28823037615236711:-6144,-5120,-1024 28823037615302245:4096,5120,2048,256
28823037615302246:10240,9216,2048"
/-- The test of the group. -/
theorem group268_ok : group268.ok small = true := by decide +kernel
/-- The list has the value of the small products. -/
theorem table268_value (d : ℝ) : HasValue d table268 group268.q (group268.rest (hostPhotons 2)
    (hostDots 2) d small) :=
  Group.merged_value (small_holds d) group268_ok (by decide +kernel)

/-- The shifts and factors of the line `21*3132`. -/
label_list note268_0 "
2742000941145068413192:64,80,32,4 2742000941145067364617:-128,-160,-64,-8
2742000941145067364616:-96,-80,-16 2742000941145066316042:64,80,32,4
2742000941145066316041:160,144,32"
/-- What this source stands for. -/
theorem source268_0 (d : ℝ) : factorOf d note268_0 * labelValue d FactorRuns.run268_0.r_2 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group268.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group268.x FactorRuns.line268_0)) :=
  line_source_list (table268_value d) (FactorRuns.value268_0 d) (M := [0, 1, 1, 1, 0, 0, 0, 2, 1, 1,
      2, 0, 0, 0]) (by decide +kernel)
    (o := 1) (a := 64) (by decide) (by decide +kernel) (by norm_num [group268])

/-- The small products of the group with the long factor `.vertex false [2, 1, 3, 1, 3, 2] 3 0 0`.
    -/
label_list table269 "
28823037615171175:4096,5120,2048,256 28823037615236710:-8192,-10240,-4096,-512
28823037615236711:-6144,-5120,-1024 28823037615302245:4096,5120,2048,256
28823037615302246:10240,9216,2048"
/-- The test of the group. -/
theorem group269_ok : group269.ok small = true := by decide +kernel
/-- The list has the value of the small products. -/
theorem table269_value (d : ℝ) : HasValue d table269 group269.q (group269.rest (hostPhotons 2)
    (hostDots 2) d small) :=
  Group.merged_value (small_holds d) group269_ok (by decide +kernel)

/-- The shifts and factors of the line `213*132`. -/
label_list note269_0 "
2742000932383335129352:64,80,32,4 2742000932383334080777:-128,-160,-64,-8
2742000932383334080776:-96,-80,-16 2742000932383333032202:64,80,32,4
2742000932383333032201:160,144,32"
/-- What this source stands for. -/
theorem source269_0 (d : ℝ) : factorOf d note269_0 * labelValue d FactorRuns.run269_0.r_2 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group269.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group269.x FactorRuns.line269_0)) :=
  line_source_list (table269_value d) (FactorRuns.value269_0 d) (M := [0, 1, 1, 1, 0, 0, 0, 1, 2, 1,
      2, 0, 0, 0]) (by decide +kernel)
    (o := 1) (a := 64) (by decide) (by decide +kernel) (by norm_num [group269])

/-- The small products of the group with the long factor `.vertex false [2, 1, 3, 1, 3, 2] 4 0 0`.
    -/
label_list table270 "
28823037615171175:4096,5120,2048,256 28823037615236710:-8192,-10240,-4096,-512
28823037615236711:-6144,-5120,-1024 28823037615302245:4096,5120,2048,256
28823037615302246:10240,9216,2048"
/-- The test of the group. -/
theorem group270_ok : group270.ok small = true := by decide +kernel
/-- The list has the value of the small products. -/
theorem table270_value (d : ℝ) : HasValue d table270 group270.q (group270.rest (hostPhotons 2)
    (hostDots 2) d small) :=
  Group.merged_value (small_holds d) group270_ok (by decide +kernel)

/-- The shifts and factors of the line `2131*32`. -/
label_list note270_0 "
2742000659704451440904:64,80,32,4 2742000659704450392329:-128,-160,-64,-8
2742000659704450392328:-96,-80,-16 2742000659704449343754:64,80,32,4
2742000659704449343753:160,144,32"
/-- What this source stands for. -/
theorem source270_0 (d : ℝ) : factorOf d note270_0 * labelValue d FactorRuns.run270_0.r_2 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group270.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group270.x FactorRuns.line270_0)) :=
  line_source_list (table270_value d) (FactorRuns.value270_0 d) (M := [0, 1, 1, 1, 0, 0, 0, 1, 1, 2,
      2, 0, 0, 0]) (by decide +kernel)
    (o := 1) (a := 64) (by decide) (by decide +kernel) (by norm_num [group270])

/-- The small products of the group with the long factor `.vertex false [2, 1, 3, 1, 3, 2] 5 0 0`.
    -/
label_list table271 "
28823037615171175:4096,5120,2048,256 28823037615236710:-8192,-10240,-4096,-512
28823037615236711:-6144,-5120,-1024 28823037615302245:4096,5120,2048,256
28823037615302246:10240,9216,2048"
/-- The test of the group. -/
theorem group271_ok : group271.ok small = true := by decide +kernel
/-- The list has the value of the small products. -/
theorem table271_value (d : ℝ) : HasValue d table271 group271.q (group271.rest (hostPhotons 2)
    (hostDots 2) d small) :=
  Group.merged_value (small_holds d) group271_ok (by decide +kernel)

/-- The shifts and factors of the line `21313*2`. -/
label_list note271_0 "
2741991933980173410568:64,80,32,4 2741991933980172361993:-128,-160,-64,-8
2741991933980172361992:-96,-80,-16 2741991933980171313418:64,80,32,4
2741991933980171313417:160,144,32"
/-- What this source stands for. -/
theorem source271_0 (d : ℝ) : factorOf d note271_0 * labelValue d FactorRuns.run271_0.r_2 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group271.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group271.x FactorRuns.line271_0)) :=
  line_source_list (table271_value d) (FactorRuns.value271_0 d) (M := [0, 1, 1, 1, 0, 0, 0, 1, 1, 1,
      3, 0, 0, 0]) (by decide +kernel)
    (o := 1) (a := 64) (by decide) (by decide +kernel) (by norm_num [group271])

/-- The small products of the group with the long factor `.vertex false [2, 3, 1, 3, 2, 1] 1 0 0`.
    -/
label_list table272 "
28823037615171175:4096,5120,2048,256 28823037615236710:-8192,-10240,-4096,-512
28823037615236711:-6144,-5120,-1024 28823037615302245:4096,5120,2048,256
28823037615302246:10240,9216,2048"
/-- The test of the group. -/
theorem group272_ok : group272.ok small = true := by decide +kernel
/-- The list has the value of the small products. -/
theorem table272_value (d : ℝ) : HasValue d table272 group272.q (group272.rest (hostPhotons 2)
    (hostDots 2) d small) :=
  Group.merged_value (small_holds d) group272_ok (by decide +kernel)

/-- The shifts and factors of the line `2*31321`. -/
label_list note272_0 "
2742000941178354409736:64,80,32,4 2742000941178353361161:-128,-160,-64,-8
2742000941178353361160:-96,-80,-16 2742000941178352312586:64,80,32,4
2742000941178352312585:160,144,32"
/-- What this source stands for. -/
theorem source272_0 (d : ℝ) : factorOf d note272_0 * labelValue d FactorRuns.run272_0.r_2 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group272.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group272.x FactorRuns.line272_0)) :=
  line_source_list (table272_value d) (FactorRuns.value272_0 d) (M := [0, 1, 1, 1, 0, 0, 1, 1, 1, 1,
      2, 0, 0, 0]) (by decide +kernel)
    (o := 1) (a := 64) (by decide) (by decide +kernel) (by norm_num [group272])

/-- The small products of the group with the long factor `.vertex false [2, 3, 1, 3, 2, 1] 2 0 0`.
    -/
label_list table273 "
28823037615171175:4096,5120,2048,256 28823037615236710:-8192,-10240,-4096,-512
28823037615236711:-6144,-5120,-1024 28823037615302245:4096,5120,2048,256
28823037615302246:10240,9216,2048"
/-- The test of the group. -/
theorem group273_ok : group273.ok small = true := by decide +kernel
/-- The list has the value of the small products. -/
theorem table273_value (d : ℝ) : HasValue d table273 group273.q (group273.rest (hostPhotons 2)
    (hostDots 2) d small) :=
  Group.merged_value (small_holds d) group273_ok (by decide +kernel)

/-- The shifts and factors of the line `23*1321`. -/
label_list note273_0 "
2742009666902632440072:64,80,32,4 2742009666902631391497:-128,-160,-64,-8
2742009666902631391496:-96,-80,-16 2742009666902630342922:64,80,32,4
2742009666902630342921:160,144,32"
/-- What this source stands for. -/
theorem source273_0 (d : ℝ) : factorOf d note273_0 * labelValue d FactorRuns.run273_0.r_2 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group273.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group273.x FactorRuns.line273_0)) :=
  line_source_list (table273_value d) (FactorRuns.value273_0 d) (M := [0, 1, 1, 1, 0, 0, 1, 1, 1, 2,
      1, 0, 0, 0]) (by decide +kernel)
    (o := 1) (a := 64) (by decide) (by decide +kernel) (by norm_num [group273])

/-- The small products of the group with the long factor `.vertex false [2, 3, 1, 3, 2, 1] 3 0 0`.
    -/
label_list table274 "
28823037615171175:4096,5120,2048,256 28823037615236710:-8192,-10240,-4096,-512
28823037615236711:-6144,-5120,-1024 28823037615302245:4096,5120,2048,256
28823037615302246:10240,9216,2048"
/-- The test of the group. -/
theorem group274_ok : group274.ok small = true := by decide +kernel
/-- The list has the value of the small products. -/
theorem table274_value (d : ℝ) : HasValue d table274 group274.q (group274.rest (hostPhotons 2)
    (hostDots 2) d small) :=
  Group.merged_value (small_holds d) group274_ok (by decide +kernel)

/-- The shifts and factors of the line `231*321`. -/
label_list note274_0 "
2742009939581516128520:64,80,32,4 2742009939581515079945:-128,-160,-64,-8
2742009939581515079944:-96,-80,-16 2742009939581514031370:64,80,32,4
2742009939581514031369:160,144,32"
/-- What this source stands for. -/
theorem source274_0 (d : ℝ) : factorOf d note274_0 * labelValue d FactorRuns.run274_0.r_2 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group274.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group274.x FactorRuns.line274_0)) :=
  line_source_list (table274_value d) (FactorRuns.value274_0 d) (M := [0, 1, 1, 1, 0, 0, 1, 1, 2, 1,
      1, 0, 0, 0]) (by decide +kernel)
    (o := 1) (a := 64) (by decide) (by decide +kernel) (by norm_num [group274])

/-- The small products of the group with the long factor `.vertex false [2, 3, 1, 3, 2, 1] 4 0 0`.
    -/
label_list table275 "
28823037615171175:4096,5120,2048,256 28823037615236710:-8192,-10240,-4096,-512
28823037615236711:-6144,-5120,-1024 28823037615302245:4096,5120,2048,256
28823037615302246:10240,9216,2048"
/-- The test of the group. -/
theorem group275_ok : group275.ok small = true := by decide +kernel
/-- The list has the value of the small products. -/
theorem table275_value (d : ℝ) : HasValue d table275 group275.q (group275.rest (hostPhotons 2)
    (hostDots 2) d small) :=
  Group.merged_value (small_holds d) group275_ok (by decide +kernel)

/-- The shifts and factors of the line `2313*21`. -/
label_list note275_0 "
2742009948343249412360:64,80,32,4 2742009948343248363785:-128,-160,-64,-8
2742009948343248363784:-96,-80,-16 2742009948343247315210:64,80,32,4
2742009948343247315209:160,144,32"
/-- What this source stands for. -/
theorem source275_0 (d : ℝ) : factorOf d note275_0 * labelValue d FactorRuns.run275_0.r_2 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group275.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group275.x FactorRuns.line275_0)) :=
  line_source_list (table275_value d) (FactorRuns.value275_0 d) (M := [0, 1, 1, 1, 0, 0, 1, 2, 1, 1,
      1, 0, 0, 0]) (by decide +kernel)
    (o := 1) (a := 64) (by decide) (by decide +kernel) (by norm_num [group275])

/-- The small products of the group with the long factor `.vertex false [2, 3, 1, 3, 2, 1] 5 0 0`.
    -/
label_list table276 "
28823037615171175:4096,5120,2048,256 28823037615236710:-8192,-10240,-4096,-512
28823037615236711:-6144,-5120,-1024 28823037615302245:4096,5120,2048,256
28823037615302246:10240,9216,2048"
/-- The test of the group. -/
theorem group276_ok : group276.ok small = true := by decide +kernel
/-- The list has the value of the small products. -/
theorem table276_value (d : ℝ) : HasValue d table276 group276.q (group276.rest (hostPhotons 2)
    (hostDots 2) d small) :=
  Group.merged_value (small_holds d) group276_ok (by decide +kernel)

/-- The shifts and factors of the line `23132*1`. -/
label_list note276_0 "
2742009948376535408904:64,80,32,4 2742009948376534360329:-128,-160,-64,-8
2742009948376534360328:-96,-80,-16 2742009948376533311754:64,80,32,4
2742009948376533311753:160,144,32"
/-- What this source stands for. -/
theorem source276_0 (d : ℝ) : factorOf d note276_0 * labelValue d FactorRuns.run276_0.r_2 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group276.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group276.x FactorRuns.line276_0)) :=
  line_source_list (table276_value d) (FactorRuns.value276_0 d) (M := [0, 1, 1, 1, 0, 0, 2, 1, 1, 1,
      1, 0, 0, 0]) (by decide +kernel)
    (o := 1) (a := 64) (by decide) (by decide +kernel) (by norm_num [group276])

/-- The small products of the group with the long factor `.vertex true [1, 2, 3, 1, 3, 2] 1 0 0`. -/
label_list table280 "
28823037615171175:-64,-32 28823037615236710:128,64 28823037615236711:-128
28823037615302245:-64,-32 28823037615302246:0,-64 28823037615302247:256"
/-- The test of the group. -/
theorem group280_ok : group280.ok small = true := by decide +kernel
/-- The list has the value of the small products. -/
theorem table280_value (d : ℝ) : HasValue d table280 group280.q (group280.rest (hostPhotons 2)
    (hostDots 2) d small) :=
  Group.merged_value (small_holds d) group280_ok (by decide +kernel)

/-- The shifts and factors of the line `1*23132`. -/
label_list note280_0 "
2742000650871851196680:-128,-64 2742000650871850148105:256,128 2742000650871850148104:-256
2742000650871849099530:-128,-64 2742000650871849099529:0,-128 2742000650871849099528:512"
/-- What this source stands for. -/
theorem source280_0 (d : ℝ) : factorOf d note280_0 * labelValue d long280_0.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group280.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group280.x FactorRuns.line280_0)) :=
  line_source_list (table280_value d) (long280_0.value d) (M := [0, 1, 1, 1, 0, 0, 2, 2, 2, 2, 2, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group280])

/-- The small products of the group with the long factor `.vertex true [1, 2, 3, 1, 3, 2] 1 0 1`. -/
label_list table281 "
28823037615171175:-64,-32 28823037615236710:64,32 28823037615236711:-128"
/-- The test of the group. -/
theorem group281_ok : group281.ok small = true := by decide +kernel
/-- The list has the value of the small products. -/
theorem table281_value (d : ℝ) : HasValue d table281 group281.q (group281.rest (hostPhotons 2)
    (hostDots 2) d small) :=
  Group.merged_value (small_holds d) group281_ok (by decide +kernel)

/-- The shifts and factors of the line `1*2313o2`. -/
label_list note281_0 "
2741991643672596455688:-128,-64 2741991643672595407113:128,64 2741991643672595407112:-256"
/-- What this source stands for. -/
theorem source281_0 (d : ℝ) : factorOf d note281_0 * labelValue d long281_0.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group281.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group281.x FactorRuns.line281_0)) :=
  line_source_list (table281_value d) (long281_0.value d) (M := [0, 1, 1, 1, 0, 0, 2, 2, 2, 2, 3, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group281])

/-- The shifts and factors of the line `1*231o32`. -/
label_list note281_1 "
2742000369396874486024:-128,-64 2742000369396873437449:128,64 2742000369396873437448:-256"
/-- What this source stands for. -/
theorem source281_1 (d : ℝ) : factorOf d note281_1 * labelValue d long281_1.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group281.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group281.x FactorRuns.line281_1)) :=
  line_source_list (table281_value d) (long281_1.value d) (M := [0, 1, 1, 1, 0, 0, 2, 2, 2, 3, 2, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group281])

/-- The shifts and factors of the line `1*23o132`. -/
label_list note281_2 "
2742000642075758174472:-128,-64 2742000642075757125897:128,64 2742000642075757125896:-256"
/-- What this source stands for. -/
theorem source281_2 (d : ℝ) : factorOf d note281_2 * labelValue d long281_2.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group281.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group281.x FactorRuns.line281_2)) :=
  line_source_list (table281_value d) (long281_2.value d) (M := [0, 1, 1, 1, 0, 0, 2, 2, 3, 2, 2, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group281])

/-- The shifts and factors of the line `1*2o3132`. -/
label_list note281_3 "
2742000650837491458312:-128,-64 2742000650837490409737:128,64 2742000650837490409736:-256"
/-- What this source stands for. -/
theorem source281_3 (d : ℝ) : factorOf d note281_3 * labelValue d long281_3.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group281.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group281.x FactorRuns.line281_3)) :=
  line_source_list (table281_value d) (long281_3.value d) (M := [0, 1, 1, 1, 0, 0, 2, 3, 2, 2, 2, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group281])

/-- The shifts and factors of the line `1*o23132`. -/
label_list note281_4 "
2742000650869703713032:-128,-64 2742000650869702664457:128,64 2742000650869702664456:-256"
/-- What this source stands for. -/
theorem source281_4 (d : ℝ) : factorOf d note281_4 * labelValue d long281_4.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group281.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group281.x FactorRuns.line281_4)) :=
  line_source_list (table281_value d) (long281_4.value d) (M := [0, 1, 1, 1, 0, 0, 4, 2, 2, 2, 2, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group281])

/-- The small products of the group with the long factor `.vertex true [1, 2, 3, 1, 3, 2] 2 0 0`. -/
label_list table283 "
28823037615171175:-64,-32 28823037615236710:128,64 28823037615236711:-128
28823037615302245:-64,-32 28823037615302246:0,-64 28823037615302247:256"
/-- The test of the group. -/
theorem group283_ok : group283.ok small = true := by decide +kernel
/-- The list has the value of the small products. -/
theorem table283_value (d : ℝ) : HasValue d table283 group283.q (group283.rest (hostPhotons 2)
    (hostDots 2) d small) :=
  Group.merged_value (small_holds d) group283_ok (by decide +kernel)

/-- The shifts and factors of the line `12*3132`. -/
label_list note283_0 "
2742000650871851196680:-128,-64 2742000650871850148105:256,128 2742000650871850148104:-256
2742000650871849099530:-128,-64 2742000650871849099529:0,-128 2742000650871849099528:512"
/-- What this source stands for. -/
theorem source283_0 (d : ℝ) : factorOf d note283_0 * labelValue d long283_0.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group283.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group283.x FactorRuns.line283_0)) :=
  line_source_list (table283_value d) (long283_0.value d) (M := [0, 1, 1, 1, 0, 0, 2, 2, 2, 2, 2, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group283])

/-- The small products of the group with the long factor `.vertex true [1, 2, 3, 1, 3, 2] 2 0 1`. -/
label_list table284 "
28823037615171175:-64,-32 28823037615236710:64,32 28823037615236711:-128"
/-- The test of the group. -/
theorem group284_ok : group284.ok small = true := by decide +kernel
/-- The list has the value of the small products. -/
theorem table284_value (d : ℝ) : HasValue d table284 group284.q (group284.rest (hostPhotons 2)
    (hostDots 2) d small) :=
  Group.merged_value (small_holds d) group284_ok (by decide +kernel)

/-- The shifts and factors of the line `12*313o2`. -/
label_list note284_0 "
2741991643672596455688:-256,-128 2741991643672595407113:256,128 2741991643672595407112:-512"
/-- What this source stands for. -/
theorem source284_0 (d : ℝ) : factorOf d note284_0 * labelValue d long284_0.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group284.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group284.x FactorRuns.line284_0)) :=
  line_source_list (table284_value d) (long284_0.value d) (M := [0, 1, 1, 1, 0, 0, 2, 2, 2, 2, 3, 0,
      0, 0]) (by decide +kernel)
    (o := 4) (a := 1) (by decide) (by decide +kernel) (by norm_num [group284])

/-- The shifts and factors of the line `12*31o32`. -/
label_list note284_1 "
2742000369396874486024:-128,-64 2742000369396873437449:128,64 2742000369396873437448:-256"
/-- What this source stands for. -/
theorem source284_1 (d : ℝ) : factorOf d note284_1 * labelValue d long284_1.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group284.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group284.x FactorRuns.line284_1)) :=
  line_source_list (table284_value d) (long284_1.value d) (M := [0, 1, 1, 1, 0, 0, 2, 2, 2, 3, 2, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group284])

/-- The shifts and factors of the line `12*3o132`. -/
label_list note284_2 "
2742000642075758174472:-128,-64 2742000642075757125897:128,64 2742000642075757125896:-256"
/-- What this source stands for. -/
theorem source284_2 (d : ℝ) : factorOf d note284_2 * labelValue d long284_2.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group284.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group284.x FactorRuns.line284_2)) :=
  line_source_list (table284_value d) (long284_2.value d) (M := [0, 1, 1, 1, 0, 0, 2, 2, 3, 2, 2, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group284])

/-- The shifts and factors of the line `12*o3132`. -/
label_list note284_3 "
2742000650803131719944:-128,-64 2742000650803130671369:128,64 2742000650803130671368:-256"
/-- What this source stands for. -/
theorem source284_3 (d : ℝ) : factorOf d note284_3 * labelValue d long284_3.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group284.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group284.x FactorRuns.line284_3)) :=
  line_source_list (table284_value d) (long284_3.value d) (M := [0, 1, 1, 1, 0, 0, 2, 4, 2, 2, 2, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group284])

/-- The small products of the group with the long factor `.vertex true [1, 2, 3, 1, 3, 2] 2 1 0`. -/
label_list table285 "
28823037615171175:-64,-32 28823037615236710:64,32 28823037615236711:-128"
/-- The test of the group. -/
theorem group285_ok : group285.ok small = true := by decide +kernel
/-- The list has the value of the small products. -/
theorem table285_value (d : ℝ) : HasValue d table285 group285.q (group285.rest (hostPhotons 2)
    (hostDots 2) d small) :=
  Group.merged_value (small_holds d) group285_ok (by decide +kernel)

/-- The shifts and factors of the line `12o*3132`. -/
label_list note285_0 "
2742000650803131719944:-128,-64 2742000650803130671369:128,64 2742000650803130671368:-256"
/-- What this source stands for. -/
theorem source285_0 (d : ℝ) : factorOf d note285_0 * labelValue d long285_0.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group285.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group285.x FactorRuns.line285_0)) :=
  line_source_list (table285_value d) (long285_0.value d) (M := [0, 1, 1, 1, 0, 0, 2, 4, 2, 2, 2, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group285])

/-- The shifts and factors of the line `1o2*3132`. -/
label_list note285_1 "
2742000650870777454856:-128,-64 2742000650870776406281:128,64 2742000650870776406280:-256"
/-- What this source stands for. -/
theorem source285_1 (d : ℝ) : factorOf d note285_1 * labelValue d long285_1.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group285.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group285.x FactorRuns.line285_1)) :=
  line_source_list (table285_value d) (long285_1.value d) (M := [0, 1, 1, 1, 0, 0, 3, 2, 2, 2, 2, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group285])

/-- The small products of the group with the long factor `.vertex true [1, 2, 3, 1, 3, 2] 3 0 0`. -/
label_list table286 "
28823037615171175:-64,-32 28823037615236710:128,64 28823037615236711:-128
28823037615302245:-64,-32 28823037615302246:0,-64 28823037615302247:256"
/-- The test of the group. -/
theorem group286_ok : group286.ok small = true := by decide +kernel
/-- The list has the value of the small products. -/
theorem table286_value (d : ℝ) : HasValue d table286 group286.q (group286.rest (hostPhotons 2)
    (hostDots 2) d small) :=
  Group.merged_value (small_holds d) group286_ok (by decide +kernel)

/-- The shifts and factors of the line `123*132`. -/
label_list note286_0 "
2742000650871851196680:-128,-64 2742000650871850148105:256,128 2742000650871850148104:-256
2742000650871849099530:-128,-64 2742000650871849099529:0,-128 2742000650871849099528:512"
/-- What this source stands for. -/
theorem source286_0 (d : ℝ) : factorOf d note286_0 * labelValue d long286_0.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group286.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group286.x FactorRuns.line286_0)) :=
  line_source_list (table286_value d) (long286_0.value d) (M := [0, 1, 1, 1, 0, 0, 2, 2, 2, 2, 2, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group286])

/-- The small products of the group with the long factor `.vertex true [1, 2, 3, 1, 3, 2] 3 0 1`. -/
label_list table287 "
28823037615171175:-64,-32 28823037615236710:64,32 28823037615236711:-128"
/-- The test of the group. -/
theorem group287_ok : group287.ok small = true := by decide +kernel
/-- The list has the value of the small products. -/
theorem table287_value (d : ℝ) : HasValue d table287 group287.q (group287.rest (hostPhotons 2)
    (hostDots 2) d small) :=
  Group.merged_value (small_holds d) group287_ok (by decide +kernel)

/-- The shifts and factors of the line `123*13o2`. -/
label_list note287_0 "
2741991643672596455688:-128,-64 2741991643672595407113:128,64 2741991643672595407112:-256"
/-- What this source stands for. -/
theorem source287_0 (d : ℝ) : factorOf d note287_0 * labelValue d long287_0.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group287.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group287.x FactorRuns.line287_0)) :=
  line_source_list (table287_value d) (long287_0.value d) (M := [0, 1, 1, 1, 0, 0, 2, 2, 2, 2, 3, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group287])

/-- The shifts and factors of the line `123*1o32`. -/
label_list note287_1 "
2742000369396874486024:-256,-128 2742000369396873437449:256,128 2742000369396873437448:-512"
/-- What this source stands for. -/
theorem source287_1 (d : ℝ) : factorOf d note287_1 * labelValue d long287_1.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group287.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group287.x FactorRuns.line287_1)) :=
  line_source_list (table287_value d) (long287_1.value d) (M := [0, 1, 1, 1, 0, 0, 2, 2, 2, 3, 2, 0,
      0, 0]) (by decide +kernel)
    (o := 4) (a := 1) (by decide) (by decide +kernel) (by norm_num [group287])

/-- The shifts and factors of the line `123*o132`. -/
label_list note287_2 "
2742000633279665152264:-128,-64 2742000633279664103689:128,64 2742000633279664103688:-256"
/-- What this source stands for. -/
theorem source287_2 (d : ℝ) : factorOf d note287_2 * labelValue d long287_2.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group287.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group287.x FactorRuns.line287_2)) :=
  line_source_list (table287_value d) (long287_2.value d) (M := [0, 1, 1, 1, 0, 0, 2, 2, 4, 2, 2, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group287])

/-- The small products of the group with the long factor `.vertex true [1, 2, 3, 1, 3, 2] 3 1 0`. -/
label_list table288 "
28823037615171175:-64,-32 28823037615236710:64,32 28823037615236711:-128"
/-- The test of the group. -/
theorem group288_ok : group288.ok small = true := by decide +kernel
/-- The list has the value of the small products. -/
theorem table288_value (d : ℝ) : HasValue d table288 group288.q (group288.rest (hostPhotons 2)
    (hostDots 2) d small) :=
  Group.merged_value (small_holds d) group288_ok (by decide +kernel)

/-- The shifts and factors of the line `123o*132`. -/
label_list note288_0 "
2742000633279665152264:-128,-64 2742000633279664103689:128,64 2742000633279664103688:-256"
/-- What this source stands for. -/
theorem source288_0 (d : ℝ) : factorOf d note288_0 * labelValue d long288_0.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group288.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group288.x FactorRuns.line288_0)) :=
  line_source_list (table288_value d) (long288_0.value d) (M := [0, 1, 1, 1, 0, 0, 2, 2, 4, 2, 2, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group288])

/-- The shifts and factors of the line `12o3*132`. -/
label_list note288_1 "
2742000650837491458312:-128,-64 2742000650837490409737:128,64 2742000650837490409736:-256"
/-- What this source stands for. -/
theorem source288_1 (d : ℝ) : factorOf d note288_1 * labelValue d long288_1.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group288.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group288.x FactorRuns.line288_1)) :=
  line_source_list (table288_value d) (long288_1.value d) (M := [0, 1, 1, 1, 0, 0, 2, 3, 2, 2, 2, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group288])

/-- The shifts and factors of the line `1o23*132`. -/
label_list note288_2 "
2742000650870777454856:-128,-64 2742000650870776406281:128,64 2742000650870776406280:-256"
/-- What this source stands for. -/
theorem source288_2 (d : ℝ) : factorOf d note288_2 * labelValue d long288_2.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group288.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group288.x FactorRuns.line288_2)) :=
  line_source_list (table288_value d) (long288_2.value d) (M := [0, 1, 1, 1, 0, 0, 3, 2, 2, 2, 2, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group288])

/-- The small products of the group with the long factor `.vertex true [1, 2, 3, 1, 3, 2] 4 0 0`. -/
label_list table289 "
28823037615171175:-64,-32 28823037615236710:128,64 28823037615236711:-128
28823037615302245:-64,-32 28823037615302246:0,-64 28823037615302247:256"
/-- The test of the group. -/
theorem group289_ok : group289.ok small = true := by decide +kernel
/-- The list has the value of the small products. -/
theorem table289_value (d : ℝ) : HasValue d table289 group289.q (group289.rest (hostPhotons 2)
    (hostDots 2) d small) :=
  Group.merged_value (small_holds d) group289_ok (by decide +kernel)

/-- The shifts and factors of the line `1231*32`. -/
label_list note289_0 "
2742000650871851196680:-128,-64 2742000650871850148105:256,128 2742000650871850148104:-256
2742000650871849099530:-128,-64 2742000650871849099529:0,-128 2742000650871849099528:512"
/-- What this source stands for. -/
theorem source289_0 (d : ℝ) : factorOf d note289_0 * labelValue d long289_0.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group289.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group289.x FactorRuns.line289_0)) :=
  line_source_list (table289_value d) (long289_0.value d) (M := [0, 1, 1, 1, 0, 0, 2, 2, 2, 2, 2, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group289])

/-- The small products of the group with the long factor `.vertex true [1, 2, 3, 1, 3, 2] 4 0 1`. -/
label_list table290 "
28823037615171175:-64,-32 28823037615236710:64,32 28823037615236711:-128"
/-- The test of the group. -/
theorem group290_ok : group290.ok small = true := by decide +kernel
/-- The list has the value of the small products. -/
theorem table290_value (d : ℝ) : HasValue d table290 group290.q (group290.rest (hostPhotons 2)
    (hostDots 2) d small) :=
  Group.merged_value (small_holds d) group290_ok (by decide +kernel)

/-- The shifts and factors of the line `1231*3o2`. -/
label_list note290_0 "
2741991643672596455688:-128,-64 2741991643672595407113:128,64 2741991643672595407112:-256"
/-- What this source stands for. -/
theorem source290_0 (d : ℝ) : factorOf d note290_0 * labelValue d long290_0.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group290.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group290.x FactorRuns.line290_0)) :=
  line_source_list (table290_value d) (long290_0.value d) (M := [0, 1, 1, 1, 0, 0, 2, 2, 2, 2, 3, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group290])

/-- The shifts and factors of the line `1231*o32`. -/
label_list note290_1 "
2742000087921897775368:-128,-64 2742000087921896726793:128,64 2742000087921896726792:-256"
/-- What this source stands for. -/
theorem source290_1 (d : ℝ) : factorOf d note290_1 * labelValue d long290_1.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group290.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group290.x FactorRuns.line290_1)) :=
  line_source_list (table290_value d) (long290_1.value d) (M := [0, 1, 1, 1, 0, 0, 2, 2, 2, 4, 2, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group290])

/-- The small products of the group with the long factor `.vertex true [1, 2, 3, 1, 3, 2] 4 1 0`. -/
label_list table291 "
28823037615171175:-64,-32 28823037615236710:64,32 28823037615236711:-128"
/-- The test of the group. -/
theorem group291_ok : group291.ok small = true := by decide +kernel
/-- The list has the value of the small products. -/
theorem table291_value (d : ℝ) : HasValue d table291 group291.q (group291.rest (hostPhotons 2)
    (hostDots 2) d small) :=
  Group.merged_value (small_holds d) group291_ok (by decide +kernel)

/-- The shifts and factors of the line `1231o*32`. -/
label_list note291_0 "
2742000087921897775368:-128,-64 2742000087921896726793:128,64 2742000087921896726792:-256"
/-- What this source stands for. -/
theorem source291_0 (d : ℝ) : factorOf d note291_0 * labelValue d long291_0.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group291.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group291.x FactorRuns.line291_0)) :=
  line_source_list (table291_value d) (long291_0.value d) (M := [0, 1, 1, 1, 0, 0, 2, 2, 2, 4, 2, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group291])

/-- The shifts and factors of the line `123o1*32`. -/
label_list note291_1 "
2742000642075758174472:-256,-128 2742000642075757125897:256,128 2742000642075757125896:-512"
/-- What this source stands for. -/
theorem source291_1 (d : ℝ) : factorOf d note291_1 * labelValue d long291_1.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group291.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group291.x FactorRuns.line291_1)) :=
  line_source_list (table291_value d) (long291_1.value d) (M := [0, 1, 1, 1, 0, 0, 2, 2, 3, 2, 2, 0,
      0, 0]) (by decide +kernel)
    (o := 4) (a := 1) (by decide) (by decide +kernel) (by norm_num [group291])

/-- The shifts and factors of the line `12o31*32`. -/
label_list note291_2 "
2742000650837491458312:-128,-64 2742000650837490409737:128,64 2742000650837490409736:-256"
/-- What this source stands for. -/
theorem source291_2 (d : ℝ) : factorOf d note291_2 * labelValue d long291_2.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group291.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group291.x FactorRuns.line291_2)) :=
  line_source_list (table291_value d) (long291_2.value d) (M := [0, 1, 1, 1, 0, 0, 2, 3, 2, 2, 2, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group291])

/-- The shifts and factors of the line `1o231*32`. -/
label_list note291_3 "
2742000650870777454856:-128,-64 2742000650870776406281:128,64 2742000650870776406280:-256"
/-- What this source stands for. -/
theorem source291_3 (d : ℝ) : factorOf d note291_3 * labelValue d long291_3.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group291.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group291.x FactorRuns.line291_3)) :=
  line_source_list (table291_value d) (long291_3.value d) (M := [0, 1, 1, 1, 0, 0, 3, 2, 2, 2, 2, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group291])

/-- The small products of the group with the long factor `.vertex true [1, 2, 3, 1, 3, 2] 5 0 0`. -/
label_list table292 "
28823037615171175:-64,-32 28823037615236710:128,64 28823037615236711:-128
28823037615302245:-64,-32 28823037615302246:0,-64 28823037615302247:256"
/-- The test of the group. -/
theorem group292_ok : group292.ok small = true := by decide +kernel
/-- The list has the value of the small products. -/
theorem table292_value (d : ℝ) : HasValue d table292 group292.q (group292.rest (hostPhotons 2)
    (hostDots 2) d small) :=
  Group.merged_value (small_holds d) group292_ok (by decide +kernel)

/-- The shifts and factors of the line `12313*2`. -/
label_list note292_0 "
2742000650871851196680:-128,-64 2742000650871850148105:256,128 2742000650871850148104:-256
2742000650871849099530:-128,-64 2742000650871849099529:0,-128 2742000650871849099528:512"
/-- What this source stands for. -/
theorem source292_0 (d : ℝ) : factorOf d note292_0 * labelValue d long292_0.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group292.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group292.x FactorRuns.line292_0)) :=
  line_source_list (table292_value d) (long292_0.value d) (M := [0, 1, 1, 1, 0, 0, 2, 2, 2, 2, 2, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group292])

/-- The small products of the group with the long factor `.vertex true [1, 2, 3, 1, 3, 2] 5 1 0`. -/
label_list table294 "
28823037615171175:-64,-32 28823037615236710:64,32 28823037615236711:-128"
/-- The test of the group. -/
theorem group294_ok : group294.ok small = true := by decide +kernel
/-- The list has the value of the small products. -/
theorem table294_value (d : ℝ) : HasValue d table294 group294.q (group294.rest (hostPhotons 2)
    (hostDots 2) d small) :=
  Group.merged_value (small_holds d) group294_ok (by decide +kernel)

/-- The shifts and factors of the line `12313o*2`. -/
label_list note294_0 "
2741982636473341714696:-128,-64 2741982636473340666121:128,64 2741982636473340666120:-256"
/-- What this source stands for. -/
theorem source294_0 (d : ℝ) : factorOf d note294_0 * labelValue d long294_0.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group294.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group294.x FactorRuns.line294_0)) :=
  line_source_list (table294_value d) (long294_0.value d) (M := [0, 1, 1, 1, 0, 0, 2, 2, 2, 2, 4, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group294])

/-- The shifts and factors of the line `1231o3*2`. -/
label_list note294_1 "
2742000369396874486024:-128,-64 2742000369396873437449:128,64 2742000369396873437448:-256"
/-- What this source stands for. -/
theorem source294_1 (d : ℝ) : factorOf d note294_1 * labelValue d long294_1.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group294.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group294.x FactorRuns.line294_1)) :=
  line_source_list (table294_value d) (long294_1.value d) (M := [0, 1, 1, 1, 0, 0, 2, 2, 2, 3, 2, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group294])

/-- The shifts and factors of the line `123o13*2`. -/
label_list note294_2 "
2742000642075758174472:-128,-64 2742000642075757125897:128,64 2742000642075757125896:-256"
/-- What this source stands for. -/
theorem source294_2 (d : ℝ) : factorOf d note294_2 * labelValue d long294_2.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group294.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group294.x FactorRuns.line294_2)) :=
  line_source_list (table294_value d) (long294_2.value d) (M := [0, 1, 1, 1, 0, 0, 2, 2, 3, 2, 2, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group294])

/-- The shifts and factors of the line `12o313*2`. -/
label_list note294_3 "
2742000650837491458312:-256,-128 2742000650837490409737:256,128 2742000650837490409736:-512"
/-- What this source stands for. -/
theorem source294_3 (d : ℝ) : factorOf d note294_3 * labelValue d long294_3.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group294.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group294.x FactorRuns.line294_3)) :=
  line_source_list (table294_value d) (long294_3.value d) (M := [0, 1, 1, 1, 0, 0, 2, 3, 2, 2, 2, 0,
      0, 0]) (by decide +kernel)
    (o := 4) (a := 1) (by decide) (by decide +kernel) (by norm_num [group294])

/-- The shifts and factors of the line `1o2313*2`. -/
label_list note294_4 "
2742000650870777454856:-128,-64 2742000650870776406281:128,64 2742000650870776406280:-256"
/-- What this source stands for. -/
theorem source294_4 (d : ℝ) : factorOf d note294_4 * labelValue d long294_4.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group294.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group294.x FactorRuns.line294_4)) :=
  line_source_list (table294_value d) (long294_4.value d) (M := [0, 1, 1, 1, 0, 0, 3, 2, 2, 2, 2, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group294])

/-- The small products of the group with the long factor `.vertex true [1, 2, 3, 3, 1, 2] 1 0 0`. -/
label_list table295 "
28823037615171175:-64,-32 28823037615236710:128,64 28823037615236711:-128
28823037615302245:-64,-32 28823037615302246:0,-64 28823037615302247:256"
/-- The test of the group. -/
theorem group295_ok : group295.ok small = true := by decide +kernel
/-- The list has the value of the small products. -/
theorem table295_value (d : ℝ) : HasValue d table295 group295.q (group295.rest (hostPhotons 2)
    (hostDots 2) d small) :=
  Group.merged_value (small_holds d) group295_ok (by decide +kernel)

/-- The shifts and factors of the line `1*23312`. -/
label_list note295_0 "
2742001213787444879624:-128,-64 2742001213787443831049:256,128 2742001213787443831048:-256
2742001213787442782474:-128,-64 2742001213787442782473:0,-128 2742001213787442782472:512"
/-- What this source stands for. -/
theorem source295_0 (d : ℝ) : factorOf d note295_0 * labelValue d long295_0.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group295.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group295.x FactorRuns.line295_0)) :=
  line_source_list (table295_value d) (long295_0.value d) (M := [0, 1, 1, 1, 0, 0, 2, 3, 2, 0, 2, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group295])

/-- The small products of the group with the long factor `.vertex true [1, 2, 3, 3, 1, 2] 1 0 1`. -/
label_list table296 "
28823037615171175:-64,-32 28823037615236710:64,32 28823037615236711:-128"
/-- The test of the group. -/
theorem group296_ok : group296.ok small = true := by decide +kernel
/-- The list has the value of the small products. -/
theorem table296_value (d : ℝ) : HasValue d table296 group296.q (group296.rest (hostPhotons 2)
    (hostDots 2) d small) :=
  Group.merged_value (small_holds d) group296_ok (by decide +kernel)

/-- The shifts and factors of the line `1*2331o2`. -/
label_list note296_0 "
2741992206588190138632:-256,-128 2741992206588189090057:256,128 2741992206588189090056:-512"
/-- What this source stands for. -/
theorem source296_0 (d : ℝ) : factorOf d note296_0 * labelValue d long296_0.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group296.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group296.x FactorRuns.line296_0)) :=
  line_source_list (table296_value d) (long296_0.value d) (M := [0, 1, 1, 1, 0, 0, 2, 3, 2, 0, 3, 0,
      0, 0]) (by decide +kernel)
    (o := 4) (a := 1) (by decide) (by decide +kernel) (by norm_num [group296])

/-- The shifts and factors of the line `1*233o12`. -/
label_list note296_1 "
2742001213753085141256:-128,-64 2742001213753084092681:128,64 2742001213753084092680:-256"
/-- What this source stands for. -/
theorem source296_1 (d : ℝ) : factorOf d note296_1 * labelValue d long296_1.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group296.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group296.x FactorRuns.line296_1)) :=
  line_source_list (table296_value d) (long296_1.value d) (M := [0, 1, 1, 1, 0, 0, 2, 4, 2, 0, 2, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group296])

/-- The shifts and factors of the line `1*23o312`. -/
label_list note296_2 "
2742001204991351857416:-256,-128 2742001204991350808841:256,128 2742001204991350808840:-512"
/-- What this source stands for. -/
theorem source296_2 (d : ℝ) : factorOf d note296_2 * labelValue d long296_2.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group296.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group296.x FactorRuns.line296_2)) :=
  line_source_list (table296_value d) (long296_2.value d) (M := [0, 1, 1, 1, 0, 0, 2, 3, 3, 0, 2, 0,
      0, 0]) (by decide +kernel)
    (o := 4) (a := 1) (by decide) (by decide +kernel) (by norm_num [group296])

/-- The shifts and factors of the line `1*2o3312`. -/
label_list note296_3 "
2742001213753085141256:-128,-64 2742001213753084092681:128,64 2742001213753084092680:-256"
/-- What this source stands for. -/
theorem source296_3 (d : ℝ) : factorOf d note296_3 * labelValue d long296_3.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group296.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group296.x FactorRuns.line296_3)) :=
  line_source_list (table296_value d) (long296_3.value d) (M := [0, 1, 1, 1, 0, 0, 2, 4, 2, 0, 2, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group296])

/-- The shifts and factors of the line `1*o23312`. -/
label_list note296_4 "
2742001213785297395976:-128,-64 2742001213785296347401:128,64 2742001213785296347400:-256"
/-- What this source stands for. -/
theorem source296_4 (d : ℝ) : factorOf d note296_4 * labelValue d long296_4.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group296.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group296.x FactorRuns.line296_4)) :=
  line_source_list (table296_value d) (long296_4.value d) (M := [0, 1, 1, 1, 0, 0, 4, 3, 2, 0, 2, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group296])

/-- The small products of the group with the long factor `.vertex true [1, 2, 3, 3, 1, 2] 2 0 0`. -/
label_list table298 "
28823037615171175:-64,-32 28823037615236710:128,64 28823037615236711:-128
28823037615302245:-64,-32 28823037615302246:0,-64 28823037615302247:256"
/-- The test of the group. -/
theorem group298_ok : group298.ok small = true := by decide +kernel
/-- The list has the value of the small products. -/
theorem table298_value (d : ℝ) : HasValue d table298 group298.q (group298.rest (hostPhotons 2)
    (hostDots 2) d small) :=
  Group.merged_value (small_holds d) group298_ok (by decide +kernel)

/-- The shifts and factors of the line `12*3312`. -/
label_list note298_0 "
2742001213753085141256:-128,-64 2742001213753084092681:256,128 2742001213753084092680:-256
2742001213753083044106:-128,-64 2742001213753083044105:0,-128 2742001213753083044104:512"
/-- What this source stands for. -/
theorem source298_0 (d : ℝ) : factorOf d note298_0 * labelValue d long298_0.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group298.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group298.x FactorRuns.line298_0)) :=
  line_source_list (table298_value d) (long298_0.value d) (M := [0, 1, 1, 1, 0, 0, 2, 4, 2, 0, 2, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group298])

/-- The small products of the group with the long factor `.vertex true [1, 2, 3, 3, 1, 2] 2 0 1`. -/
label_list table299 "
28823037615171175:-64,-32 28823037615236710:64,32 28823037615236711:-128"
/-- The test of the group. -/
theorem group299_ok : group299.ok small = true := by decide +kernel
/-- The list has the value of the small products. -/
theorem table299_value (d : ℝ) : HasValue d table299 group299.q (group299.rest (hostPhotons 2)
    (hostDots 2) d small) :=
  Group.merged_value (small_holds d) group299_ok (by decide +kernel)

/-- The shifts and factors of the line `12*331o2`. -/
label_list note299_0 "
2741992206553830400264:-128,-64 2741992206553829351689:128,64 2741992206553829351688:-256"
/-- What this source stands for. -/
theorem source299_0 (d : ℝ) : factorOf d note299_0 * labelValue d long299_0.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group299.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group299.x FactorRuns.line299_0)) :=
  line_source_list (table299_value d) (long299_0.value d) (M := [0, 1, 1, 1, 0, 0, 2, 4, 2, 0, 3, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group299])

/-- The shifts and factors of the line `12*33o12`. -/
label_list note299_1 "
2742001213718725402888:-128,-64 2742001213718724354313:128,64 2742001213718724354312:-256"
/-- What this source stands for. -/
theorem source299_1 (d : ℝ) : factorOf d note299_1 * labelValue d long299_1.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group299.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group299.x FactorRuns.line299_1)) :=
  line_source_list (table299_value d) (long299_1.value d) (M := [0, 1, 1, 1, 0, 0, 2, 5, 2, 0, 2, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group299])

/-- The shifts and factors of the line `12*3o312`. -/
label_list note299_2 "
2742001204956992119048:-256,-128 2742001204956991070473:256,128 2742001204956991070472:-512"
/-- What this source stands for. -/
theorem source299_2 (d : ℝ) : factorOf d note299_2 * labelValue d long299_2.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group299.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group299.x FactorRuns.line299_2)) :=
  line_source_list (table299_value d) (long299_2.value d) (M := [0, 1, 1, 1, 0, 0, 2, 4, 3, 0, 2, 0,
      0, 0]) (by decide +kernel)
    (o := 4) (a := 1) (by decide) (by decide +kernel) (by norm_num [group299])

/-- The shifts and factors of the line `12*o3312`. -/
label_list note299_3 "
2742001213718725402888:-128,-64 2742001213718724354313:128,64 2742001213718724354312:-256"
/-- What this source stands for. -/
theorem source299_3 (d : ℝ) : factorOf d note299_3 * labelValue d long299_3.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group299.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group299.x FactorRuns.line299_3)) :=
  line_source_list (table299_value d) (long299_3.value d) (M := [0, 1, 1, 1, 0, 0, 2, 5, 2, 0, 2, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group299])

/-- The small products of the group with the long factor `.vertex true [1, 2, 3, 3, 1, 2] 2 1 0`. -/
label_list table300 "
28823037615171175:-64,-32 28823037615236710:64,32 28823037615236711:-128"
/-- The test of the group. -/
theorem group300_ok : group300.ok small = true := by decide +kernel
/-- The list has the value of the small products. -/
theorem table300_value (d : ℝ) : HasValue d table300 group300.q (group300.rest (hostPhotons 2)
    (hostDots 2) d small) :=
  Group.merged_value (small_holds d) group300_ok (by decide +kernel)

/-- The shifts and factors of the line `12o*3312`. -/
label_list note300_0 "
2742001213753085141256:-128,-64 2742001213753084092681:128,64 2742001213753084092680:-256"
/-- What this source stands for. -/
theorem source300_0 (d : ℝ) : factorOf d note300_0 * labelValue d long300_0.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group300.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group300.x FactorRuns.line300_0)) :=
  line_source_list (table300_value d) (long300_0.value d) (M := [0, 1, 1, 1, 0, 0, 2, 4, 2, 0, 2, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group300])

/-- The shifts and factors of the line `1o2*3312`. -/
label_list note300_1 "
2742001213752011399432:-128,-64 2742001213752010350857:128,64 2742001213752010350856:-256"
/-- What this source stands for. -/
theorem source300_1 (d : ℝ) : factorOf d note300_1 * labelValue d long300_1.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group300.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group300.x FactorRuns.line300_1)) :=
  line_source_list (table300_value d) (long300_1.value d) (M := [0, 1, 1, 1, 0, 0, 3, 4, 2, 0, 2, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group300])

/-- The small products of the group with the long factor `.vertex true [1, 2, 3, 3, 1, 2] 3 0 0`. -/
label_list table301 "
28823037615171175:-64,-32 28823037615236710:128,64 28823037615236711:-128
28823037615302245:-64,-32 28823037615302246:0,-64 28823037615302247:256"
/-- The test of the group. -/
theorem group301_ok : group301.ok small = true := by decide +kernel
/-- The list has the value of the small products. -/
theorem table301_value (d : ℝ) : HasValue d table301 group301.q (group301.rest (hostPhotons 2)
    (hostDots 2) d small) :=
  Group.merged_value (small_holds d) group301_ok (by decide +kernel)

/-- The shifts and factors of the line `123*312`. -/
label_list note301_0 "
2742001213821804617992:-128,-64 2742001213821803569417:256,128 2742001213821803569416:-256
2742001213821802520842:-128,-64 2742001213821802520841:0,-128 2742001213821802520840:512"
/-- What this source stands for. -/
theorem source301_0 (d : ℝ) : factorOf d note301_0 * labelValue d long301_0.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group301.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group301.x FactorRuns.line301_0)) :=
  line_source_list (table301_value d) (long301_0.value d) (M := [0, 1, 1, 1, 0, 0, 2, 2, 2, 0, 2, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group301])

/-- The small products of the group with the long factor `.vertex true [1, 2, 3, 3, 1, 2] 3 0 1`. -/
label_list table302 "
28823037615171175:-64,-32 28823037615236710:64,32 28823037615236711:-128"
/-- The test of the group. -/
theorem group302_ok : group302.ok small = true := by decide +kernel
/-- The list has the value of the small products. -/
theorem table302_value (d : ℝ) : HasValue d table302 group302.q (group302.rest (hostPhotons 2)
    (hostDots 2) d small) :=
  Group.merged_value (small_holds d) group302_ok (by decide +kernel)

/-- The shifts and factors of the line `123*31o2`. -/
label_list note302_0 "
2741992206622549877000:-256,-128 2741992206622548828425:256,128 2741992206622548828424:-512"
/-- What this source stands for. -/
theorem source302_0 (d : ℝ) : factorOf d note302_0 * labelValue d long302_0.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group302.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group302.x FactorRuns.line302_0)) :=
  line_source_list (table302_value d) (long302_0.value d) (M := [0, 1, 1, 1, 0, 0, 2, 2, 2, 0, 3, 0,
      0, 0]) (by decide +kernel)
    (o := 4) (a := 1) (by decide) (by decide +kernel) (by norm_num [group302])

/-- The shifts and factors of the line `123*3o12`. -/
label_list note302_1 "
2742001213753085141256:-256,-128 2742001213753084092681:256,128 2742001213753084092680:-512"
/-- What this source stands for. -/
theorem source302_1 (d : ℝ) : factorOf d note302_1 * labelValue d long302_1.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group302.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group302.x FactorRuns.line302_1)) :=
  line_source_list (table302_value d) (long302_1.value d) (M := [0, 1, 1, 1, 0, 0, 2, 4, 2, 0, 2, 0,
      0, 0]) (by decide +kernel)
    (o := 4) (a := 1) (by decide) (by decide +kernel) (by norm_num [group302])

/-- The shifts and factors of the line `123*o312`. -/
label_list note302_2 "
2742001196229618573576:-128,-64 2742001196229617525001:128,64 2742001196229617525000:-256"
/-- What this source stands for. -/
theorem source302_2 (d : ℝ) : factorOf d note302_2 * labelValue d long302_2.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group302.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group302.x FactorRuns.line302_2)) :=
  line_source_list (table302_value d) (long302_2.value d) (M := [0, 1, 1, 1, 0, 0, 2, 2, 4, 0, 2, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group302])

/-- The small products of the group with the long factor `.vertex true [1, 2, 3, 3, 1, 2] 3 1 0`. -/
label_list table303 "
28823037615171175:-64,-32 28823037615236710:64,32 28823037615236711:-128"
/-- The test of the group. -/
theorem group303_ok : group303.ok small = true := by decide +kernel
/-- The list has the value of the small products. -/
theorem table303_value (d : ℝ) : HasValue d table303 group303.q (group303.rest (hostPhotons 2)
    (hostDots 2) d small) :=
  Group.merged_value (small_holds d) group303_ok (by decide +kernel)

/-- The shifts and factors of the line `123o*312`. -/
label_list note303_0 "
2742001196229618573576:-128,-64 2742001196229617525001:128,64 2742001196229617525000:-256"
/-- What this source stands for. -/
theorem source303_0 (d : ℝ) : factorOf d note303_0 * labelValue d long303_0.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group303.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group303.x FactorRuns.line303_0)) :=
  line_source_list (table303_value d) (long303_0.value d) (M := [0, 1, 1, 1, 0, 0, 2, 2, 4, 0, 2, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group303])

/-- The shifts and factors of the line `12o3*312`. -/
label_list note303_1 "
2742001213753085141256:-256,-128 2742001213753084092681:256,128 2742001213753084092680:-512"
/-- What this source stands for. -/
theorem source303_1 (d : ℝ) : factorOf d note303_1 * labelValue d long303_1.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group303.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group303.x FactorRuns.line303_1)) :=
  line_source_list (table303_value d) (long303_1.value d) (M := [0, 1, 1, 1, 0, 0, 2, 4, 2, 0, 2, 0,
      0, 0]) (by decide +kernel)
    (o := 4) (a := 1) (by decide) (by decide +kernel) (by norm_num [group303])

/-- The shifts and factors of the line `1o23*312`. -/
label_list note303_2 "
2742001213820730876168:-256,-128 2742001213820729827593:256,128 2742001213820729827592:-512"
/-- What this source stands for. -/
theorem source303_2 (d : ℝ) : factorOf d note303_2 * labelValue d long303_2.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group303.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group303.x FactorRuns.line303_2)) :=
  line_source_list (table303_value d) (long303_2.value d) (M := [0, 1, 1, 1, 0, 0, 3, 2, 2, 0, 2, 0,
      0, 0]) (by decide +kernel)
    (o := 4) (a := 1) (by decide) (by decide +kernel) (by norm_num [group303])

/-- The small products of the group with the long factor `.vertex true [1, 2, 3, 3, 1, 2] 4 0 0`. -/
label_list table304 "
28823037615171175:-64,-32 28823037615236710:128,64 28823037615236711:-128
28823037615302245:-64,-32 28823037615302246:0,-64 28823037615302247:256"
/-- The test of the group. -/
theorem group304_ok : group304.ok small = true := by decide +kernel
/-- The list has the value of the small products. -/
theorem table304_value (d : ℝ) : HasValue d table304 group304.q (group304.rest (hostPhotons 2)
    (hostDots 2) d small) :=
  Group.merged_value (small_holds d) group304_ok (by decide +kernel)

/-- The shifts and factors of the line `1233*12`. -/
label_list note304_0 "
2742001213753085141256:-128,-64 2742001213753084092681:256,128 2742001213753084092680:-256
2742001213753083044106:-128,-64 2742001213753083044105:0,-128 2742001213753083044104:512"
/-- What this source stands for. -/
theorem source304_0 (d : ℝ) : factorOf d note304_0 * labelValue d long304_0.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group304.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group304.x FactorRuns.line304_0)) :=
  line_source_list (table304_value d) (long304_0.value d) (M := [0, 1, 1, 1, 0, 0, 2, 4, 2, 0, 2, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group304])

/-- The small products of the group with the long factor `.vertex true [1, 2, 3, 3, 1, 2] 4 0 1`. -/
label_list table305 "
28823037615171175:-64,-32 28823037615236710:64,32 28823037615236711:-128"
/-- The test of the group. -/
theorem group305_ok : group305.ok small = true := by decide +kernel
/-- The list has the value of the small products. -/
theorem table305_value (d : ℝ) : HasValue d table305 group305.q (group305.rest (hostPhotons 2)
    (hostDots 2) d small) :=
  Group.merged_value (small_holds d) group305_ok (by decide +kernel)

/-- The shifts and factors of the line `1233*1o2`. -/
label_list note305_0 "
2741992206553830400264:-128,-64 2741992206553829351689:128,64 2741992206553829351688:-256"
/-- What this source stands for. -/
theorem source305_0 (d : ℝ) : factorOf d note305_0 * labelValue d long305_0.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group305.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group305.x FactorRuns.line305_0)) :=
  line_source_list (table305_value d) (long305_0.value d) (M := [0, 1, 1, 1, 0, 0, 2, 4, 2, 0, 3, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group305])

/-- The shifts and factors of the line `1233*o12`. -/
label_list note305_1 "
2742001213753085141256:-128,-64 2742001213753084092681:128,64 2742001213753084092680:-256"
/-- What this source stands for. -/
theorem source305_1 (d : ℝ) : factorOf d note305_1 * labelValue d long305_1.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group305.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group305.x FactorRuns.line305_1)) :=
  line_source_list (table305_value d) (long305_1.value d) (M := [0, 1, 1, 1, 0, 0, 2, 4, 2, 0, 2, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group305])

/-- The small products of the group with the long factor `.vertex true [1, 2, 3, 3, 1, 2] 4 1 0`. -/
label_list table306 "
28823037615171175:-64,-32 28823037615236710:64,32 28823037615236711:-128"
/-- The test of the group. -/
theorem group306_ok : group306.ok small = true := by decide +kernel
/-- The list has the value of the small products. -/
theorem table306_value (d : ℝ) : HasValue d table306 group306.q (group306.rest (hostPhotons 2)
    (hostDots 2) d small) :=
  Group.merged_value (small_holds d) group306_ok (by decide +kernel)

/-- The shifts and factors of the line `1233o*12`. -/
label_list note306_0 "
2742001213718725402888:-128,-64 2742001213718724354313:128,64 2742001213718724354312:-256"
/-- What this source stands for. -/
theorem source306_0 (d : ℝ) : factorOf d note306_0 * labelValue d long306_0.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group306.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group306.x FactorRuns.line306_0)) :=
  line_source_list (table306_value d) (long306_0.value d) (M := [0, 1, 1, 1, 0, 0, 2, 5, 2, 0, 2, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group306])

/-- The shifts and factors of the line `123o3*12`. -/
label_list note306_1 "
2742001204956992119048:-256,-128 2742001204956991070473:256,128 2742001204956991070472:-512"
/-- What this source stands for. -/
theorem source306_1 (d : ℝ) : factorOf d note306_1 * labelValue d long306_1.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group306.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group306.x FactorRuns.line306_1)) :=
  line_source_list (table306_value d) (long306_1.value d) (M := [0, 1, 1, 1, 0, 0, 2, 4, 3, 0, 2, 0,
      0, 0]) (by decide +kernel)
    (o := 4) (a := 1) (by decide) (by decide +kernel) (by norm_num [group306])

/-- The shifts and factors of the line `12o33*12`. -/
label_list note306_2 "
2742001213718725402888:-128,-64 2742001213718724354313:128,64 2742001213718724354312:-256"
/-- What this source stands for. -/
theorem source306_2 (d : ℝ) : factorOf d note306_2 * labelValue d long306_2.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group306.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group306.x FactorRuns.line306_2)) :=
  line_source_list (table306_value d) (long306_2.value d) (M := [0, 1, 1, 1, 0, 0, 2, 5, 2, 0, 2, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group306])

/-- The shifts and factors of the line `1o233*12`. -/
label_list note306_3 "
2742001213752011399432:-128,-64 2742001213752010350857:128,64 2742001213752010350856:-256"
/-- What this source stands for. -/
theorem source306_3 (d : ℝ) : factorOf d note306_3 * labelValue d long306_3.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group306.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group306.x FactorRuns.line306_3)) :=
  line_source_list (table306_value d) (long306_3.value d) (M := [0, 1, 1, 1, 0, 0, 3, 4, 2, 0, 2, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group306])

/-- The small products of the group with the long factor `.vertex true [1, 2, 3, 3, 1, 2] 5 0 0`. -/
label_list table307 "
28823037615171175:-64,-32 28823037615236710:128,64 28823037615236711:-128
28823037615302245:-64,-32 28823037615302246:0,-64 28823037615302247:256"
/-- The test of the group. -/
theorem group307_ok : group307.ok small = true := by decide +kernel
/-- The list has the value of the small products. -/
theorem table307_value (d : ℝ) : HasValue d table307 group307.q (group307.rest (hostPhotons 2)
    (hostDots 2) d small) :=
  Group.merged_value (small_holds d) group307_ok (by decide +kernel)

/-- The shifts and factors of the line `12331*2`. -/
label_list note307_0 "
2742001213787444879624:-128,-64 2742001213787443831049:256,128 2742001213787443831048:-256
2742001213787442782474:-128,-64 2742001213787442782473:0,-128 2742001213787442782472:512"
/-- What this source stands for. -/
theorem source307_0 (d : ℝ) : factorOf d note307_0 * labelValue d long307_0.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group307.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group307.x FactorRuns.line307_0)) :=
  line_source_list (table307_value d) (long307_0.value d) (M := [0, 1, 1, 1, 0, 0, 2, 3, 2, 0, 2, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group307])

/-- The small products of the group with the long factor `.vertex true [1, 2, 3, 3, 1, 2] 5 1 0`. -/
label_list table309 "
28823037615171175:-64,-32 28823037615236710:64,32 28823037615236711:-128"
/-- The test of the group. -/
theorem group309_ok : group309.ok small = true := by decide +kernel
/-- The list has the value of the small products. -/
theorem table309_value (d : ℝ) : HasValue d table309 group309.q (group309.rest (hostPhotons 2)
    (hostDots 2) d small) :=
  Group.merged_value (small_holds d) group309_ok (by decide +kernel)

/-- The shifts and factors of the line `12331o*2`. -/
label_list note309_0 "
2741983199388935397640:-128,-64 2741983199388934349065:128,64 2741983199388934349064:-256"
/-- What this source stands for. -/
theorem source309_0 (d : ℝ) : factorOf d note309_0 * labelValue d long309_0.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group309.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group309.x FactorRuns.line309_0)) :=
  line_source_list (table309_value d) (long309_0.value d) (M := [0, 1, 1, 1, 0, 0, 2, 3, 2, 0, 4, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group309])

/-- The shifts and factors of the line `1233o1*2`. -/
label_list note309_1 "
2742001213753085141256:-128,-64 2742001213753084092681:128,64 2742001213753084092680:-256"
/-- What this source stands for. -/
theorem source309_1 (d : ℝ) : factorOf d note309_1 * labelValue d long309_1.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group309.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group309.x FactorRuns.line309_1)) :=
  line_source_list (table309_value d) (long309_1.value d) (M := [0, 1, 1, 1, 0, 0, 2, 4, 2, 0, 2, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group309])

/-- The shifts and factors of the line `123o31*2`. -/
label_list note309_2 "
2742001204991351857416:-256,-128 2742001204991350808841:256,128 2742001204991350808840:-512"
/-- What this source stands for. -/
theorem source309_2 (d : ℝ) : factorOf d note309_2 * labelValue d long309_2.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group309.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group309.x FactorRuns.line309_2)) :=
  line_source_list (table309_value d) (long309_2.value d) (M := [0, 1, 1, 1, 0, 0, 2, 3, 3, 0, 2, 0,
      0, 0]) (by decide +kernel)
    (o := 4) (a := 1) (by decide) (by decide +kernel) (by norm_num [group309])

/-- The shifts and factors of the line `12o331*2`. -/
label_list note309_3 "
2742001213753085141256:-128,-64 2742001213753084092681:128,64 2742001213753084092680:-256"
/-- What this source stands for. -/
theorem source309_3 (d : ℝ) : factorOf d note309_3 * labelValue d long309_3.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group309.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group309.x FactorRuns.line309_3)) :=
  line_source_list (table309_value d) (long309_3.value d) (M := [0, 1, 1, 1, 0, 0, 2, 4, 2, 0, 2, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group309])

/-- The shifts and factors of the line `1o2331*2`. -/
label_list note309_4 "
2742001213786371137800:-256,-128 2742001213786370089225:256,128 2742001213786370089224:-512"
/-- What this source stands for. -/
theorem source309_4 (d : ℝ) : factorOf d note309_4 * labelValue d long309_4.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group309.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group309.x FactorRuns.line309_4)) :=
  line_source_list (table309_value d) (long309_4.value d) (M := [0, 1, 1, 1, 0, 0, 3, 3, 2, 0, 2, 0,
      0, 0]) (by decide +kernel)
    (o := 4) (a := 1) (by decide) (by decide +kernel) (by norm_num [group309])

/-- The small products of the group with the long factor `.vertex true [2, 1, 3, 1, 3, 2] 1 0 0`. -/
label_list table310 "
28823037615171175:-64,-32 28823037615236710:128,64 28823037615236711:-128
28823037615302245:-64,-32 28823037615302246:0,-64 28823037615302247:256"
/-- The test of the group. -/
theorem group310_ok : group310.ok small = true := by decide +kernel
/-- The list has the value of the small products. -/
theorem table310_value (d : ℝ) : HasValue d table310 group310.q (group310.rest (hostPhotons 2)
    (hostDots 2) d small) :=
  Group.merged_value (small_holds d) group310_ok (by decide +kernel)

/-- The shifts and factors of the line `2*13132`. -/
label_list note310_0 "
2741982636475489198344:-128,-64 2741982636475488149769:256,128 2741982636475488149768:-256
2741982636475487101194:-128,-64 2741982636475487101193:0,-128 2741982636475487101192:512"
/-- What this source stands for. -/
theorem source310_0 (d : ℝ) : factorOf d note310_0 * labelValue d long310_0.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group310.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group310.x FactorRuns.line310_0)) :=
  line_source_list (table310_value d) (long310_0.value d) (M := [0, 1, 1, 1, 0, 0, 0, 2, 2, 2, 4, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group310])

/-- The small products of the group with the long factor `.vertex true [2, 1, 3, 1, 3, 2] 1 0 1`. -/
label_list table311 "
28823037615171175:-64,-32 28823037615236710:64,32 28823037615236711:-128"
/-- The test of the group. -/
theorem group311_ok : group311.ok small = true := by decide +kernel
/-- The list has the value of the small products. -/
theorem table311_value (d : ℝ) : HasValue d table311 group311.q (group311.rest (hostPhotons 2)
    (hostDots 2) d small) :=
  Group.merged_value (small_holds d) group311_ok (by decide +kernel)

/-- The shifts and factors of the line `2*1313o2`. -/
label_list note311_0 "
2741973629276234457352:-128,-64 2741973629276233408777:128,64 2741973629276233408776:-256"
/-- What this source stands for. -/
theorem source311_0 (d : ℝ) : factorOf d note311_0 * labelValue d long311_0.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group311.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group311.x FactorRuns.line311_0)) :=
  line_source_list (table311_value d) (long311_0.value d) (M := [0, 1, 1, 1, 0, 0, 0, 2, 2, 2, 5, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group311])

/-- The shifts and factors of the line `2*131o32`. -/
label_list note311_1 "
2741982355000512487688:-128,-64 2741982355000511439113:128,64 2741982355000511439112:-256"
/-- What this source stands for. -/
theorem source311_1 (d : ℝ) : factorOf d note311_1 * labelValue d long311_1.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group311.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group311.x FactorRuns.line311_1)) :=
  line_source_list (table311_value d) (long311_1.value d) (M := [0, 1, 1, 1, 0, 0, 0, 2, 2, 3, 4, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group311])

/-- The shifts and factors of the line `2*13o132`. -/
label_list note311_2 "
2741982627679396176136:-128,-64 2741982627679395127561:128,64 2741982627679395127560:-256"
/-- What this source stands for. -/
theorem source311_2 (d : ℝ) : factorOf d note311_2 * labelValue d long311_2.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group311.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group311.x FactorRuns.line311_2)) :=
  line_source_list (table311_value d) (long311_2.value d) (M := [0, 1, 1, 1, 0, 0, 0, 2, 3, 2, 4, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group311])

/-- The shifts and factors of the line `2*1o3132`. -/
label_list note311_3 "
2741982636441129459976:-128,-64 2741982636441128411401:128,64 2741982636441128411400:-256"
/-- What this source stands for. -/
theorem source311_3 (d : ℝ) : factorOf d note311_3 * labelValue d long311_3.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group311.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group311.x FactorRuns.line311_3)) :=
  line_source_list (table311_value d) (long311_3.value d) (M := [0, 1, 1, 1, 0, 0, 0, 3, 2, 2, 4, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group311])

/-- The shifts and factors of the line `2*o13132`. -/
label_list note311_4 "
2741973629276234457352:-128,-64 2741973629276233408777:128,64 2741973629276233408776:-256"
/-- What this source stands for. -/
theorem source311_4 (d : ℝ) : factorOf d note311_4 * labelValue d long311_4.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group311.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group311.x FactorRuns.line311_4)) :=
  line_source_list (table311_value d) (long311_4.value d) (M := [0, 1, 1, 1, 0, 0, 0, 2, 2, 2, 5, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group311])

/-- The small products of the group with the long factor `.vertex true [2, 1, 3, 1, 3, 2] 2 0 0`. -/
label_list table313 "
28823037615171175:-64,-32 28823037615236710:128,64 28823037615236711:-128
28823037615302245:-64,-32 28823037615302246:0,-64 28823037615302247:256"
/-- The test of the group. -/
theorem group313_ok : group313.ok small = true := by decide +kernel
/-- The list has the value of the small products. -/
theorem table313_value (d : ℝ) : HasValue d table313 group313.q (group313.rest (hostPhotons 2)
    (hostDots 2) d small) :=
  Group.merged_value (small_holds d) group313_ok (by decide +kernel)

/-- The shifts and factors of the line `21*3132`. -/
label_list note313_0 "
2742000650873998680328:-128,-64 2742000650873997631753:256,128 2742000650873997631752:-256
2742000650873996583178:-128,-64 2742000650873996583177:0,-128 2742000650873996583176:512"
/-- What this source stands for. -/
theorem source313_0 (d : ℝ) : factorOf d note313_0 * labelValue d long313_0.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group313.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group313.x FactorRuns.line313_0)) :=
  line_source_list (table313_value d) (long313_0.value d) (M := [0, 1, 1, 1, 0, 0, 0, 2, 2, 2, 2, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group313])

/-- The small products of the group with the long factor `.vertex true [2, 1, 3, 1, 3, 2] 2 0 1`. -/
label_list table314 "
28823037615171175:-64,-32 28823037615236710:64,32 28823037615236711:-128"
/-- The test of the group. -/
theorem group314_ok : group314.ok small = true := by decide +kernel
/-- The list has the value of the small products. -/
theorem table314_value (d : ℝ) : HasValue d table314 group314.q (group314.rest (hostPhotons 2)
    (hostDots 2) d small) :=
  Group.merged_value (small_holds d) group314_ok (by decide +kernel)

/-- The shifts and factors of the line `21*313o2`. -/
label_list note314_0 "
2741982636475489198344:-128,-64 2741982636475488149769:128,64 2741982636475488149768:-256"
/-- What this source stands for. -/
theorem source314_0 (d : ℝ) : factorOf d note314_0 * labelValue d long314_0.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group314.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group314.x FactorRuns.line314_0)) :=
  line_source_list (table314_value d) (long314_0.value d) (M := [0, 1, 1, 1, 0, 0, 0, 2, 2, 2, 4, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group314])

/-- The shifts and factors of the line `21*31o32`. -/
label_list note314_1 "
2742000369399021969672:-256,-128 2742000369399020921097:256,128 2742000369399020921096:-512"
/-- What this source stands for. -/
theorem source314_1 (d : ℝ) : factorOf d note314_1 * labelValue d long314_1.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group314.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group314.x FactorRuns.line314_1)) :=
  line_source_list (table314_value d) (long314_1.value d) (M := [0, 1, 1, 1, 0, 0, 0, 2, 2, 3, 2, 0,
      0, 0]) (by decide +kernel)
    (o := 4) (a := 1) (by decide) (by decide +kernel) (by norm_num [group314])

/-- The shifts and factors of the line `21*3o132`. -/
label_list note314_2 "
2742000642077905658120:-256,-128 2742000642077904609545:256,128 2742000642077904609544:-512"
/-- What this source stands for. -/
theorem source314_2 (d : ℝ) : factorOf d note314_2 * labelValue d long314_2.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group314.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group314.x FactorRuns.line314_2)) :=
  line_source_list (table314_value d) (long314_2.value d) (M := [0, 1, 1, 1, 0, 0, 0, 2, 3, 2, 2, 0,
      0, 0]) (by decide +kernel)
    (o := 4) (a := 1) (by decide) (by decide +kernel) (by norm_num [group314])

/-- The shifts and factors of the line `21*o3132`. -/
label_list note314_3 "
2742000650805279203592:-128,-64 2742000650805278155017:128,64 2742000650805278155016:-256"
/-- What this source stands for. -/
theorem source314_3 (d : ℝ) : factorOf d note314_3 * labelValue d long314_3.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group314.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group314.x FactorRuns.line314_3)) :=
  line_source_list (table314_value d) (long314_3.value d) (M := [0, 1, 1, 1, 0, 0, 0, 4, 2, 2, 2, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group314])

/-- The small products of the group with the long factor `.vertex true [2, 1, 3, 1, 3, 2] 2 1 0`. -/
label_list table315 "
28823037615171175:-64,-32 28823037615236710:64,32 28823037615236711:-128"
/-- The test of the group. -/
theorem group315_ok : group315.ok small = true := by decide +kernel
/-- The list has the value of the small products. -/
theorem table315_value (d : ℝ) : HasValue d table315 group315.q (group315.rest (hostPhotons 2)
    (hostDots 2) d small) :=
  Group.merged_value (small_holds d) group315_ok (by decide +kernel)

/-- The shifts and factors of the line `21o*3132`. -/
label_list note315_0 "
2742000650805279203592:-128,-64 2742000650805278155017:128,64 2742000650805278155016:-256"
/-- What this source stands for. -/
theorem source315_0 (d : ℝ) : factorOf d note315_0 * labelValue d long315_0.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group315.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group315.x FactorRuns.line315_0)) :=
  line_source_list (table315_value d) (long315_0.value d) (M := [0, 1, 1, 1, 0, 0, 0, 4, 2, 2, 2, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group315])

/-- The shifts and factors of the line `2o1*3132`. -/
label_list note315_1 "
2741982636475489198344:-128,-64 2741982636475488149769:128,64 2741982636475488149768:-256"
/-- What this source stands for. -/
theorem source315_1 (d : ℝ) : factorOf d note315_1 * labelValue d long315_1.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group315.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group315.x FactorRuns.line315_1)) :=
  line_source_list (table315_value d) (long315_1.value d) (M := [0, 1, 1, 1, 0, 0, 0, 2, 2, 2, 4, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group315])

/-- The small products of the group with the long factor `.vertex true [2, 1, 3, 1, 3, 2] 3 0 0`. -/
label_list table316 "
28823037615171175:-64,-32 28823037615236710:128,64 28823037615236711:-128
28823037615302245:-64,-32 28823037615302246:0,-64 28823037615302247:256"
/-- The test of the group. -/
theorem group316_ok : group316.ok small = true := by decide +kernel
/-- The list has the value of the small products. -/
theorem table316_value (d : ℝ) : HasValue d table316 group316.q (group316.rest (hostPhotons 2)
    (hostDots 2) d small) :=
  Group.merged_value (small_holds d) group316_ok (by decide +kernel)

/-- The shifts and factors of the line `213*132`. -/
label_list note316_0 "
2742000650873998680328:-128,-64 2742000650873997631753:256,128 2742000650873997631752:-256
2742000650873996583178:-128,-64 2742000650873996583177:0,-128 2742000650873996583176:512"
/-- What this source stands for. -/
theorem source316_0 (d : ℝ) : factorOf d note316_0 * labelValue d long316_0.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group316.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group316.x FactorRuns.line316_0)) :=
  line_source_list (table316_value d) (long316_0.value d) (M := [0, 1, 1, 1, 0, 0, 0, 2, 2, 2, 2, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group316])

/-- The small products of the group with the long factor `.vertex true [2, 1, 3, 1, 3, 2] 3 0 1`. -/
label_list table317 "
28823037615171175:-64,-32 28823037615236710:64,32 28823037615236711:-128"
/-- The test of the group. -/
theorem group317_ok : group317.ok small = true := by decide +kernel
/-- The list has the value of the small products. -/
theorem table317_value (d : ℝ) : HasValue d table317 group317.q (group317.rest (hostPhotons 2)
    (hostDots 2) d small) :=
  Group.merged_value (small_holds d) group317_ok (by decide +kernel)

/-- The shifts and factors of the line `213*13o2`. -/
label_list note317_0 "
2741982636475489198344:-128,-64 2741982636475488149769:128,64 2741982636475488149768:-256"
/-- What this source stands for. -/
theorem source317_0 (d : ℝ) : factorOf d note317_0 * labelValue d long317_0.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group317.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group317.x FactorRuns.line317_0)) :=
  line_source_list (table317_value d) (long317_0.value d) (M := [0, 1, 1, 1, 0, 0, 0, 2, 2, 2, 4, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group317])

/-- The shifts and factors of the line `213*1o32`. -/
label_list note317_1 "
2742000369399021969672:-256,-128 2742000369399020921097:256,128 2742000369399020921096:-512"
/-- What this source stands for. -/
theorem source317_1 (d : ℝ) : factorOf d note317_1 * labelValue d long317_1.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group317.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group317.x FactorRuns.line317_1)) :=
  line_source_list (table317_value d) (long317_1.value d) (M := [0, 1, 1, 1, 0, 0, 0, 2, 2, 3, 2, 0,
      0, 0]) (by decide +kernel)
    (o := 4) (a := 1) (by decide) (by decide +kernel) (by norm_num [group317])

/-- The shifts and factors of the line `213*o132`. -/
label_list note317_2 "
2742000633281812635912:-128,-64 2742000633281811587337:128,64 2742000633281811587336:-256"
/-- What this source stands for. -/
theorem source317_2 (d : ℝ) : factorOf d note317_2 * labelValue d long317_2.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group317.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group317.x FactorRuns.line317_2)) :=
  line_source_list (table317_value d) (long317_2.value d) (M := [0, 1, 1, 1, 0, 0, 0, 2, 4, 2, 2, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group317])

/-- The small products of the group with the long factor `.vertex true [2, 1, 3, 1, 3, 2] 3 1 0`. -/
label_list table318 "
28823037615171175:-64,-32 28823037615236710:64,32 28823037615236711:-128"
/-- The test of the group. -/
theorem group318_ok : group318.ok small = true := by decide +kernel
/-- The list has the value of the small products. -/
theorem table318_value (d : ℝ) : HasValue d table318 group318.q (group318.rest (hostPhotons 2)
    (hostDots 2) d small) :=
  Group.merged_value (small_holds d) group318_ok (by decide +kernel)

/-- The shifts and factors of the line `213o*132`. -/
label_list note318_0 "
2742000633281812635912:-128,-64 2742000633281811587337:128,64 2742000633281811587336:-256"
/-- What this source stands for. -/
theorem source318_0 (d : ℝ) : factorOf d note318_0 * labelValue d long318_0.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group318.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group318.x FactorRuns.line318_0)) :=
  line_source_list (table318_value d) (long318_0.value d) (M := [0, 1, 1, 1, 0, 0, 0, 2, 4, 2, 2, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group318])

/-- The shifts and factors of the line `21o3*132`. -/
label_list note318_1 "
2742000650839638941960:-256,-128 2742000650839637893385:256,128 2742000650839637893384:-512"
/-- What this source stands for. -/
theorem source318_1 (d : ℝ) : factorOf d note318_1 * labelValue d long318_1.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group318.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group318.x FactorRuns.line318_1)) :=
  line_source_list (table318_value d) (long318_1.value d) (M := [0, 1, 1, 1, 0, 0, 0, 3, 2, 2, 2, 0,
      0, 0]) (by decide +kernel)
    (o := 4) (a := 1) (by decide) (by decide +kernel) (by norm_num [group318])

/-- The shifts and factors of the line `2o13*132`. -/
label_list note318_2 "
2741982636475489198344:-128,-64 2741982636475488149769:128,64 2741982636475488149768:-256"
/-- What this source stands for. -/
theorem source318_2 (d : ℝ) : factorOf d note318_2 * labelValue d long318_2.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group318.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group318.x FactorRuns.line318_2)) :=
  line_source_list (table318_value d) (long318_2.value d) (M := [0, 1, 1, 1, 0, 0, 0, 2, 2, 2, 4, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group318])

/-- The small products of the group with the long factor `.vertex true [2, 1, 3, 1, 3, 2] 4 0 0`. -/
label_list table319 "
28823037615171175:-64,-32 28823037615236710:128,64 28823037615236711:-128
28823037615302245:-64,-32 28823037615302246:0,-64 28823037615302247:256"
/-- The test of the group. -/
theorem group319_ok : group319.ok small = true := by decide +kernel
/-- The list has the value of the small products. -/
theorem table319_value (d : ℝ) : HasValue d table319 group319.q (group319.rest (hostPhotons 2)
    (hostDots 2) d small) :=
  Group.merged_value (small_holds d) group319_ok (by decide +kernel)

/-- The shifts and factors of the line `2131*32`. -/
label_list note319_0 "
2742000650873998680328:-128,-64 2742000650873997631753:256,128 2742000650873997631752:-256
2742000650873996583178:-128,-64 2742000650873996583177:0,-128 2742000650873996583176:512"
/-- What this source stands for. -/
theorem source319_0 (d : ℝ) : factorOf d note319_0 * labelValue d long319_0.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group319.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group319.x FactorRuns.line319_0)) :=
  line_source_list (table319_value d) (long319_0.value d) (M := [0, 1, 1, 1, 0, 0, 0, 2, 2, 2, 2, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group319])

/-- The small products of the group with the long factor `.vertex true [2, 1, 3, 1, 3, 2] 4 0 1`. -/
label_list table320 "
28823037615171175:-64,-32 28823037615236710:64,32 28823037615236711:-128"
/-- The test of the group. -/
theorem group320_ok : group320.ok small = true := by decide +kernel
/-- The list has the value of the small products. -/
theorem table320_value (d : ℝ) : HasValue d table320 group320.q (group320.rest (hostPhotons 2)
    (hostDots 2) d small) :=
  Group.merged_value (small_holds d) group320_ok (by decide +kernel)

/-- The shifts and factors of the line `2131*3o2`. -/
label_list note320_0 "
2741982636475489198344:-128,-64 2741982636475488149769:128,64 2741982636475488149768:-256"
/-- What this source stands for. -/
theorem source320_0 (d : ℝ) : factorOf d note320_0 * labelValue d long320_0.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group320.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group320.x FactorRuns.line320_0)) :=
  line_source_list (table320_value d) (long320_0.value d) (M := [0, 1, 1, 1, 0, 0, 0, 2, 2, 2, 4, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group320])

/-- The shifts and factors of the line `2131*o32`. -/
label_list note320_1 "
2742000087924045259016:-128,-64 2742000087924044210441:128,64 2742000087924044210440:-256"
/-- What this source stands for. -/
theorem source320_1 (d : ℝ) : factorOf d note320_1 * labelValue d long320_1.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group320.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group320.x FactorRuns.line320_1)) :=
  line_source_list (table320_value d) (long320_1.value d) (M := [0, 1, 1, 1, 0, 0, 0, 2, 2, 4, 2, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group320])

/-- The small products of the group with the long factor `.vertex true [2, 1, 3, 1, 3, 2] 4 1 0`. -/
label_list table321 "
28823037615171175:-64,-32 28823037615236710:64,32 28823037615236711:-128"
/-- The test of the group. -/
theorem group321_ok : group321.ok small = true := by decide +kernel
/-- The list has the value of the small products. -/
theorem table321_value (d : ℝ) : HasValue d table321 group321.q (group321.rest (hostPhotons 2)
    (hostDots 2) d small) :=
  Group.merged_value (small_holds d) group321_ok (by decide +kernel)

/-- The shifts and factors of the line `2131o*32`. -/
label_list note321_0 "
2742000087924045259016:-128,-64 2742000087924044210441:128,64 2742000087924044210440:-256"
/-- What this source stands for. -/
theorem source321_0 (d : ℝ) : factorOf d note321_0 * labelValue d long321_0.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group321.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group321.x FactorRuns.line321_0)) :=
  line_source_list (table321_value d) (long321_0.value d) (M := [0, 1, 1, 1, 0, 0, 0, 2, 2, 4, 2, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group321])

/-- The shifts and factors of the line `213o1*32`. -/
label_list note321_1 "
2742000642077905658120:-256,-128 2742000642077904609545:256,128 2742000642077904609544:-512"
/-- What this source stands for. -/
theorem source321_1 (d : ℝ) : factorOf d note321_1 * labelValue d long321_1.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group321.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group321.x FactorRuns.line321_1)) :=
  line_source_list (table321_value d) (long321_1.value d) (M := [0, 1, 1, 1, 0, 0, 0, 2, 3, 2, 2, 0,
      0, 0]) (by decide +kernel)
    (o := 4) (a := 1) (by decide) (by decide +kernel) (by norm_num [group321])

/-- The shifts and factors of the line `21o31*32`. -/
label_list note321_2 "
2742000650839638941960:-256,-128 2742000650839637893385:256,128 2742000650839637893384:-512"
/-- What this source stands for. -/
theorem source321_2 (d : ℝ) : factorOf d note321_2 * labelValue d long321_2.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group321.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group321.x FactorRuns.line321_2)) :=
  line_source_list (table321_value d) (long321_2.value d) (M := [0, 1, 1, 1, 0, 0, 0, 3, 2, 2, 2, 0,
      0, 0]) (by decide +kernel)
    (o := 4) (a := 1) (by decide) (by decide +kernel) (by norm_num [group321])

/-- The shifts and factors of the line `2o131*32`. -/
label_list note321_3 "
2741982636475489198344:-128,-64 2741982636475488149769:128,64 2741982636475488149768:-256"
/-- What this source stands for. -/
theorem source321_3 (d : ℝ) : factorOf d note321_3 * labelValue d long321_3.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group321.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group321.x FactorRuns.line321_3)) :=
  line_source_list (table321_value d) (long321_3.value d) (M := [0, 1, 1, 1, 0, 0, 0, 2, 2, 2, 4, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group321])

/-- The small products of the group with the long factor `.vertex true [2, 1, 3, 1, 3, 2] 5 0 0`. -/
label_list table322 "
28823037615171175:-64,-32 28823037615236710:128,64 28823037615236711:-128
28823037615302245:-64,-32 28823037615302246:0,-64 28823037615302247:256"
/-- The test of the group. -/
theorem group322_ok : group322.ok small = true := by decide +kernel
/-- The list has the value of the small products. -/
theorem table322_value (d : ℝ) : HasValue d table322 group322.q (group322.rest (hostPhotons 2)
    (hostDots 2) d small) :=
  Group.merged_value (small_holds d) group322_ok (by decide +kernel)

/-- The shifts and factors of the line `21313*2`. -/
label_list note322_0 "
2741982636475489198344:-128,-64 2741982636475488149769:256,128 2741982636475488149768:-256
2741982636475487101194:-128,-64 2741982636475487101193:0,-128 2741982636475487101192:512"
/-- What this source stands for. -/
theorem source322_0 (d : ℝ) : factorOf d note322_0 * labelValue d long322_0.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group322.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group322.x FactorRuns.line322_0)) :=
  line_source_list (table322_value d) (long322_0.value d) (M := [0, 1, 1, 1, 0, 0, 0, 2, 2, 2, 4, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group322])

/-- The small products of the group with the long factor `.vertex true [2, 1, 3, 1, 3, 2] 5 1 0`. -/
label_list table324 "
28823037615171175:-64,-32 28823037615236710:64,32 28823037615236711:-128"
/-- The test of the group. -/
theorem group324_ok : group324.ok small = true := by decide +kernel
/-- The list has the value of the small products. -/
theorem table324_value (d : ℝ) : HasValue d table324 group324.q (group324.rest (hostPhotons 2)
    (hostDots 2) d small) :=
  Group.merged_value (small_holds d) group324_ok (by decide +kernel)

/-- The shifts and factors of the line `21313o*2`. -/
label_list note324_0 "
2741973629276234457352:-128,-64 2741973629276233408777:128,64 2741973629276233408776:-256"
/-- What this source stands for. -/
theorem source324_0 (d : ℝ) : factorOf d note324_0 * labelValue d long324_0.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group324.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group324.x FactorRuns.line324_0)) :=
  line_source_list (table324_value d) (long324_0.value d) (M := [0, 1, 1, 1, 0, 0, 0, 2, 2, 2, 5, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group324])

/-- The shifts and factors of the line `2131o3*2`. -/
label_list note324_1 "
2741982355000512487688:-128,-64 2741982355000511439113:128,64 2741982355000511439112:-256"
/-- What this source stands for. -/
theorem source324_1 (d : ℝ) : factorOf d note324_1 * labelValue d long324_1.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group324.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group324.x FactorRuns.line324_1)) :=
  line_source_list (table324_value d) (long324_1.value d) (M := [0, 1, 1, 1, 0, 0, 0, 2, 2, 3, 4, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group324])

/-- The shifts and factors of the line `213o13*2`. -/
label_list note324_2 "
2741982627679396176136:-128,-64 2741982627679395127561:128,64 2741982627679395127560:-256"
/-- What this source stands for. -/
theorem source324_2 (d : ℝ) : factorOf d note324_2 * labelValue d long324_2.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group324.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group324.x FactorRuns.line324_2)) :=
  line_source_list (table324_value d) (long324_2.value d) (M := [0, 1, 1, 1, 0, 0, 0, 2, 3, 2, 4, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group324])

/-- The shifts and factors of the line `21o313*2`. -/
label_list note324_3 "
2741982636441129459976:-128,-64 2741982636441128411401:128,64 2741982636441128411400:-256"
/-- What this source stands for. -/
theorem source324_3 (d : ℝ) : factorOf d note324_3 * labelValue d long324_3.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group324.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group324.x FactorRuns.line324_3)) :=
  line_source_list (table324_value d) (long324_3.value d) (M := [0, 1, 1, 1, 0, 0, 0, 3, 2, 2, 4, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group324])

/-- The shifts and factors of the line `2o1313*2`. -/
label_list note324_4 "
2741973629276234457352:-128,-64 2741973629276233408777:128,64 2741973629276233408776:-256"
/-- What this source stands for. -/
theorem source324_4 (d : ℝ) : factorOf d note324_4 * labelValue d long324_4.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group324.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group324.x FactorRuns.line324_4)) :=
  line_source_list (table324_value d) (long324_4.value d) (M := [0, 1, 1, 1, 0, 0, 0, 2, 2, 2, 5, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group324])

/-- The small products of the group with the long factor `.vertex true [2, 3, 1, 3, 2, 1] 1 0 0`. -/
label_list table325 "
28823037615171175:-64,-32 28823037615236710:128,64 28823037615236711:-128
28823037615302245:-64,-32 28823037615302246:0,-64 28823037615302247:256"
/-- The test of the group. -/
theorem group325_ok : group325.ok small = true := by decide +kernel
/-- The list has the value of the small products. -/
theorem table325_value (d : ℝ) : HasValue d table325 group325.q (group325.rest (hostPhotons 2)
    (hostDots 2) d small) :=
  Group.merged_value (small_holds d) group325_ok (by decide +kernel)

/-- The shifts and factors of the line `2*31321`. -/
label_list note325_0 "
2742000650871851196680:-128,-64 2742000650871850148105:256,128 2742000650871850148104:-256
2742000650871849099530:-128,-64 2742000650871849099529:0,-128 2742000650871849099528:512"
/-- What this source stands for. -/
theorem source325_0 (d : ℝ) : factorOf d note325_0 * labelValue d long325_0.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group325.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group325.x FactorRuns.line325_0)) :=
  line_source_list (table325_value d) (long325_0.value d) (M := [0, 1, 1, 1, 0, 0, 2, 2, 2, 2, 2, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group325])

/-- The small products of the group with the long factor `.vertex true [2, 3, 1, 3, 2, 1] 1 0 1`. -/
label_list table326 "
28823037615171175:-64,-32 28823037615236710:64,32 28823037615236711:-128"
/-- The test of the group. -/
theorem group326_ok : group326.ok small = true := by decide +kernel
/-- The list has the value of the small products. -/
theorem table326_value (d : ℝ) : HasValue d table326 group326.q (group326.rest (hostPhotons 2)
    (hostDots 2) d small) :=
  Group.merged_value (small_holds d) group326_ok (by decide +kernel)

/-- The shifts and factors of the line `2*3132o1`. -/
label_list note326_0 "
2742000650870777454856:-128,-64 2742000650870776406281:128,64 2742000650870776406280:-256"
/-- What this source stands for. -/
theorem source326_0 (d : ℝ) : factorOf d note326_0 * labelValue d long326_0.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group326.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group326.x FactorRuns.line326_0)) :=
  line_source_list (table326_value d) (long326_0.value d) (M := [0, 1, 1, 1, 0, 0, 3, 2, 2, 2, 2, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group326])

/-- The shifts and factors of the line `2*313o21`. -/
label_list note326_1 "
2742000650837491458312:-256,-128 2742000650837490409737:256,128 2742000650837490409736:-512"
/-- What this source stands for. -/
theorem source326_1 (d : ℝ) : factorOf d note326_1 * labelValue d long326_1.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group326.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group326.x FactorRuns.line326_1)) :=
  line_source_list (table326_value d) (long326_1.value d) (M := [0, 1, 1, 1, 0, 0, 2, 3, 2, 2, 2, 0,
      0, 0]) (by decide +kernel)
    (o := 4) (a := 1) (by decide) (by decide +kernel) (by norm_num [group326])

/-- The shifts and factors of the line `2*31o321`. -/
label_list note326_2 "
2742000642075758174472:-128,-64 2742000642075757125897:128,64 2742000642075757125896:-256"
/-- What this source stands for. -/
theorem source326_2 (d : ℝ) : factorOf d note326_2 * labelValue d long326_2.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group326.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group326.x FactorRuns.line326_2)) :=
  line_source_list (table326_value d) (long326_2.value d) (M := [0, 1, 1, 1, 0, 0, 2, 2, 3, 2, 2, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group326])

/-- The shifts and factors of the line `2*3o1321`. -/
label_list note326_3 "
2742000369396874486024:-128,-64 2742000369396873437449:128,64 2742000369396873437448:-256"
/-- What this source stands for. -/
theorem source326_3 (d : ℝ) : factorOf d note326_3 * labelValue d long326_3.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group326.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group326.x FactorRuns.line326_3)) :=
  line_source_list (table326_value d) (long326_3.value d) (M := [0, 1, 1, 1, 0, 0, 2, 2, 2, 3, 2, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group326])

/-- The shifts and factors of the line `2*o31321`. -/
label_list note326_4 "
2741982636473341714696:-128,-64 2741982636473340666121:128,64 2741982636473340666120:-256"
/-- What this source stands for. -/
theorem source326_4 (d : ℝ) : factorOf d note326_4 * labelValue d long326_4.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group326.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group326.x FactorRuns.line326_4)) :=
  line_source_list (table326_value d) (long326_4.value d) (M := [0, 1, 1, 1, 0, 0, 2, 2, 2, 2, 4, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group326])

/-- The small products of the group with the long factor `.vertex true [2, 3, 1, 3, 2, 1] 2 0 0`. -/
label_list table328 "
28823037615171175:-64,-32 28823037615236710:128,64 28823037615236711:-128
28823037615302245:-64,-32 28823037615302246:0,-64 28823037615302247:256"
/-- The test of the group. -/
theorem group328_ok : group328.ok small = true := by decide +kernel
/-- The list has the value of the small products. -/
theorem table328_value (d : ℝ) : HasValue d table328 group328.q (group328.rest (hostPhotons 2)
    (hostDots 2) d small) :=
  Group.merged_value (small_holds d) group328_ok (by decide +kernel)

/-- The shifts and factors of the line `23*1321`. -/
label_list note328_0 "
2742000650871851196680:-128,-64 2742000650871850148105:256,128 2742000650871850148104:-256
2742000650871849099530:-128,-64 2742000650871849099529:0,-128 2742000650871849099528:512"
/-- What this source stands for. -/
theorem source328_0 (d : ℝ) : factorOf d note328_0 * labelValue d long328_0.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group328.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group328.x FactorRuns.line328_0)) :=
  line_source_list (table328_value d) (long328_0.value d) (M := [0, 1, 1, 1, 0, 0, 2, 2, 2, 2, 2, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group328])

/-- The small products of the group with the long factor `.vertex true [2, 3, 1, 3, 2, 1] 2 0 1`. -/
label_list table329 "
28823037615171175:-64,-32 28823037615236710:64,32 28823037615236711:-128"
/-- The test of the group. -/
theorem group329_ok : group329.ok small = true := by decide +kernel
/-- The list has the value of the small products. -/
theorem table329_value (d : ℝ) : HasValue d table329 group329.q (group329.rest (hostPhotons 2)
    (hostDots 2) d small) :=
  Group.merged_value (small_holds d) group329_ok (by decide +kernel)

/-- The shifts and factors of the line `23*132o1`. -/
label_list note329_0 "
2742000650870777454856:-128,-64 2742000650870776406281:128,64 2742000650870776406280:-256"
/-- What this source stands for. -/
theorem source329_0 (d : ℝ) : factorOf d note329_0 * labelValue d long329_0.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group329.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group329.x FactorRuns.line329_0)) :=
  line_source_list (table329_value d) (long329_0.value d) (M := [0, 1, 1, 1, 0, 0, 3, 2, 2, 2, 2, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group329])

/-- The shifts and factors of the line `23*13o21`. -/
label_list note329_1 "
2742000650837491458312:-128,-64 2742000650837490409737:128,64 2742000650837490409736:-256"
/-- What this source stands for. -/
theorem source329_1 (d : ℝ) : factorOf d note329_1 * labelValue d long329_1.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group329.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group329.x FactorRuns.line329_1)) :=
  line_source_list (table329_value d) (long329_1.value d) (M := [0, 1, 1, 1, 0, 0, 2, 3, 2, 2, 2, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group329])

/-- The shifts and factors of the line `23*1o321`. -/
label_list note329_2 "
2742000642075758174472:-256,-128 2742000642075757125897:256,128 2742000642075757125896:-512"
/-- What this source stands for. -/
theorem source329_2 (d : ℝ) : factorOf d note329_2 * labelValue d long329_2.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group329.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group329.x FactorRuns.line329_2)) :=
  line_source_list (table329_value d) (long329_2.value d) (M := [0, 1, 1, 1, 0, 0, 2, 2, 3, 2, 2, 0,
      0, 0]) (by decide +kernel)
    (o := 4) (a := 1) (by decide) (by decide +kernel) (by norm_num [group329])

/-- The shifts and factors of the line `23*o1321`. -/
label_list note329_3 "
2742000087921897775368:-128,-64 2742000087921896726793:128,64 2742000087921896726792:-256"
/-- What this source stands for. -/
theorem source329_3 (d : ℝ) : factorOf d note329_3 * labelValue d long329_3.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group329.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group329.x FactorRuns.line329_3)) :=
  line_source_list (table329_value d) (long329_3.value d) (M := [0, 1, 1, 1, 0, 0, 2, 2, 2, 4, 2, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group329])

/-- The small products of the group with the long factor `.vertex true [2, 3, 1, 3, 2, 1] 2 1 0`. -/
label_list table330 "
28823037615171175:-64,-32 28823037615236710:64,32 28823037615236711:-128"
/-- The test of the group. -/
theorem group330_ok : group330.ok small = true := by decide +kernel
/-- The list has the value of the small products. -/
theorem table330_value (d : ℝ) : HasValue d table330 group330.q (group330.rest (hostPhotons 2)
    (hostDots 2) d small) :=
  Group.merged_value (small_holds d) group330_ok (by decide +kernel)

/-- The shifts and factors of the line `23o*1321`. -/
label_list note330_0 "
2742000087921897775368:-128,-64 2742000087921896726793:128,64 2742000087921896726792:-256"
/-- What this source stands for. -/
theorem source330_0 (d : ℝ) : factorOf d note330_0 * labelValue d long330_0.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group330.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group330.x FactorRuns.line330_0)) :=
  line_source_list (table330_value d) (long330_0.value d) (M := [0, 1, 1, 1, 0, 0, 2, 2, 2, 4, 2, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group330])

/-- The shifts and factors of the line `2o3*1321`. -/
label_list note330_1 "
2741991643672596455688:-128,-64 2741991643672595407113:128,64 2741991643672595407112:-256"
/-- What this source stands for. -/
theorem source330_1 (d : ℝ) : factorOf d note330_1 * labelValue d long330_1.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group330.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group330.x FactorRuns.line330_1)) :=
  line_source_list (table330_value d) (long330_1.value d) (M := [0, 1, 1, 1, 0, 0, 2, 2, 2, 2, 3, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group330])

/-- The small products of the group with the long factor `.vertex true [2, 3, 1, 3, 2, 1] 3 0 0`. -/
label_list table331 "
28823037615171175:-64,-32 28823037615236710:128,64 28823037615236711:-128
28823037615302245:-64,-32 28823037615302246:0,-64 28823037615302247:256"
/-- The test of the group. -/
theorem group331_ok : group331.ok small = true := by decide +kernel
/-- The list has the value of the small products. -/
theorem table331_value (d : ℝ) : HasValue d table331 group331.q (group331.rest (hostPhotons 2)
    (hostDots 2) d small) :=
  Group.merged_value (small_holds d) group331_ok (by decide +kernel)

/-- The shifts and factors of the line `231*321`. -/
label_list note331_0 "
2742000650871851196680:-128,-64 2742000650871850148105:256,128 2742000650871850148104:-256
2742000650871849099530:-128,-64 2742000650871849099529:0,-128 2742000650871849099528:512"
/-- What this source stands for. -/
theorem source331_0 (d : ℝ) : factorOf d note331_0 * labelValue d long331_0.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group331.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group331.x FactorRuns.line331_0)) :=
  line_source_list (table331_value d) (long331_0.value d) (M := [0, 1, 1, 1, 0, 0, 2, 2, 2, 2, 2, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group331])

/-- The small products of the group with the long factor `.vertex true [2, 3, 1, 3, 2, 1] 3 0 1`. -/
label_list table332 "
28823037615171175:-64,-32 28823037615236710:64,32 28823037615236711:-128"
/-- The test of the group. -/
theorem group332_ok : group332.ok small = true := by decide +kernel
/-- The list has the value of the small products. -/
theorem table332_value (d : ℝ) : HasValue d table332 group332.q (group332.rest (hostPhotons 2)
    (hostDots 2) d small) :=
  Group.merged_value (small_holds d) group332_ok (by decide +kernel)

/-- The shifts and factors of the line `231*32o1`. -/
label_list note332_0 "
2742000650870777454856:-128,-64 2742000650870776406281:128,64 2742000650870776406280:-256"
/-- What this source stands for. -/
theorem source332_0 (d : ℝ) : factorOf d note332_0 * labelValue d long332_0.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group332.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group332.x FactorRuns.line332_0)) :=
  line_source_list (table332_value d) (long332_0.value d) (M := [0, 1, 1, 1, 0, 0, 3, 2, 2, 2, 2, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group332])

/-- The shifts and factors of the line `231*3o21`. -/
label_list note332_1 "
2742000650837491458312:-128,-64 2742000650837490409737:128,64 2742000650837490409736:-256"
/-- What this source stands for. -/
theorem source332_1 (d : ℝ) : factorOf d note332_1 * labelValue d long332_1.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group332.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group332.x FactorRuns.line332_1)) :=
  line_source_list (table332_value d) (long332_1.value d) (M := [0, 1, 1, 1, 0, 0, 2, 3, 2, 2, 2, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group332])

/-- The shifts and factors of the line `231*o321`. -/
label_list note332_2 "
2742000633279665152264:-128,-64 2742000633279664103689:128,64 2742000633279664103688:-256"
/-- What this source stands for. -/
theorem source332_2 (d : ℝ) : factorOf d note332_2 * labelValue d long332_2.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group332.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group332.x FactorRuns.line332_2)) :=
  line_source_list (table332_value d) (long332_2.value d) (M := [0, 1, 1, 1, 0, 0, 2, 2, 4, 2, 2, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group332])

/-- The small products of the group with the long factor `.vertex true [2, 3, 1, 3, 2, 1] 3 1 0`. -/
label_list table333 "
28823037615171175:-64,-32 28823037615236710:64,32 28823037615236711:-128"
/-- The test of the group. -/
theorem group333_ok : group333.ok small = true := by decide +kernel
/-- The list has the value of the small products. -/
theorem table333_value (d : ℝ) : HasValue d table333 group333.q (group333.rest (hostPhotons 2)
    (hostDots 2) d small) :=
  Group.merged_value (small_holds d) group333_ok (by decide +kernel)

/-- The shifts and factors of the line `231o*321`. -/
label_list note333_0 "
2742000633279665152264:-128,-64 2742000633279664103689:128,64 2742000633279664103688:-256"
/-- What this source stands for. -/
theorem source333_0 (d : ℝ) : factorOf d note333_0 * labelValue d long333_0.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group333.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group333.x FactorRuns.line333_0)) :=
  line_source_list (table333_value d) (long333_0.value d) (M := [0, 1, 1, 1, 0, 0, 2, 2, 4, 2, 2, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group333])

/-- The shifts and factors of the line `23o1*321`. -/
label_list note333_1 "
2742000369396874486024:-256,-128 2742000369396873437449:256,128 2742000369396873437448:-512"
/-- What this source stands for. -/
theorem source333_1 (d : ℝ) : factorOf d note333_1 * labelValue d long333_1.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group333.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group333.x FactorRuns.line333_1)) :=
  line_source_list (table333_value d) (long333_1.value d) (M := [0, 1, 1, 1, 0, 0, 2, 2, 2, 3, 2, 0,
      0, 0]) (by decide +kernel)
    (o := 4) (a := 1) (by decide) (by decide +kernel) (by norm_num [group333])

/-- The shifts and factors of the line `2o31*321`. -/
label_list note333_2 "
2741991643672596455688:-128,-64 2741991643672595407113:128,64 2741991643672595407112:-256"
/-- What this source stands for. -/
theorem source333_2 (d : ℝ) : factorOf d note333_2 * labelValue d long333_2.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group333.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group333.x FactorRuns.line333_2)) :=
  line_source_list (table333_value d) (long333_2.value d) (M := [0, 1, 1, 1, 0, 0, 2, 2, 2, 2, 3, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group333])

/-- The small products of the group with the long factor `.vertex true [2, 3, 1, 3, 2, 1] 4 0 0`. -/
label_list table334 "
28823037615171175:-64,-32 28823037615236710:128,64 28823037615236711:-128
28823037615302245:-64,-32 28823037615302246:0,-64 28823037615302247:256"
/-- The test of the group. -/
theorem group334_ok : group334.ok small = true := by decide +kernel
/-- The list has the value of the small products. -/
theorem table334_value (d : ℝ) : HasValue d table334 group334.q (group334.rest (hostPhotons 2)
    (hostDots 2) d small) :=
  Group.merged_value (small_holds d) group334_ok (by decide +kernel)

/-- The shifts and factors of the line `2313*21`. -/
label_list note334_0 "
2742000650871851196680:-128,-64 2742000650871850148105:256,128 2742000650871850148104:-256
2742000650871849099530:-128,-64 2742000650871849099529:0,-128 2742000650871849099528:512"
/-- What this source stands for. -/
theorem source334_0 (d : ℝ) : factorOf d note334_0 * labelValue d long334_0.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group334.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group334.x FactorRuns.line334_0)) :=
  line_source_list (table334_value d) (long334_0.value d) (M := [0, 1, 1, 1, 0, 0, 2, 2, 2, 2, 2, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group334])

/-- The small products of the group with the long factor `.vertex true [2, 3, 1, 3, 2, 1] 4 0 1`. -/
label_list table335 "
28823037615171175:-64,-32 28823037615236710:64,32 28823037615236711:-128"
/-- The test of the group. -/
theorem group335_ok : group335.ok small = true := by decide +kernel
/-- The list has the value of the small products. -/
theorem table335_value (d : ℝ) : HasValue d table335 group335.q (group335.rest (hostPhotons 2)
    (hostDots 2) d small) :=
  Group.merged_value (small_holds d) group335_ok (by decide +kernel)

/-- The shifts and factors of the line `2313*2o1`. -/
label_list note335_0 "
2742000650870777454856:-128,-64 2742000650870776406281:128,64 2742000650870776406280:-256"
/-- What this source stands for. -/
theorem source335_0 (d : ℝ) : factorOf d note335_0 * labelValue d long335_0.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group335.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group335.x FactorRuns.line335_0)) :=
  line_source_list (table335_value d) (long335_0.value d) (M := [0, 1, 1, 1, 0, 0, 3, 2, 2, 2, 2, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group335])

/-- The shifts and factors of the line `2313*o21`. -/
label_list note335_1 "
2742000650803131719944:-128,-64 2742000650803130671369:128,64 2742000650803130671368:-256"
/-- What this source stands for. -/
theorem source335_1 (d : ℝ) : factorOf d note335_1 * labelValue d long335_1.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group335.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group335.x FactorRuns.line335_1)) :=
  line_source_list (table335_value d) (long335_1.value d) (M := [0, 1, 1, 1, 0, 0, 2, 4, 2, 2, 2, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group335])

/-- The small products of the group with the long factor `.vertex true [2, 3, 1, 3, 2, 1] 4 1 0`. -/
label_list table336 "
28823037615171175:-64,-32 28823037615236710:64,32 28823037615236711:-128"
/-- The test of the group. -/
theorem group336_ok : group336.ok small = true := by decide +kernel
/-- The list has the value of the small products. -/
theorem table336_value (d : ℝ) : HasValue d table336 group336.q (group336.rest (hostPhotons 2)
    (hostDots 2) d small) :=
  Group.merged_value (small_holds d) group336_ok (by decide +kernel)

/-- The shifts and factors of the line `2313o*21`. -/
label_list note336_0 "
2742000650803131719944:-128,-64 2742000650803130671369:128,64 2742000650803130671368:-256"
/-- What this source stands for. -/
theorem source336_0 (d : ℝ) : factorOf d note336_0 * labelValue d long336_0.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group336.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group336.x FactorRuns.line336_0)) :=
  line_source_list (table336_value d) (long336_0.value d) (M := [0, 1, 1, 1, 0, 0, 2, 4, 2, 2, 2, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group336])

/-- The shifts and factors of the line `231o3*21`. -/
label_list note336_1 "
2742000642075758174472:-128,-64 2742000642075757125897:128,64 2742000642075757125896:-256"
/-- What this source stands for. -/
theorem source336_1 (d : ℝ) : factorOf d note336_1 * labelValue d long336_1.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group336.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group336.x FactorRuns.line336_1)) :=
  line_source_list (table336_value d) (long336_1.value d) (M := [0, 1, 1, 1, 0, 0, 2, 2, 3, 2, 2, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group336])

/-- The shifts and factors of the line `23o13*21`. -/
label_list note336_2 "
2742000369396874486024:-128,-64 2742000369396873437449:128,64 2742000369396873437448:-256"
/-- What this source stands for. -/
theorem source336_2 (d : ℝ) : factorOf d note336_2 * labelValue d long336_2.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group336.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group336.x FactorRuns.line336_2)) :=
  line_source_list (table336_value d) (long336_2.value d) (M := [0, 1, 1, 1, 0, 0, 2, 2, 2, 3, 2, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group336])

/-- The shifts and factors of the line `2o313*21`. -/
label_list note336_3 "
2741991643672596455688:-256,-128 2741991643672595407113:256,128 2741991643672595407112:-512"
/-- What this source stands for. -/
theorem source336_3 (d : ℝ) : factorOf d note336_3 * labelValue d long336_3.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group336.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group336.x FactorRuns.line336_3)) :=
  line_source_list (table336_value d) (long336_3.value d) (M := [0, 1, 1, 1, 0, 0, 2, 2, 2, 2, 3, 0,
      0, 0]) (by decide +kernel)
    (o := 4) (a := 1) (by decide) (by decide +kernel) (by norm_num [group336])

/-- The small products of the group with the long factor `.vertex true [2, 3, 1, 3, 2, 1] 5 0 0`. -/
label_list table337 "
28823037615171175:-64,-32 28823037615236710:128,64 28823037615236711:-128
28823037615302245:-64,-32 28823037615302246:0,-64 28823037615302247:256"
/-- The test of the group. -/
theorem group337_ok : group337.ok small = true := by decide +kernel
/-- The list has the value of the small products. -/
theorem table337_value (d : ℝ) : HasValue d table337 group337.q (group337.rest (hostPhotons 2)
    (hostDots 2) d small) :=
  Group.merged_value (small_holds d) group337_ok (by decide +kernel)

/-- The shifts and factors of the line `23132*1`. -/
label_list note337_0 "
2742000650871851196680:-128,-64 2742000650871850148105:256,128 2742000650871850148104:-256
2742000650871849099530:-128,-64 2742000650871849099529:0,-128 2742000650871849099528:512"
/-- What this source stands for. -/
theorem source337_0 (d : ℝ) : factorOf d note337_0 * labelValue d long337_0.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group337.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group337.x FactorRuns.line337_0)) :=
  line_source_list (table337_value d) (long337_0.value d) (M := [0, 1, 1, 1, 0, 0, 2, 2, 2, 2, 2, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group337])

/-- The small products of the group with the long factor `.vertex true [2, 3, 1, 3, 2, 1] 5 1 0`. -/
label_list table339 "
28823037615171175:-64,-32 28823037615236710:64,32 28823037615236711:-128"
/-- The test of the group. -/
theorem group339_ok : group339.ok small = true := by decide +kernel
/-- The list has the value of the small products. -/
theorem table339_value (d : ℝ) : HasValue d table339 group339.q (group339.rest (hostPhotons 2)
    (hostDots 2) d small) :=
  Group.merged_value (small_holds d) group339_ok (by decide +kernel)

/-- The shifts and factors of the line `23132o*1`. -/
label_list note339_0 "
2742000650869703713032:-128,-64 2742000650869702664457:128,64 2742000650869702664456:-256"
/-- What this source stands for. -/
theorem source339_0 (d : ℝ) : factorOf d note339_0 * labelValue d long339_0.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group339.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group339.x FactorRuns.line339_0)) :=
  line_source_list (table339_value d) (long339_0.value d) (M := [0, 1, 1, 1, 0, 0, 4, 2, 2, 2, 2, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group339])

/-- The shifts and factors of the line `2313o2*1`. -/
label_list note339_1 "
2742000650837491458312:-128,-64 2742000650837490409737:128,64 2742000650837490409736:-256"
/-- What this source stands for. -/
theorem source339_1 (d : ℝ) : factorOf d note339_1 * labelValue d long339_1.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group339.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group339.x FactorRuns.line339_1)) :=
  line_source_list (table339_value d) (long339_1.value d) (M := [0, 1, 1, 1, 0, 0, 2, 3, 2, 2, 2, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group339])

/-- The shifts and factors of the line `231o32*1`. -/
label_list note339_2 "
2742000642075758174472:-128,-64 2742000642075757125897:128,64 2742000642075757125896:-256"
/-- What this source stands for. -/
theorem source339_2 (d : ℝ) : factorOf d note339_2 * labelValue d long339_2.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group339.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group339.x FactorRuns.line339_2)) :=
  line_source_list (table339_value d) (long339_2.value d) (M := [0, 1, 1, 1, 0, 0, 2, 2, 3, 2, 2, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group339])

/-- The shifts and factors of the line `23o132*1`. -/
label_list note339_3 "
2742000369396874486024:-128,-64 2742000369396873437449:128,64 2742000369396873437448:-256"
/-- What this source stands for. -/
theorem source339_3 (d : ℝ) : factorOf d note339_3 * labelValue d long339_3.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group339.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group339.x FactorRuns.line339_3)) :=
  line_source_list (table339_value d) (long339_3.value d) (M := [0, 1, 1, 1, 0, 0, 2, 2, 2, 3, 2, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group339])

/-- The shifts and factors of the line `2o3132*1`. -/
label_list note339_4 "
2741991643672596455688:-128,-64 2741991643672595407113:128,64 2741991643672595407112:-256"
/-- What this source stands for. -/
theorem source339_4 (d : ℝ) : factorOf d note339_4 * labelValue d long339_4.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group339.rest (hostPhotons 2) (hostDots 2) d small *
      lineLabels (hostPhotons 2) (hostDots 2) d group339.x FactorRuns.line339_4)) :=
  line_source_list (table339_value d) (long339_4.value d) (M := [0, 1, 1, 1, 0, 0, 2, 2, 2, 2, 3, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group339])
end

end QED.FourLoop.GroupV.OtherFive.Host2
