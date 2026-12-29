/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.FactorRuns.Lines09
public import QED.FourLoop.GroupV.FactorRuns.Lines10
public import QED.FourLoop.GroupV.FactorRuns.Lines11
public import QED.FourLoop.GroupV.FactorRuns.Lines12
public import QED.FourLoop.GroupV.FactorRuns.Lines13
public import QED.FourLoop.GroupV.FactorRuns.Lines14
public import QED.FourLoop.GroupV.OtherFive.Host1.Long
public import QED.FourLoop.GroupV.SetFive.Runs.Terms01
public import QED.FourLoop.GroupV.SetFive.Runs.Terms02
public import QED.FourLoop.GroupV.SetFive.Runs.Terms05
public import QED.FourLoop.GroupV.SetFour.Runs.Terms01
public import QED.FourLoop.GroupV.SetFour.Runs.Terms02
public import QED.FourLoop.GroupV.SetFour.Runs.Terms03
public import QED.FourLoop.GroupV.SetOne.Runs.Terms01
public import QED.FourLoop.GroupV.SetOne.Runs.Terms02
public import QED.FourLoop.GroupV.SetOne.Runs.Terms03
public import QED.FourLoop.GroupV.SetOne.Runs.Terms07
public import QED.FourLoop.GroupV.SetOne.Runs.Terms08
public import QED.FourLoop.GroupV.SetTwo.Runs.Terms01
public import QED.FourLoop.GroupV.SetTwo.Runs.Terms02
public import QED.FourLoop.GroupV.SetTwo.Runs.Terms03
public import QED.FourLoop.GroupV.SetTwo.Runs.Terms07
public import QED.FourLoop.GroupV.OtherFive.Host1.Small
public import QED.FourLoop.GroupV.OtherFive.Host1.Blocks
public meta import QED.FourLoop.GroupV.ListText

/-!
# The sources of the host 1

`note..`: the shifts and factors of each source; `source..`: what the source stands for;
`table..`: the small products of the terms with the same long factor. Written by a program.
-/

@[expose] public section

open QED.DimReg QED.DimReg.GaussCert
open QED.FourLoop.LineTrace.PackedSound QED.FourLoop.LineTrace.PackedSound.Groups
open QED.FourLoop.GroupV QED.FourLoop.GroupV.TraceLabels
open QED.FourLoop.GroupV.Word hiding Point

namespace QED.FourLoop.GroupV.OtherFive.Host1
noncomputable section

/-- The shift and the factor of the word with the run `run0426`. -/
def note0426 : List (ℕ × List ℤ) := [(2742000650871781990664, [2])]
/-- What this source stands for. -/
theorem source0426 (d : ℝ) : factorOf d note0426 * labelValue d SetOne.Runs.run0426.r_7 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 1) (hostDots 1) d (bare 2 [0, 1, 0, 2, 3, 1,
        2, 3] 1)) :=
  word_source (SetOne.Runs.term0426 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0382`. -/
def note0382 : List (ℕ × List ℤ) := [(2742000650871781990664, [2])]
/-- What this source stands for. -/
theorem source0382 (d : ℝ) : factorOf d note0382 * labelValue d SetOne.Runs.run0382.r_8 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 1) (hostDots 1) d (bare 2 [0, 1, 0, 2, 3, 1,
        2, 3] 7)) :=
  word_source (SetOne.Runs.term0382 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0433`. -/
def note0433 : List (ℕ × List ℤ) := [(2742019228184811413768, [2])]
/-- What this source stands for. -/
theorem source0433 (d : ℝ) : factorOf d note0433 * labelValue d SetOne.Runs.run0433.r_4 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 1) (hostDots 1) d (bare 2 [0, 1, 0, 2, 3, 3,
        2, 1] 1)) :=
  word_source (SetOne.Runs.term0433 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0419`. -/
def note0419 : List (ℕ × List ℤ) := [(2742019228183737671944, [2])]
/-- What this source stands for. -/
theorem source0419 (d : ℝ) : factorOf d note0419 * labelValue d SetOne.Runs.run0419.r_4 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 1) (hostDots 1) d (bare 2 [0, 1, 0, 2, 3, 3,
        2, 1] 7)) :=
  word_source (SetOne.Runs.term0419 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0789`. -/
def note0789 : List (ℕ × List ℤ) := [(2742019228182666027272, [2])]
/-- What this source stands for. -/
theorem source0789 (d : ℝ) : factorOf d note0789 * labelValue d SetOne.Runs.run0789.r_4 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 1) (hostDots 1) d (bare 2 [1, 0, 0, 2, 3, 3,
        2, 1] 1)) :=
  word_source (SetOne.Runs.term0789 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0812`. -/
def note0812 : List (ℕ × List ℤ) := [(2742019228182666027272, [2])]
/-- What this source stands for. -/
theorem source0812 (d : ℝ) : factorOf d note0812 * labelValue d SetOne.Runs.run0812.r_4 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 1) (hostDots 1) d (bare 2 [1, 0, 0, 2, 3, 3,
        2, 1] 7)) :=
  word_source (SetOne.Runs.term0812 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0485`. -/
def note0485 : List (ℕ × List ℤ) := [(2742000650870710345992, [2])]
/-- What this source stands for. -/
theorem source0485 (d : ℝ) : factorOf d note0485 * labelValue d SetOne.Runs.run0485.r_4 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 1) (hostDots 1) d (bare 2 [3, 2, 1, 3, 2, 0,
        0, 1] 1)) :=
  word_source (SetOne.Runs.term0485 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0438`. -/
def note0438 : List (ℕ × List ℤ) := [(2742000650869636604168, [2])]
/-- What this source stands for. -/
theorem source0438 (d : ℝ) : factorOf d note0438 * labelValue d SetOne.Runs.run0438.r_4 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 1) (hostDots 1) d (bare 2 [3, 2, 1, 3, 2, 0,
        0, 1] 7)) :=
  word_source (SetOne.Runs.term0438 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0448`. -/
def note0448 : List (ℕ × List ℤ) := [(2742000650871781990664, [2])]
/-- What this source stands for. -/
theorem source0448 (d : ℝ) : factorOf d note0448 * labelValue d SetTwo.Runs.run0448.r_11 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 1) (hostDots 1) d (bare 2 [0, 1, 0, 2, 3, 1,
        2, 3] 2)) :=
  word_source (SetTwo.Runs.term0448 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0384`. -/
def note0384 : List (ℕ × List ℤ) := [(2742000650871781990664, [2])]
/-- What this source stands for. -/
theorem source0384 (d : ℝ) : factorOf d note0384 * labelValue d SetTwo.Runs.run0384.r_11 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 1) (hostDots 1) d (bare 2 [0, 1, 0, 2, 3, 1,
        2, 3] 6)) :=
  word_source (SetTwo.Runs.term0384 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0471`. -/
def note0471 : List (ℕ × List ℤ) := [(2742019228184811413768, [2])]
/-- What this source stands for. -/
theorem source0471 (d : ℝ) : factorOf d note0471 * labelValue d SetTwo.Runs.run0471.r_4 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 1) (hostDots 1) d (bare 2 [0, 1, 0, 2, 3, 3,
        2, 1] 2)) :=
  word_source (SetTwo.Runs.term0471 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0422`. -/
def note0422 : List (ℕ × List ℤ) := [(2742019228151525417224, [2])]
/-- What this source stands for. -/
theorem source0422 (d : ℝ) : factorOf d note0422 * labelValue d SetTwo.Runs.run0422.r_4 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 1) (hostDots 1) d (bare 2 [0, 1, 0, 2, 3, 3,
        2, 1] 6)) :=
  word_source (SetTwo.Runs.term0422 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0819`. -/
def note0819 : List (ℕ × List ℤ) := [(2742019228183739769096, [2])]
/-- What this source stands for. -/
theorem source0819 (d : ℝ) : factorOf d note0819 * labelValue d SetTwo.Runs.run0819.r_4 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 1) (hostDots 1) d (bare 2 [1, 0, 0, 2, 3, 3,
        2, 1] 2)) :=
  word_source (SetTwo.Runs.term0819 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0815`. -/
def note0815 : List (ℕ × List ℤ) := [(2742019228149380030728, [2])]
/-- What this source stands for. -/
theorem source0815 (d : ℝ) : factorOf d note0815 * labelValue d SetTwo.Runs.run0815.r_4 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 1) (hostDots 1) d (bare 2 [1, 0, 0, 2, 3, 3,
        2, 1] 6)) :=
  word_source (SetTwo.Runs.term0815 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0507`. -/
def note0507 : List (ℕ × List ℤ) := [(2742000650870710345992, [2])]
/-- What this source stands for. -/
theorem source0507 (d : ℝ) : factorOf d note0507 * labelValue d SetTwo.Runs.run0507.r_6 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 1) (hostDots 1) d (bare 2 [3, 2, 1, 3, 2, 0,
        0, 1] 2)) :=
  word_source (SetTwo.Runs.term0507 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0439`. -/
def note0439 : List (ℕ × List ℤ) := [(2742000650871784087816, [2])]
/-- What this source stands for. -/
theorem source0439 (d : ℝ) : factorOf d note0439 * labelValue d SetTwo.Runs.run0439.r_6 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 1) (hostDots 1) d (bare 2 [3, 2, 1, 3, 2, 0,
        0, 1] 6)) :=
  word_source (SetTwo.Runs.term0439 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0392`. -/
def note0392 : List (ℕ × List ℤ) := [(2742000650871781990664, [2])]
/-- What this source stands for. -/
theorem source0392 (d : ℝ) : factorOf d note0392 * labelValue d SetFour.Runs.run0392.r_16 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 1) (hostDots 1) d (bare 2 [0, 1, 0, 2, 3, 1,
        2, 3] 4)) :=
  word_source (SetFour.Runs.term0392 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0421`. -/
def note0421 : List (ℕ × List ℤ) := [(2742019228151525417224, [2])]
/-- What this source stands for. -/
theorem source0421 (d : ℝ) : factorOf d note0421 * labelValue d SetFour.Runs.run0421.r_4 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 1) (hostDots 1) d (bare 2 [0, 1, 0, 2, 3, 3,
        2, 1] 4)) :=
  word_source (SetFour.Runs.term0421 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0814`. -/
def note0814 : List (ℕ × List ℤ) := [(2742019228149380030728, [2])]
/-- What this source stands for. -/
theorem source0814 (d : ℝ) : factorOf d note0814 * labelValue d SetFour.Runs.run0814.r_4 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 1) (hostDots 1) d (bare 2 [1, 0, 0, 2, 3, 3,
        2, 1] 4)) :=
  word_source (SetFour.Runs.term0814 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0445`. -/
def note0445 : List (ℕ × List ℤ) := [(2742000650870710345992, [2])]
/-- What this source stands for. -/
theorem source0445 (d : ℝ) : factorOf d note0445 * labelValue d SetFour.Runs.run0445.r_6 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 1) (hostDots 1) d (bare 2 [3, 2, 1, 3, 2, 0,
        0, 1] 4)) :=
  word_source (SetFour.Runs.term0445 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0393`. -/
def note0393 : List (ℕ × List ℤ) := [(2742000650871781990664, [2])]
/-- What this source stands for. -/
theorem source0393 (d : ℝ) : factorOf d note0393 * labelValue d SetFive.Runs.run0393.r_17 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 1) (hostDots 1) d (bare 2 [0, 1, 0, 2, 3, 1,
        2, 3] 5)) :=
  word_source (SetFive.Runs.term0393 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0423`. -/
def note0423 : List (ℕ × List ℤ) := [(2742019228220244893960, [2])]
/-- What this source stands for. -/
theorem source0423 (d : ℝ) : factorOf d note0423 * labelValue d SetFive.Runs.run0423.r_6 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 1) (hostDots 1) d (bare 2 [0, 1, 0, 2, 3, 3,
        2, 1] 5)) :=
  word_source (SetFive.Runs.term0423 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0816`. -/
def note0816 : List (ℕ × List ℤ) := [(2742019228218099507464, [2])]
/-- What this source stands for. -/
theorem source0816 (d : ℝ) : factorOf d note0816 * labelValue d SetFive.Runs.run0816.r_4 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 1) (hostDots 1) d (bare 2 [1, 0, 0, 2, 3, 3,
        2, 1] 5)) :=
  word_source (SetFive.Runs.term0816 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0511`. -/
def note0511 : List (ℕ × List ℤ) := [(2742000650870710345992, [2])]
/-- What this source stands for. -/
theorem source0511 (d : ℝ) : factorOf d note0511 * labelValue d SetFive.Runs.run0511.r_6 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 1) (hostDots 1) d (bare 2 [3, 2, 1, 3, 2, 0,
        0, 1] 3)) :=
  word_source (SetFive.Runs.term0511 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The small products of the group with the long factor `.mass [1, 2, 3, 1, 2, 3] 0`. -/
label_list table205 "
28823037615236711:-4096,-7168,-3584,-512 28823037615302246:20480,27648,11776,1536
28823037615367781:-16384,-20480,-8192,-1024 28823037615367782:-40960,-36864,-8192"
/-- The test of the group. -/
theorem group205_ok : group205.ok small = true := by decide +kernel
/-- The list has the value of the small products. -/
theorem table205_value (d : ℝ) : HasValue d table205 group205.q (group205.rest (hostPhotons 1)
    (hostDots 1) d small) :=
  Group.merged_value (small_holds d) group205_ok (by decide +kernel)

/-- The shifts and factors of the line `123123`. -/
label_list note205_0 "
2742009948377608102152:-64,-112,-56,-8 2742009948377607053577:320,432,184,24
2742009948377606005002:-256,-320,-128,-16 2742009948377606005001:-640,-576,-128"
/-- What this source stands for. -/
theorem source205_0 (d : ℝ) : factorOf d note205_0 * labelValue d FactorRuns.run205_0.r_2 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group205.rest (hostPhotons 1) (hostDots 1) d small *
      lineLabels (hostPhotons 1) (hostDots 1) d group205.x FactorRuns.line205_0)) :=
  line_source_list (table205_value d) (FactorRuns.value205_0 d) (M := [0, 1, 1, 1, 0, 0, 1, 1, 1, 1,
      1, 0, 0, 0]) (by decide +kernel)
    (o := 1) (a := 64) (by decide) (by decide +kernel) (by norm_num [group205])

/-- The small products of the group with the long factor `.mass [1, 2, 3, 3, 2, 1] 0`. -/
label_list table206 "
28823037615236711:-4096,-7168,-3584,-512 28823037615302246:20480,27648,11776,1536
28823037615367781:-16384,-20480,-8192,-1024 28823037615367782:-40960,-36864,-8192"
/-- The test of the group. -/
theorem group206_ok : group206.ok small = true := by decide +kernel
/-- The list has the value of the small products. -/
theorem table206_value (d : ℝ) : HasValue d table206 group206.q (group206.rest (hostPhotons 1)
    (hostDots 1) d small) :=
  Group.merged_value (small_holds d) group206_ok (by decide +kernel)

/-- The shifts and factors of the line `123321`. -/
label_list note206_0 "
2742019237016406073608:-64,-112,-56,-8 2742019237016405025033:320,432,184,24
2742019237016403976458:-256,-320,-128,-16 2742019237016403976457:-640,-576,-128"
/-- What this source stands for. -/
theorem source206_0 (d : ℝ) : factorOf d note206_0 * labelValue d FactorRuns.run206_0.r_2 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group206.rest (hostPhotons 1) (hostDots 1) d small *
      lineLabels (hostPhotons 1) (hostDots 1) d group206.x FactorRuns.line206_0)) :=
  line_source_list (table206_value d) (FactorRuns.value206_0 d) (M := [0, 1, 1, 1, 0, 0, 2, 2, 1, 0,
      0, 0, 0, 0]) (by decide +kernel)
    (o := 1) (a := 64) (by decide) (by decide +kernel) (by norm_num [group206])

/-- The small products of the group with the long factor `.vertex false [1, 2, 3, 1, 2, 3] 1 0 0`.
    -/
label_list table208 "
28823037615171175:4096,5120,2048,256 28823037615236710:-8192,-10240,-4096,-512
28823037615236711:-6144,-5120,-1024 28823037615302245:4096,5120,2048,256
28823037615302246:10240,9216,2048"
/-- The test of the group. -/
theorem group208_ok : group208.ok small = true := by decide +kernel
/-- The list has the value of the small products. -/
theorem table208_value (d : ℝ) : HasValue d table208 group208.q (group208.rest (hostPhotons 1)
    (hostDots 1) d small) :=
  Group.merged_value (small_holds d) group208_ok (by decide +kernel)

/-- The shifts and factors of the line `1*23123`. -/
label_list note208_0 "
2742009948376535408904:64,80,32,4 2742009948376534360329:-128,-160,-64,-8
2742009948376534360328:-96,-80,-16 2742009948376533311754:64,80,32,4
2742009948376533311753:160,144,32"
/-- What this source stands for. -/
theorem source208_0 (d : ℝ) : factorOf d note208_0 * labelValue d FactorRuns.run208_0.r_2 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group208.rest (hostPhotons 1) (hostDots 1) d small *
      lineLabels (hostPhotons 1) (hostDots 1) d group208.x FactorRuns.line208_0)) :=
  line_source_list (table208_value d) (FactorRuns.value208_0 d) (M := [0, 1, 1, 1, 0, 0, 2, 1, 1, 1,
      1, 0, 0, 0]) (by decide +kernel)
    (o := 1) (a := 64) (by decide) (by decide +kernel) (by norm_num [group208])

/-- The small products of the group with the long factor `.vertex false [1, 2, 3, 1, 2, 3] 2 0 0`.
    -/
label_list table209 "
28823037615171175:4096,5120,2048,256 28823037615236710:-8192,-10240,-4096,-512
28823037615236711:-6144,-5120,-1024 28823037615302245:4096,5120,2048,256
28823037615302246:10240,9216,2048"
/-- The test of the group. -/
theorem group209_ok : group209.ok small = true := by decide +kernel
/-- The list has the value of the small products. -/
theorem table209_value (d : ℝ) : HasValue d table209 group209.q (group209.rest (hostPhotons 1)
    (hostDots 1) d small) :=
  Group.merged_value (small_holds d) group209_ok (by decide +kernel)

/-- The shifts and factors of the line `12*3123`. -/
label_list note209_0 "
2742009948343249412360:64,80,32,4 2742009948343248363785:-128,-160,-64,-8
2742009948343248363784:-96,-80,-16 2742009948343247315210:64,80,32,4
2742009948343247315209:160,144,32"
/-- What this source stands for. -/
theorem source209_0 (d : ℝ) : factorOf d note209_0 * labelValue d FactorRuns.run209_0.r_2 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group209.rest (hostPhotons 1) (hostDots 1) d small *
      lineLabels (hostPhotons 1) (hostDots 1) d group209.x FactorRuns.line209_0)) :=
  line_source_list (table209_value d) (FactorRuns.value209_0 d) (M := [0, 1, 1, 1, 0, 0, 1, 2, 1, 1,
      1, 0, 0, 0]) (by decide +kernel)
    (o := 1) (a := 64) (by decide) (by decide +kernel) (by norm_num [group209])

/-- The small products of the group with the long factor `.vertex false [1, 2, 3, 1, 2, 3] 3 0 0`.
    -/
label_list table210 "
28823037615171175:4096,5120,2048,256 28823037615236710:-8192,-10240,-4096,-512
28823037615236711:-6144,-5120,-1024 28823037615302245:4096,5120,2048,256
28823037615302246:10240,9216,2048"
/-- The test of the group. -/
theorem group210_ok : group210.ok small = true := by decide +kernel
/-- The list has the value of the small products. -/
theorem table210_value (d : ℝ) : HasValue d table210 group210.q (group210.rest (hostPhotons 1)
    (hostDots 1) d small) :=
  Group.merged_value (small_holds d) group210_ok (by decide +kernel)

/-- The shifts and factors of the line `123*123`. -/
label_list note210_0 "
2742009939581516128520:64,80,32,4 2742009939581515079945:-128,-160,-64,-8
2742009939581515079944:-96,-80,-16 2742009939581514031370:64,80,32,4
2742009939581514031369:160,144,32"
/-- What this source stands for. -/
theorem source210_0 (d : ℝ) : factorOf d note210_0 * labelValue d FactorRuns.run210_0.r_2 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group210.rest (hostPhotons 1) (hostDots 1) d small *
      lineLabels (hostPhotons 1) (hostDots 1) d group210.x FactorRuns.line210_0)) :=
  line_source_list (table210_value d) (FactorRuns.value210_0 d) (M := [0, 1, 1, 1, 0, 0, 1, 1, 2, 1,
      1, 0, 0, 0]) (by decide +kernel)
    (o := 1) (a := 64) (by decide) (by decide +kernel) (by norm_num [group210])

/-- The small products of the group with the long factor `.vertex false [1, 2, 3, 1, 2, 3] 4 0 0`.
    -/
label_list table211 "
28823037615171175:4096,5120,2048,256 28823037615236710:-8192,-10240,-4096,-512
28823037615236711:-6144,-5120,-1024 28823037615302245:4096,5120,2048,256
28823037615302246:10240,9216,2048"
/-- The test of the group. -/
theorem group211_ok : group211.ok small = true := by decide +kernel
/-- The list has the value of the small products. -/
theorem table211_value (d : ℝ) : HasValue d table211 group211.q (group211.rest (hostPhotons 1)
    (hostDots 1) d small) :=
  Group.merged_value (small_holds d) group211_ok (by decide +kernel)

/-- The shifts and factors of the line `1231*23`. -/
label_list note211_0 "
2742009666902632440072:64,80,32,4 2742009666902631391497:-128,-160,-64,-8
2742009666902631391496:-96,-80,-16 2742009666902630342922:64,80,32,4
2742009666902630342921:160,144,32"
/-- What this source stands for. -/
theorem source211_0 (d : ℝ) : factorOf d note211_0 * labelValue d FactorRuns.run211_0.r_2 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group211.rest (hostPhotons 1) (hostDots 1) d small *
      lineLabels (hostPhotons 1) (hostDots 1) d group211.x FactorRuns.line211_0)) :=
  line_source_list (table211_value d) (FactorRuns.value211_0 d) (M := [0, 1, 1, 1, 0, 0, 1, 1, 1, 2,
      1, 0, 0, 0]) (by decide +kernel)
    (o := 1) (a := 64) (by decide) (by decide +kernel) (by norm_num [group211])

/-- The small products of the group with the long factor `.vertex false [1, 2, 3, 1, 2, 3] 5 0 0`.
    -/
label_list table212 "
28823037615171175:4096,5120,2048,256 28823037615236710:-8192,-10240,-4096,-512
28823037615236711:-6144,-5120,-1024 28823037615302245:4096,5120,2048,256
28823037615302246:10240,9216,2048"
/-- The test of the group. -/
theorem group212_ok : group212.ok small = true := by decide +kernel
/-- The list has the value of the small products. -/
theorem table212_value (d : ℝ) : HasValue d table212 group212.q (group212.rest (hostPhotons 1)
    (hostDots 1) d small) :=
  Group.merged_value (small_holds d) group212_ok (by decide +kernel)

/-- The shifts and factors of the line `12312*3`. -/
label_list note212_0 "
2742000941178354409736:64,80,32,4 2742000941178353361161:-128,-160,-64,-8
2742000941178353361160:-96,-80,-16 2742000941178352312586:64,80,32,4
2742000941178352312585:160,144,32"
/-- What this source stands for. -/
theorem source212_0 (d : ℝ) : factorOf d note212_0 * labelValue d FactorRuns.run212_0.r_2 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group212.rest (hostPhotons 1) (hostDots 1) d small *
      lineLabels (hostPhotons 1) (hostDots 1) d group212.x FactorRuns.line212_0)) :=
  line_source_list (table212_value d) (FactorRuns.value212_0 d) (M := [0, 1, 1, 1, 0, 0, 1, 1, 1, 1,
      2, 0, 0, 0]) (by decide +kernel)
    (o := 1) (a := 64) (by decide) (by decide +kernel) (by norm_num [group212])

/-- The small products of the group with the long factor `.vertex false [1, 2, 3, 3, 2, 1] 1 0 0`.
    -/
label_list table213 "
28823037615171175:4096,5120,2048,256 28823037615236710:-8192,-10240,-4096,-512
28823037615236711:-6144,-5120,-1024 28823037615302245:4096,5120,2048,256
28823037615302246:10240,9216,2048"
/-- The test of the group. -/
theorem group213_ok : group213.ok small = true := by decide +kernel
/-- The list has the value of the small products. -/
theorem table213_value (d : ℝ) : HasValue d table213 group213.q (group213.rest (hostPhotons 1)
    (hostDots 1) d small) :=
  Group.merged_value (small_holds d) group213_ok (by decide +kernel)

/-- The shifts and factors of the line `1*23321`. -/
label_list note213_0 "
2742019237015333380360:64,80,32,4 2742019237015332331785:-128,-160,-64,-8
2742019237015332331784:-96,-80,-16 2742019237015331283210:64,80,32,4
2742019237015331283209:160,144,32"
/-- What this source stands for. -/
theorem source213_0 (d : ℝ) : factorOf d note213_0 * labelValue d FactorRuns.run213_0.r_2 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group213.rest (hostPhotons 1) (hostDots 1) d small *
      lineLabels (hostPhotons 1) (hostDots 1) d group213.x FactorRuns.line213_0)) :=
  line_source_list (table213_value d) (FactorRuns.value213_0 d) (M := [0, 1, 1, 1, 0, 0, 3, 2, 1, 0,
      0, 0, 0, 0]) (by decide +kernel)
    (o := 1) (a := 64) (by decide) (by decide +kernel) (by norm_num [group213])

/-- The small products of the group with the long factor `.vertex false [1, 2, 3, 3, 2, 1] 2 0 0`.
    -/
label_list table214 "
28823037615171175:4096,5120,2048,256 28823037615236710:-8192,-10240,-4096,-512
28823037615236711:-6144,-5120,-1024 28823037615302245:4096,5120,2048,256
28823037615302246:10240,9216,2048"
/-- The test of the group. -/
theorem group214_ok : group214.ok small = true := by decide +kernel
/-- The list has the value of the small products. -/
theorem table214_value (d : ℝ) : HasValue d table214 group214.q (group214.rest (hostPhotons 1)
    (hostDots 1) d small) :=
  Group.merged_value (small_holds d) group214_ok (by decide +kernel)

/-- The shifts and factors of the line `12*3321`. -/
label_list note214_0 "
2742019236982047383816:64,80,32,4 2742019236982046335241:-128,-160,-64,-8
2742019236982046335240:-96,-80,-16 2742019236982045286666:64,80,32,4
2742019236982045286665:160,144,32"
/-- What this source stands for. -/
theorem source214_0 (d : ℝ) : factorOf d note214_0 * labelValue d FactorRuns.run214_0.r_2 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group214.rest (hostPhotons 1) (hostDots 1) d small *
      lineLabels (hostPhotons 1) (hostDots 1) d group214.x FactorRuns.line214_0)) :=
  line_source_list (table214_value d) (FactorRuns.value214_0 d) (M := [0, 1, 1, 1, 0, 0, 2, 3, 1, 0,
      0, 0, 0, 0]) (by decide +kernel)
    (o := 1) (a := 64) (by decide) (by decide +kernel) (by norm_num [group214])

/-- The small products of the group with the long factor `.vertex false [1, 2, 3, 3, 2, 1] 3 0 0`.
    -/
label_list table215 "
28823037615171175:4096,5120,2048,256 28823037615236710:-8192,-10240,-4096,-512
28823037615236711:-6144,-5120,-1024 28823037615302245:4096,5120,2048,256
28823037615302246:10240,9216,2048"
/-- The test of the group. -/
theorem group215_ok : group215.ok small = true := by decide +kernel
/-- The list has the value of the small products. -/
theorem table215_value (d : ℝ) : HasValue d table215 group215.q (group215.rest (hostPhotons 1)
    (hostDots 1) d small) :=
  Group.merged_value (small_holds d) group215_ok (by decide +kernel)

/-- The shifts and factors of the line `123*321`. -/
label_list note215_0 "
2742019228220314099976:64,80,32,4 2742019228220313051401:-128,-160,-64,-8
2742019228220313051400:-96,-80,-16 2742019228220312002826:64,80,32,4
2742019228220312002825:160,144,32"
/-- What this source stands for. -/
theorem source215_0 (d : ℝ) : factorOf d note215_0 * labelValue d FactorRuns.run215_0.r_2 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group215.rest (hostPhotons 1) (hostDots 1) d small *
      lineLabels (hostPhotons 1) (hostDots 1) d group215.x FactorRuns.line215_0)) :=
  line_source_list (table215_value d) (FactorRuns.value215_0 d) (M := [0, 1, 1, 1, 0, 0, 2, 2, 2, 0,
      0, 0, 0, 0]) (by decide +kernel)
    (o := 1) (a := 64) (by decide) (by decide +kernel) (by norm_num [group215])

/-- The small products of the group with the long factor `.vertex false [1, 2, 3, 3, 2, 1] 4 0 0`.
    -/
label_list table216 "
28823037615171175:4096,5120,2048,256 28823037615236710:-8192,-10240,-4096,-512
28823037615236711:-6144,-5120,-1024 28823037615302245:4096,5120,2048,256
28823037615302246:10240,9216,2048"
/-- The test of the group. -/
theorem group216_ok : group216.ok small = true := by decide +kernel
/-- The list has the value of the small products. -/
theorem table216_value (d : ℝ) : HasValue d table216 group216.q (group216.rest (hostPhotons 1)
    (hostDots 1) d small) :=
  Group.merged_value (small_holds d) group216_ok (by decide +kernel)

/-- The shifts and factors of the line `1233*21`. -/
label_list note216_0 "
2742019236982047383816:64,80,32,4 2742019236982046335241:-128,-160,-64,-8
2742019236982046335240:-96,-80,-16 2742019236982045286666:64,80,32,4
2742019236982045286665:160,144,32"
/-- What this source stands for. -/
theorem source216_0 (d : ℝ) : factorOf d note216_0 * labelValue d FactorRuns.run216_0.r_2 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group216.rest (hostPhotons 1) (hostDots 1) d small *
      lineLabels (hostPhotons 1) (hostDots 1) d group216.x FactorRuns.line216_0)) :=
  line_source_list (table216_value d) (FactorRuns.value216_0 d) (M := [0, 1, 1, 1, 0, 0, 2, 3, 1, 0,
      0, 0, 0, 0]) (by decide +kernel)
    (o := 1) (a := 64) (by decide) (by decide +kernel) (by norm_num [group216])

/-- The small products of the group with the long factor `.vertex false [1, 2, 3, 3, 2, 1] 5 0 0`.
    -/
label_list table217 "
28823037615171175:4096,5120,2048,256 28823037615236710:-8192,-10240,-4096,-512
28823037615236711:-6144,-5120,-1024 28823037615302245:4096,5120,2048,256
28823037615302246:10240,9216,2048"
/-- The test of the group. -/
theorem group217_ok : group217.ok small = true := by decide +kernel
/-- The list has the value of the small products. -/
theorem table217_value (d : ℝ) : HasValue d table217 group217.q (group217.rest (hostPhotons 1)
    (hostDots 1) d small) :=
  Group.merged_value (small_holds d) group217_ok (by decide +kernel)

/-- The shifts and factors of the line `12332*1`. -/
label_list note217_0 "
2742019237015333380360:64,80,32,4 2742019237015332331785:-128,-160,-64,-8
2742019237015332331784:-96,-80,-16 2742019237015331283210:64,80,32,4
2742019237015331283209:160,144,32"
/-- What this source stands for. -/
theorem source217_0 (d : ℝ) : factorOf d note217_0 * labelValue d FactorRuns.run217_0.r_2 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group217.rest (hostPhotons 1) (hostDots 1) d small *
      lineLabels (hostPhotons 1) (hostDots 1) d group217.x FactorRuns.line217_0)) :=
  line_source_list (table217_value d) (FactorRuns.value217_0 d) (M := [0, 1, 1, 1, 0, 0, 3, 2, 1, 0,
      0, 0, 0, 0]) (by decide +kernel)
    (o := 1) (a := 64) (by decide) (by decide +kernel) (by norm_num [group217])

/-- The small products of the group with the long factor `.vertex true [1, 2, 3, 1, 2, 3] 1 0 0`. -/
label_list table221 "
28823037615171175:-64,-32 28823037615236710:128,64 28823037615236711:-128
28823037615302245:-64,-32 28823037615302246:0,-64 28823037615302247:256"
/-- The test of the group. -/
theorem group221_ok : group221.ok small = true := by decide +kernel
/-- The list has the value of the small products. -/
theorem table221_value (d : ℝ) : HasValue d table221 group221.q (group221.rest (hostPhotons 1)
    (hostDots 1) d small) :=
  Group.merged_value (small_holds d) group221_ok (by decide +kernel)

/-- The shifts and factors of the line `1*23123`. -/
label_list note221_0 "
2742000650871851196680:-128,-64 2742000650871850148105:256,128 2742000650871850148104:-256
2742000650871849099530:-128,-64 2742000650871849099529:0,-128 2742000650871849099528:512"
/-- What this source stands for. -/
theorem source221_0 (d : ℝ) : factorOf d note221_0 * labelValue d long221_0.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group221.rest (hostPhotons 1) (hostDots 1) d small *
      lineLabels (hostPhotons 1) (hostDots 1) d group221.x FactorRuns.line221_0)) :=
  line_source_list (table221_value d) (long221_0.value d) (M := [0, 1, 1, 1, 0, 0, 2, 2, 2, 2, 2, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group221])

/-- The small products of the group with the long factor `.vertex true [1, 2, 3, 1, 2, 3] 1 0 1`. -/
label_list table222 "
28823037615171175:-64,-32 28823037615236710:64,32 28823037615236711:-128"
/-- The test of the group. -/
theorem group222_ok : group222.ok small = true := by decide +kernel
/-- The list has the value of the small products. -/
theorem table222_value (d : ℝ) : HasValue d table222 group222.q (group222.rest (hostPhotons 1)
    (hostDots 1) d small) :=
  Group.merged_value (small_holds d) group222_ok (by decide +kernel)

/-- The shifts and factors of the line `1*2312o3`. -/
label_list note222_0 "
2741991643672596455688:-128,-64 2741991643672595407113:128,64 2741991643672595407112:-256"
/-- What this source stands for. -/
theorem source222_0 (d : ℝ) : factorOf d note222_0 * labelValue d long222_0.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group222.rest (hostPhotons 1) (hostDots 1) d small *
      lineLabels (hostPhotons 1) (hostDots 1) d group222.x FactorRuns.line222_0)) :=
  line_source_list (table222_value d) (long222_0.value d) (M := [0, 1, 1, 1, 0, 0, 2, 2, 2, 2, 3, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group222])

/-- The shifts and factors of the line `1*231o23`. -/
label_list note222_1 "
2742000369396874486024:-256,-128 2742000369396873437449:256,128 2742000369396873437448:-512"
/-- What this source stands for. -/
theorem source222_1 (d : ℝ) : factorOf d note222_1 * labelValue d long222_1.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group222.rest (hostPhotons 1) (hostDots 1) d small *
      lineLabels (hostPhotons 1) (hostDots 1) d group222.x FactorRuns.line222_1)) :=
  line_source_list (table222_value d) (long222_1.value d) (M := [0, 1, 1, 1, 0, 0, 2, 2, 2, 3, 2, 0,
      0, 0]) (by decide +kernel)
    (o := 4) (a := 1) (by decide) (by decide +kernel) (by norm_num [group222])

/-- The shifts and factors of the line `1*23o123`. -/
label_list note222_2 "
2742000642075758174472:-128,-64 2742000642075757125897:128,64 2742000642075757125896:-256"
/-- What this source stands for. -/
theorem source222_2 (d : ℝ) : factorOf d note222_2 * labelValue d long222_2.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group222.rest (hostPhotons 1) (hostDots 1) d small *
      lineLabels (hostPhotons 1) (hostDots 1) d group222.x FactorRuns.line222_2)) :=
  line_source_list (table222_value d) (long222_2.value d) (M := [0, 1, 1, 1, 0, 0, 2, 2, 3, 2, 2, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group222])

/-- The shifts and factors of the line `1*2o3123`. -/
label_list note222_3 "
2742000650837491458312:-128,-64 2742000650837490409737:128,64 2742000650837490409736:-256"
/-- What this source stands for. -/
theorem source222_3 (d : ℝ) : factorOf d note222_3 * labelValue d long222_3.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group222.rest (hostPhotons 1) (hostDots 1) d small *
      lineLabels (hostPhotons 1) (hostDots 1) d group222.x FactorRuns.line222_3)) :=
  line_source_list (table222_value d) (long222_3.value d) (M := [0, 1, 1, 1, 0, 0, 2, 3, 2, 2, 2, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group222])

/-- The shifts and factors of the line `1*o23123`. -/
label_list note222_4 "
2742000650869703713032:-128,-64 2742000650869702664457:128,64 2742000650869702664456:-256"
/-- What this source stands for. -/
theorem source222_4 (d : ℝ) : factorOf d note222_4 * labelValue d long222_4.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group222.rest (hostPhotons 1) (hostDots 1) d small *
      lineLabels (hostPhotons 1) (hostDots 1) d group222.x FactorRuns.line222_4)) :=
  line_source_list (table222_value d) (long222_4.value d) (M := [0, 1, 1, 1, 0, 0, 4, 2, 2, 2, 2, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group222])

/-- The small products of the group with the long factor `.vertex true [1, 2, 3, 1, 2, 3] 2 0 0`. -/
label_list table224 "
28823037615171175:-64,-32 28823037615236710:128,64 28823037615236711:-128
28823037615302245:-64,-32 28823037615302246:0,-64 28823037615302247:256"
/-- The test of the group. -/
theorem group224_ok : group224.ok small = true := by decide +kernel
/-- The list has the value of the small products. -/
theorem table224_value (d : ℝ) : HasValue d table224 group224.q (group224.rest (hostPhotons 1)
    (hostDots 1) d small) :=
  Group.merged_value (small_holds d) group224_ok (by decide +kernel)

/-- The shifts and factors of the line `12*3123`. -/
label_list note224_0 "
2742000650871851196680:-128,-64 2742000650871850148105:256,128 2742000650871850148104:-256
2742000650871849099530:-128,-64 2742000650871849099529:0,-128 2742000650871849099528:512"
/-- What this source stands for. -/
theorem source224_0 (d : ℝ) : factorOf d note224_0 * labelValue d long224_0.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group224.rest (hostPhotons 1) (hostDots 1) d small *
      lineLabels (hostPhotons 1) (hostDots 1) d group224.x FactorRuns.line224_0)) :=
  line_source_list (table224_value d) (long224_0.value d) (M := [0, 1, 1, 1, 0, 0, 2, 2, 2, 2, 2, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group224])

/-- The small products of the group with the long factor `.vertex true [1, 2, 3, 1, 2, 3] 2 0 1`. -/
label_list table225 "
28823037615171175:-64,-32 28823037615236710:64,32 28823037615236711:-128"
/-- The test of the group. -/
theorem group225_ok : group225.ok small = true := by decide +kernel
/-- The list has the value of the small products. -/
theorem table225_value (d : ℝ) : HasValue d table225 group225.q (group225.rest (hostPhotons 1)
    (hostDots 1) d small) :=
  Group.merged_value (small_holds d) group225_ok (by decide +kernel)

/-- The shifts and factors of the line `12*312o3`. -/
label_list note225_0 "
2741991643672596455688:-256,-128 2741991643672595407113:256,128 2741991643672595407112:-512"
/-- What this source stands for. -/
theorem source225_0 (d : ℝ) : factorOf d note225_0 * labelValue d long225_0.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group225.rest (hostPhotons 1) (hostDots 1) d small *
      lineLabels (hostPhotons 1) (hostDots 1) d group225.x FactorRuns.line225_0)) :=
  line_source_list (table225_value d) (long225_0.value d) (M := [0, 1, 1, 1, 0, 0, 2, 2, 2, 2, 3, 0,
      0, 0]) (by decide +kernel)
    (o := 4) (a := 1) (by decide) (by decide +kernel) (by norm_num [group225])

/-- The shifts and factors of the line `12*31o23`. -/
label_list note225_1 "
2742000369396874486024:-128,-64 2742000369396873437449:128,64 2742000369396873437448:-256"
/-- What this source stands for. -/
theorem source225_1 (d : ℝ) : factorOf d note225_1 * labelValue d long225_1.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group225.rest (hostPhotons 1) (hostDots 1) d small *
      lineLabels (hostPhotons 1) (hostDots 1) d group225.x FactorRuns.line225_1)) :=
  line_source_list (table225_value d) (long225_1.value d) (M := [0, 1, 1, 1, 0, 0, 2, 2, 2, 3, 2, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group225])

/-- The shifts and factors of the line `12*3o123`. -/
label_list note225_2 "
2742000642075758174472:-128,-64 2742000642075757125897:128,64 2742000642075757125896:-256"
/-- What this source stands for. -/
theorem source225_2 (d : ℝ) : factorOf d note225_2 * labelValue d long225_2.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group225.rest (hostPhotons 1) (hostDots 1) d small *
      lineLabels (hostPhotons 1) (hostDots 1) d group225.x FactorRuns.line225_2)) :=
  line_source_list (table225_value d) (long225_2.value d) (M := [0, 1, 1, 1, 0, 0, 2, 2, 3, 2, 2, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group225])

/-- The shifts and factors of the line `12*o3123`. -/
label_list note225_3 "
2742000650803131719944:-128,-64 2742000650803130671369:128,64 2742000650803130671368:-256"
/-- What this source stands for. -/
theorem source225_3 (d : ℝ) : factorOf d note225_3 * labelValue d long225_3.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group225.rest (hostPhotons 1) (hostDots 1) d small *
      lineLabels (hostPhotons 1) (hostDots 1) d group225.x FactorRuns.line225_3)) :=
  line_source_list (table225_value d) (long225_3.value d) (M := [0, 1, 1, 1, 0, 0, 2, 4, 2, 2, 2, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group225])

/-- The small products of the group with the long factor `.vertex true [1, 2, 3, 1, 2, 3] 2 1 0`. -/
label_list table226 "
28823037615171175:-64,-32 28823037615236710:64,32 28823037615236711:-128"
/-- The test of the group. -/
theorem group226_ok : group226.ok small = true := by decide +kernel
/-- The list has the value of the small products. -/
theorem table226_value (d : ℝ) : HasValue d table226 group226.q (group226.rest (hostPhotons 1)
    (hostDots 1) d small) :=
  Group.merged_value (small_holds d) group226_ok (by decide +kernel)

/-- The shifts and factors of the line `12o*3123`. -/
label_list note226_0 "
2742000650803131719944:-128,-64 2742000650803130671369:128,64 2742000650803130671368:-256"
/-- What this source stands for. -/
theorem source226_0 (d : ℝ) : factorOf d note226_0 * labelValue d long226_0.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group226.rest (hostPhotons 1) (hostDots 1) d small *
      lineLabels (hostPhotons 1) (hostDots 1) d group226.x FactorRuns.line226_0)) :=
  line_source_list (table226_value d) (long226_0.value d) (M := [0, 1, 1, 1, 0, 0, 2, 4, 2, 2, 2, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group226])

/-- The shifts and factors of the line `1o2*3123`. -/
label_list note226_1 "
2742000650870777454856:-128,-64 2742000650870776406281:128,64 2742000650870776406280:-256"
/-- What this source stands for. -/
theorem source226_1 (d : ℝ) : factorOf d note226_1 * labelValue d long226_1.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group226.rest (hostPhotons 1) (hostDots 1) d small *
      lineLabels (hostPhotons 1) (hostDots 1) d group226.x FactorRuns.line226_1)) :=
  line_source_list (table226_value d) (long226_1.value d) (M := [0, 1, 1, 1, 0, 0, 3, 2, 2, 2, 2, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group226])

/-- The small products of the group with the long factor `.vertex true [1, 2, 3, 1, 2, 3] 3 0 0`. -/
label_list table227 "
28823037615171175:-64,-32 28823037615236710:128,64 28823037615236711:-128
28823037615302245:-64,-32 28823037615302246:0,-64 28823037615302247:256"
/-- The test of the group. -/
theorem group227_ok : group227.ok small = true := by decide +kernel
/-- The list has the value of the small products. -/
theorem table227_value (d : ℝ) : HasValue d table227 group227.q (group227.rest (hostPhotons 1)
    (hostDots 1) d small) :=
  Group.merged_value (small_holds d) group227_ok (by decide +kernel)

/-- The shifts and factors of the line `123*123`. -/
label_list note227_0 "
2742000650871851196680:-128,-64 2742000650871850148105:256,128 2742000650871850148104:-256
2742000650871849099530:-128,-64 2742000650871849099529:0,-128 2742000650871849099528:512"
/-- What this source stands for. -/
theorem source227_0 (d : ℝ) : factorOf d note227_0 * labelValue d long227_0.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group227.rest (hostPhotons 1) (hostDots 1) d small *
      lineLabels (hostPhotons 1) (hostDots 1) d group227.x FactorRuns.line227_0)) :=
  line_source_list (table227_value d) (long227_0.value d) (M := [0, 1, 1, 1, 0, 0, 2, 2, 2, 2, 2, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group227])

/-- The small products of the group with the long factor `.vertex true [1, 2, 3, 1, 2, 3] 3 0 1`. -/
label_list table228 "
28823037615171175:-64,-32 28823037615236710:64,32 28823037615236711:-128"
/-- The test of the group. -/
theorem group228_ok : group228.ok small = true := by decide +kernel
/-- The list has the value of the small products. -/
theorem table228_value (d : ℝ) : HasValue d table228 group228.q (group228.rest (hostPhotons 1)
    (hostDots 1) d small) :=
  Group.merged_value (small_holds d) group228_ok (by decide +kernel)

/-- The shifts and factors of the line `123*12o3`. -/
label_list note228_0 "
2741991643672596455688:-128,-64 2741991643672595407113:128,64 2741991643672595407112:-256"
/-- What this source stands for. -/
theorem source228_0 (d : ℝ) : factorOf d note228_0 * labelValue d long228_0.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group228.rest (hostPhotons 1) (hostDots 1) d small *
      lineLabels (hostPhotons 1) (hostDots 1) d group228.x FactorRuns.line228_0)) :=
  line_source_list (table228_value d) (long228_0.value d) (M := [0, 1, 1, 1, 0, 0, 2, 2, 2, 2, 3, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group228])

/-- The shifts and factors of the line `123*1o23`. -/
label_list note228_1 "
2742000369396874486024:-128,-64 2742000369396873437449:128,64 2742000369396873437448:-256"
/-- What this source stands for. -/
theorem source228_1 (d : ℝ) : factorOf d note228_1 * labelValue d long228_1.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group228.rest (hostPhotons 1) (hostDots 1) d small *
      lineLabels (hostPhotons 1) (hostDots 1) d group228.x FactorRuns.line228_1)) :=
  line_source_list (table228_value d) (long228_1.value d) (M := [0, 1, 1, 1, 0, 0, 2, 2, 2, 3, 2, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group228])

/-- The shifts and factors of the line `123*o123`. -/
label_list note228_2 "
2742000633279665152264:-128,-64 2742000633279664103689:128,64 2742000633279664103688:-256"
/-- What this source stands for. -/
theorem source228_2 (d : ℝ) : factorOf d note228_2 * labelValue d long228_2.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group228.rest (hostPhotons 1) (hostDots 1) d small *
      lineLabels (hostPhotons 1) (hostDots 1) d group228.x FactorRuns.line228_2)) :=
  line_source_list (table228_value d) (long228_2.value d) (M := [0, 1, 1, 1, 0, 0, 2, 2, 4, 2, 2, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group228])

/-- The small products of the group with the long factor `.vertex true [1, 2, 3, 1, 2, 3] 3 1 0`. -/
label_list table229 "
28823037615171175:-64,-32 28823037615236710:64,32 28823037615236711:-128"
/-- The test of the group. -/
theorem group229_ok : group229.ok small = true := by decide +kernel
/-- The list has the value of the small products. -/
theorem table229_value (d : ℝ) : HasValue d table229 group229.q (group229.rest (hostPhotons 1)
    (hostDots 1) d small) :=
  Group.merged_value (small_holds d) group229_ok (by decide +kernel)

/-- The shifts and factors of the line `123o*123`. -/
label_list note229_0 "
2742000633279665152264:-128,-64 2742000633279664103689:128,64 2742000633279664103688:-256"
/-- What this source stands for. -/
theorem source229_0 (d : ℝ) : factorOf d note229_0 * labelValue d long229_0.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group229.rest (hostPhotons 1) (hostDots 1) d small *
      lineLabels (hostPhotons 1) (hostDots 1) d group229.x FactorRuns.line229_0)) :=
  line_source_list (table229_value d) (long229_0.value d) (M := [0, 1, 1, 1, 0, 0, 2, 2, 4, 2, 2, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group229])

/-- The shifts and factors of the line `12o3*123`. -/
label_list note229_1 "
2742000650837491458312:-128,-64 2742000650837490409737:128,64 2742000650837490409736:-256"
/-- What this source stands for. -/
theorem source229_1 (d : ℝ) : factorOf d note229_1 * labelValue d long229_1.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group229.rest (hostPhotons 1) (hostDots 1) d small *
      lineLabels (hostPhotons 1) (hostDots 1) d group229.x FactorRuns.line229_1)) :=
  line_source_list (table229_value d) (long229_1.value d) (M := [0, 1, 1, 1, 0, 0, 2, 3, 2, 2, 2, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group229])

/-- The shifts and factors of the line `1o23*123`. -/
label_list note229_2 "
2742000650870777454856:-128,-64 2742000650870776406281:128,64 2742000650870776406280:-256"
/-- What this source stands for. -/
theorem source229_2 (d : ℝ) : factorOf d note229_2 * labelValue d long229_2.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group229.rest (hostPhotons 1) (hostDots 1) d small *
      lineLabels (hostPhotons 1) (hostDots 1) d group229.x FactorRuns.line229_2)) :=
  line_source_list (table229_value d) (long229_2.value d) (M := [0, 1, 1, 1, 0, 0, 3, 2, 2, 2, 2, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group229])

/-- The small products of the group with the long factor `.vertex true [1, 2, 3, 1, 2, 3] 4 0 0`. -/
label_list table230 "
28823037615171175:-64,-32 28823037615236710:128,64 28823037615236711:-128
28823037615302245:-64,-32 28823037615302246:0,-64 28823037615302247:256"
/-- The test of the group. -/
theorem group230_ok : group230.ok small = true := by decide +kernel
/-- The list has the value of the small products. -/
theorem table230_value (d : ℝ) : HasValue d table230 group230.q (group230.rest (hostPhotons 1)
    (hostDots 1) d small) :=
  Group.merged_value (small_holds d) group230_ok (by decide +kernel)

/-- The shifts and factors of the line `1231*23`. -/
label_list note230_0 "
2742000650871851196680:-128,-64 2742000650871850148105:256,128 2742000650871850148104:-256
2742000650871849099530:-128,-64 2742000650871849099529:0,-128 2742000650871849099528:512"
/-- What this source stands for. -/
theorem source230_0 (d : ℝ) : factorOf d note230_0 * labelValue d long230_0.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group230.rest (hostPhotons 1) (hostDots 1) d small *
      lineLabels (hostPhotons 1) (hostDots 1) d group230.x FactorRuns.line230_0)) :=
  line_source_list (table230_value d) (long230_0.value d) (M := [0, 1, 1, 1, 0, 0, 2, 2, 2, 2, 2, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group230])

/-- The small products of the group with the long factor `.vertex true [1, 2, 3, 1, 2, 3] 4 0 1`. -/
label_list table231 "
28823037615171175:-64,-32 28823037615236710:64,32 28823037615236711:-128"
/-- The test of the group. -/
theorem group231_ok : group231.ok small = true := by decide +kernel
/-- The list has the value of the small products. -/
theorem table231_value (d : ℝ) : HasValue d table231 group231.q (group231.rest (hostPhotons 1)
    (hostDots 1) d small) :=
  Group.merged_value (small_holds d) group231_ok (by decide +kernel)

/-- The shifts and factors of the line `1231*2o3`. -/
label_list note231_0 "
2741991643672596455688:-128,-64 2741991643672595407113:128,64 2741991643672595407112:-256"
/-- What this source stands for. -/
theorem source231_0 (d : ℝ) : factorOf d note231_0 * labelValue d long231_0.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group231.rest (hostPhotons 1) (hostDots 1) d small *
      lineLabels (hostPhotons 1) (hostDots 1) d group231.x FactorRuns.line231_0)) :=
  line_source_list (table231_value d) (long231_0.value d) (M := [0, 1, 1, 1, 0, 0, 2, 2, 2, 2, 3, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group231])

/-- The shifts and factors of the line `1231*o23`. -/
label_list note231_1 "
2742000087921897775368:-128,-64 2742000087921896726793:128,64 2742000087921896726792:-256"
/-- What this source stands for. -/
theorem source231_1 (d : ℝ) : factorOf d note231_1 * labelValue d long231_1.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group231.rest (hostPhotons 1) (hostDots 1) d small *
      lineLabels (hostPhotons 1) (hostDots 1) d group231.x FactorRuns.line231_1)) :=
  line_source_list (table231_value d) (long231_1.value d) (M := [0, 1, 1, 1, 0, 0, 2, 2, 2, 4, 2, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group231])

/-- The small products of the group with the long factor `.vertex true [1, 2, 3, 1, 2, 3] 4 1 0`. -/
label_list table232 "
28823037615171175:-64,-32 28823037615236710:64,32 28823037615236711:-128"
/-- The test of the group. -/
theorem group232_ok : group232.ok small = true := by decide +kernel
/-- The list has the value of the small products. -/
theorem table232_value (d : ℝ) : HasValue d table232 group232.q (group232.rest (hostPhotons 1)
    (hostDots 1) d small) :=
  Group.merged_value (small_holds d) group232_ok (by decide +kernel)

/-- The shifts and factors of the line `1231o*23`. -/
label_list note232_0 "
2742000087921897775368:-128,-64 2742000087921896726793:128,64 2742000087921896726792:-256"
/-- What this source stands for. -/
theorem source232_0 (d : ℝ) : factorOf d note232_0 * labelValue d long232_0.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group232.rest (hostPhotons 1) (hostDots 1) d small *
      lineLabels (hostPhotons 1) (hostDots 1) d group232.x FactorRuns.line232_0)) :=
  line_source_list (table232_value d) (long232_0.value d) (M := [0, 1, 1, 1, 0, 0, 2, 2, 2, 4, 2, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group232])

/-- The shifts and factors of the line `123o1*23`. -/
label_list note232_1 "
2742000642075758174472:-128,-64 2742000642075757125897:128,64 2742000642075757125896:-256"
/-- What this source stands for. -/
theorem source232_1 (d : ℝ) : factorOf d note232_1 * labelValue d long232_1.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group232.rest (hostPhotons 1) (hostDots 1) d small *
      lineLabels (hostPhotons 1) (hostDots 1) d group232.x FactorRuns.line232_1)) :=
  line_source_list (table232_value d) (long232_1.value d) (M := [0, 1, 1, 1, 0, 0, 2, 2, 3, 2, 2, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group232])

/-- The shifts and factors of the line `12o31*23`. -/
label_list note232_2 "
2742000650837491458312:-128,-64 2742000650837490409737:128,64 2742000650837490409736:-256"
/-- What this source stands for. -/
theorem source232_2 (d : ℝ) : factorOf d note232_2 * labelValue d long232_2.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group232.rest (hostPhotons 1) (hostDots 1) d small *
      lineLabels (hostPhotons 1) (hostDots 1) d group232.x FactorRuns.line232_2)) :=
  line_source_list (table232_value d) (long232_2.value d) (M := [0, 1, 1, 1, 0, 0, 2, 3, 2, 2, 2, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group232])

/-- The shifts and factors of the line `1o231*23`. -/
label_list note232_3 "
2742000650870777454856:-256,-128 2742000650870776406281:256,128 2742000650870776406280:-512"
/-- What this source stands for. -/
theorem source232_3 (d : ℝ) : factorOf d note232_3 * labelValue d long232_3.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group232.rest (hostPhotons 1) (hostDots 1) d small *
      lineLabels (hostPhotons 1) (hostDots 1) d group232.x FactorRuns.line232_3)) :=
  line_source_list (table232_value d) (long232_3.value d) (M := [0, 1, 1, 1, 0, 0, 3, 2, 2, 2, 2, 0,
      0, 0]) (by decide +kernel)
    (o := 4) (a := 1) (by decide) (by decide +kernel) (by norm_num [group232])

/-- The small products of the group with the long factor `.vertex true [1, 2, 3, 1, 2, 3] 5 0 0`. -/
label_list table233 "
28823037615171175:-64,-32 28823037615236710:128,64 28823037615236711:-128
28823037615302245:-64,-32 28823037615302246:0,-64 28823037615302247:256"
/-- The test of the group. -/
theorem group233_ok : group233.ok small = true := by decide +kernel
/-- The list has the value of the small products. -/
theorem table233_value (d : ℝ) : HasValue d table233 group233.q (group233.rest (hostPhotons 1)
    (hostDots 1) d small) :=
  Group.merged_value (small_holds d) group233_ok (by decide +kernel)

/-- The shifts and factors of the line `12312*3`. -/
label_list note233_0 "
2742000650871851196680:-128,-64 2742000650871850148105:256,128 2742000650871850148104:-256
2742000650871849099530:-128,-64 2742000650871849099529:0,-128 2742000650871849099528:512"
/-- What this source stands for. -/
theorem source233_0 (d : ℝ) : factorOf d note233_0 * labelValue d long233_0.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group233.rest (hostPhotons 1) (hostDots 1) d small *
      lineLabels (hostPhotons 1) (hostDots 1) d group233.x FactorRuns.line233_0)) :=
  line_source_list (table233_value d) (long233_0.value d) (M := [0, 1, 1, 1, 0, 0, 2, 2, 2, 2, 2, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group233])

/-- The small products of the group with the long factor `.vertex true [1, 2, 3, 1, 2, 3] 5 1 0`. -/
label_list table235 "
28823037615171175:-64,-32 28823037615236710:64,32 28823037615236711:-128"
/-- The test of the group. -/
theorem group235_ok : group235.ok small = true := by decide +kernel
/-- The list has the value of the small products. -/
theorem table235_value (d : ℝ) : HasValue d table235 group235.q (group235.rest (hostPhotons 1)
    (hostDots 1) d small) :=
  Group.merged_value (small_holds d) group235_ok (by decide +kernel)

/-- The shifts and factors of the line `12312o*3`. -/
label_list note235_0 "
2741982636473341714696:-128,-64 2741982636473340666121:128,64 2741982636473340666120:-256"
/-- What this source stands for. -/
theorem source235_0 (d : ℝ) : factorOf d note235_0 * labelValue d long235_0.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group235.rest (hostPhotons 1) (hostDots 1) d small *
      lineLabels (hostPhotons 1) (hostDots 1) d group235.x FactorRuns.line235_0)) :=
  line_source_list (table235_value d) (long235_0.value d) (M := [0, 1, 1, 1, 0, 0, 2, 2, 2, 2, 4, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group235])

/-- The shifts and factors of the line `1231o2*3`. -/
label_list note235_1 "
2742000369396874486024:-128,-64 2742000369396873437449:128,64 2742000369396873437448:-256"
/-- What this source stands for. -/
theorem source235_1 (d : ℝ) : factorOf d note235_1 * labelValue d long235_1.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group235.rest (hostPhotons 1) (hostDots 1) d small *
      lineLabels (hostPhotons 1) (hostDots 1) d group235.x FactorRuns.line235_1)) :=
  line_source_list (table235_value d) (long235_1.value d) (M := [0, 1, 1, 1, 0, 0, 2, 2, 2, 3, 2, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group235])

/-- The shifts and factors of the line `123o12*3`. -/
label_list note235_2 "
2742000642075758174472:-128,-64 2742000642075757125897:128,64 2742000642075757125896:-256"
/-- What this source stands for. -/
theorem source235_2 (d : ℝ) : factorOf d note235_2 * labelValue d long235_2.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group235.rest (hostPhotons 1) (hostDots 1) d small *
      lineLabels (hostPhotons 1) (hostDots 1) d group235.x FactorRuns.line235_2)) :=
  line_source_list (table235_value d) (long235_2.value d) (M := [0, 1, 1, 1, 0, 0, 2, 2, 3, 2, 2, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group235])

/-- The shifts and factors of the line `12o312*3`. -/
label_list note235_3 "
2742000650837491458312:-256,-128 2742000650837490409737:256,128 2742000650837490409736:-512"
/-- What this source stands for. -/
theorem source235_3 (d : ℝ) : factorOf d note235_3 * labelValue d long235_3.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group235.rest (hostPhotons 1) (hostDots 1) d small *
      lineLabels (hostPhotons 1) (hostDots 1) d group235.x FactorRuns.line235_3)) :=
  line_source_list (table235_value d) (long235_3.value d) (M := [0, 1, 1, 1, 0, 0, 2, 3, 2, 2, 2, 0,
      0, 0]) (by decide +kernel)
    (o := 4) (a := 1) (by decide) (by decide +kernel) (by norm_num [group235])

/-- The shifts and factors of the line `1o2312*3`. -/
label_list note235_4 "
2742000650870777454856:-128,-64 2742000650870776406281:128,64 2742000650870776406280:-256"
/-- What this source stands for. -/
theorem source235_4 (d : ℝ) : factorOf d note235_4 * labelValue d long235_4.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group235.rest (hostPhotons 1) (hostDots 1) d small *
      lineLabels (hostPhotons 1) (hostDots 1) d group235.x FactorRuns.line235_4)) :=
  line_source_list (table235_value d) (long235_4.value d) (M := [0, 1, 1, 1, 0, 0, 3, 2, 2, 2, 2, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group235])

/-- The small products of the group with the long factor `.vertex true [1, 2, 3, 3, 2, 1] 1 0 0`. -/
label_list table236 "
28823037615171175:-64,-32 28823037615236710:128,64 28823037615236711:-128
28823037615302245:-64,-32 28823037615302246:0,-64 28823037615302247:256"
/-- The test of the group. -/
theorem group236_ok : group236.ok small = true := by decide +kernel
/-- The list has the value of the small products. -/
theorem table236_value (d : ℝ) : HasValue d table236 group236.q (group236.rest (hostPhotons 1)
    (hostDots 1) d small) :=
  Group.merged_value (small_holds d) group236_ok (by decide +kernel)

/-- The shifts and factors of the line `1*23321`. -/
label_list note236_0 "
2742019228183806877960:-256,-128 2742019228183805829385:512,256 2742019228183805829384:-512
2742019228183804780810:-256,-128 2742019228183804780809:0,-256 2742019228183804780808:1024"
/-- What this source stands for. -/
theorem source236_0 (d : ℝ) : factorOf d note236_0 * labelValue d long236_0.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group236.rest (hostPhotons 1) (hostDots 1) d small *
      lineLabels (hostPhotons 1) (hostDots 1) d group236.x FactorRuns.line236_0)) :=
  line_source_list (table236_value d) (long236_0.value d) (M := [0, 1, 1, 1, 0, 0, 4, 3, 2, 0, 0, 0,
      0, 0]) (by decide +kernel)
    (o := 4) (a := 1) (by decide) (by decide +kernel) (by norm_num [group236])

/-- The small products of the group with the long factor `.vertex true [1, 2, 3, 3, 2, 1] 1 0 1`. -/
label_list table237 "
28823037615171175:-64,-32 28823037615236710:64,32 28823037615236711:-128"
/-- The test of the group. -/
theorem group237_ok : group237.ok small = true := by decide +kernel
/-- The list has the value of the small products. -/
theorem table237_value (d : ℝ) : HasValue d table237 group237.q (group237.rest (hostPhotons 1)
    (hostDots 1) d small) :=
  Group.merged_value (small_holds d) group237_ok (by decide +kernel)

/-- The shifts and factors of the line `1*2332o1`. -/
label_list note237_0 "
2742019228182733136136:-256,-128 2742019228182732087561:256,128 2742019228182732087560:-512"
/-- What this source stands for. -/
theorem source237_0 (d : ℝ) : factorOf d note237_0 * labelValue d long237_0.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group237.rest (hostPhotons 1) (hostDots 1) d small *
      lineLabels (hostPhotons 1) (hostDots 1) d group237.x FactorRuns.line237_0)) :=
  line_source_list (table237_value d) (long237_0.value d) (M := [0, 1, 1, 1, 0, 0, 5, 3, 2, 0, 0, 0,
      0, 0]) (by decide +kernel)
    (o := 4) (a := 1) (by decide) (by decide +kernel) (by norm_num [group237])

/-- The shifts and factors of the line `1*233o21`. -/
label_list note237_1 "
2742019228149447139592:-128,-64 2742019228149446091017:128,64 2742019228149446091016:-256"
/-- What this source stands for. -/
theorem source237_1 (d : ℝ) : factorOf d note237_1 * labelValue d long237_1.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group237.rest (hostPhotons 1) (hostDots 1) d small *
      lineLabels (hostPhotons 1) (hostDots 1) d group237.x FactorRuns.line237_1)) :=
  line_source_list (table237_value d) (long237_1.value d) (M := [0, 1, 1, 1, 0, 0, 4, 4, 2, 0, 0, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group237])

/-- The shifts and factors of the line `1*23o321`. -/
label_list note237_2 "
2742019219387713855752:-256,-128 2742019219387712807177:256,128 2742019219387712807176:-512"
/-- What this source stands for. -/
theorem source237_2 (d : ℝ) : factorOf d note237_2 * labelValue d long237_2.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group237.rest (hostPhotons 1) (hostDots 1) d small *
      lineLabels (hostPhotons 1) (hostDots 1) d group237.x FactorRuns.line237_2)) :=
  line_source_list (table237_value d) (long237_2.value d) (M := [0, 1, 1, 1, 0, 0, 4, 3, 3, 0, 0, 0,
      0, 0]) (by decide +kernel)
    (o := 4) (a := 1) (by decide) (by decide +kernel) (by norm_num [group237])

/-- The shifts and factors of the line `1*2o3321`. -/
label_list note237_3 "
2742019228149447139592:-128,-64 2742019228149446091017:128,64 2742019228149446091016:-256"
/-- What this source stands for. -/
theorem source237_3 (d : ℝ) : factorOf d note237_3 * labelValue d long237_3.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group237.rest (hostPhotons 1) (hostDots 1) d small *
      lineLabels (hostPhotons 1) (hostDots 1) d group237.x FactorRuns.line237_3)) :=
  line_source_list (table237_value d) (long237_3.value d) (M := [0, 1, 1, 1, 0, 0, 4, 4, 2, 0, 0, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group237])

/-- The shifts and factors of the line `1*o23321`. -/
label_list note237_4 "
2742019228182733136136:-256,-128 2742019228182732087561:256,128 2742019228182732087560:-512"
/-- What this source stands for. -/
theorem source237_4 (d : ℝ) : factorOf d note237_4 * labelValue d long237_4.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group237.rest (hostPhotons 1) (hostDots 1) d small *
      lineLabels (hostPhotons 1) (hostDots 1) d group237.x FactorRuns.line237_4)) :=
  line_source_list (table237_value d) (long237_4.value d) (M := [0, 1, 1, 1, 0, 0, 5, 3, 2, 0, 0, 0,
      0, 0]) (by decide +kernel)
    (o := 4) (a := 1) (by decide) (by decide +kernel) (by norm_num [group237])

/-- The small products of the group with the long factor `.vertex true [1, 2, 3, 3, 2, 1] 2 0 0`. -/
label_list table239 "
28823037615171175:-64,-32 28823037615236710:128,64 28823037615236711:-128
28823037615302245:-64,-32 28823037615302246:0,-64 28823037615302247:256"
/-- The test of the group. -/
theorem group239_ok : group239.ok small = true := by decide +kernel
/-- The list has the value of the small products. -/
theorem table239_value (d : ℝ) : HasValue d table239 group239.q (group239.rest (hostPhotons 1)
    (hostDots 1) d small) :=
  Group.merged_value (small_holds d) group239_ok (by decide +kernel)

/-- The shifts and factors of the line `12*3321`. -/
label_list note239_0 "
2742019228151594623240:-128,-64 2742019228151593574665:256,128 2742019228151593574664:-256
2742019228151592526090:-128,-64 2742019228151592526089:0,-128 2742019228151592526088:512"
/-- What this source stands for. -/
theorem source239_0 (d : ℝ) : factorOf d note239_0 * labelValue d long239_0.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group239.rest (hostPhotons 1) (hostDots 1) d small *
      lineLabels (hostPhotons 1) (hostDots 1) d group239.x FactorRuns.line239_0)) :=
  line_source_list (table239_value d) (long239_0.value d) (M := [0, 1, 1, 1, 0, 0, 2, 4, 2, 0, 0, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group239])

/-- The small products of the group with the long factor `.vertex true [1, 2, 3, 3, 2, 1] 2 0 1`. -/
label_list table240 "
28823037615171175:-64,-32 28823037615236710:64,32 28823037615236711:-128"
/-- The test of the group. -/
theorem group240_ok : group240.ok small = true := by decide +kernel
/-- The list has the value of the small products. -/
theorem table240_value (d : ℝ) : HasValue d table240 group240.q (group240.rest (hostPhotons 1)
    (hostDots 1) d small) :=
  Group.merged_value (small_holds d) group240_ok (by decide +kernel)

/-- The shifts and factors of the line `12*332o1`. -/
label_list note240_0 "
2742019228149447139592:-128,-64 2742019228149446091017:128,64 2742019228149446091016:-256"
/-- What this source stands for. -/
theorem source240_0 (d : ℝ) : factorOf d note240_0 * labelValue d long240_0.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group240.rest (hostPhotons 1) (hostDots 1) d small *
      lineLabels (hostPhotons 1) (hostDots 1) d group240.x FactorRuns.line240_0)) :=
  line_source_list (table240_value d) (long240_0.value d) (M := [0, 1, 1, 1, 0, 0, 4, 4, 2, 0, 0, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group240])

/-- The shifts and factors of the line `12*33o21`. -/
label_list note240_1 "
2742019228117234884872:-256,-128 2742019228117233836297:256,128 2742019228117233836296:-512"
/-- What this source stands for. -/
theorem source240_1 (d : ℝ) : factorOf d note240_1 * labelValue d long240_1.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group240.rest (hostPhotons 1) (hostDots 1) d small *
      lineLabels (hostPhotons 1) (hostDots 1) d group240.x FactorRuns.line240_1)) :=
  line_source_list (table240_value d) (long240_1.value d) (M := [0, 1, 1, 1, 0, 0, 2, 5, 2, 0, 0, 0,
      0, 0]) (by decide +kernel)
    (o := 4) (a := 1) (by decide) (by decide +kernel) (by norm_num [group240])

/-- The shifts and factors of the line `12*3o321`. -/
label_list note240_2 "
2742019219355501601032:-256,-128 2742019219355500552457:256,128 2742019219355500552456:-512"
/-- What this source stands for. -/
theorem source240_2 (d : ℝ) : factorOf d note240_2 * labelValue d long240_2.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group240.rest (hostPhotons 1) (hostDots 1) d small *
      lineLabels (hostPhotons 1) (hostDots 1) d group240.x FactorRuns.line240_2)) :=
  line_source_list (table240_value d) (long240_2.value d) (M := [0, 1, 1, 1, 0, 0, 2, 4, 3, 0, 0, 0,
      0, 0]) (by decide +kernel)
    (o := 4) (a := 1) (by decide) (by decide +kernel) (by norm_num [group240])

/-- The shifts and factors of the line `12*o3321`. -/
label_list note240_3 "
2742019228117234884872:-256,-128 2742019228117233836297:256,128 2742019228117233836296:-512"
/-- What this source stands for. -/
theorem source240_3 (d : ℝ) : factorOf d note240_3 * labelValue d long240_3.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group240.rest (hostPhotons 1) (hostDots 1) d small *
      lineLabels (hostPhotons 1) (hostDots 1) d group240.x FactorRuns.line240_3)) :=
  line_source_list (table240_value d) (long240_3.value d) (M := [0, 1, 1, 1, 0, 0, 2, 5, 2, 0, 0, 0,
      0, 0]) (by decide +kernel)
    (o := 4) (a := 1) (by decide) (by decide +kernel) (by norm_num [group240])

/-- The small products of the group with the long factor `.vertex true [1, 2, 3, 3, 2, 1] 2 1 0`. -/
label_list table241 "
28823037615171175:-64,-32 28823037615236710:64,32 28823037615236711:-128"
/-- The test of the group. -/
theorem group241_ok : group241.ok small = true := by decide +kernel
/-- The list has the value of the small products. -/
theorem table241_value (d : ℝ) : HasValue d table241 group241.q (group241.rest (hostPhotons 1)
    (hostDots 1) d small) :=
  Group.merged_value (small_holds d) group241_ok (by decide +kernel)

/-- The shifts and factors of the line `12o*3321`. -/
label_list note241_0 "
2742019228151594623240:-256,-128 2742019228151593574665:256,128 2742019228151593574664:-512"
/-- What this source stands for. -/
theorem source241_0 (d : ℝ) : factorOf d note241_0 * labelValue d long241_0.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group241.rest (hostPhotons 1) (hostDots 1) d small *
      lineLabels (hostPhotons 1) (hostDots 1) d group241.x FactorRuns.line241_0)) :=
  line_source_list (table241_value d) (long241_0.value d) (M := [0, 1, 1, 1, 0, 0, 2, 4, 2, 0, 0, 0,
      0, 0]) (by decide +kernel)
    (o := 4) (a := 1) (by decide) (by decide +kernel) (by norm_num [group241])

/-- The shifts and factors of the line `1o2*3321`. -/
label_list note241_1 "
2742019228149447139592:-128,-64 2742019228149446091017:128,64 2742019228149446091016:-256"
/-- What this source stands for. -/
theorem source241_1 (d : ℝ) : factorOf d note241_1 * labelValue d long241_1.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group241.rest (hostPhotons 1) (hostDots 1) d small *
      lineLabels (hostPhotons 1) (hostDots 1) d group241.x FactorRuns.line241_1)) :=
  line_source_list (table241_value d) (long241_1.value d) (M := [0, 1, 1, 1, 0, 0, 4, 4, 2, 0, 0, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group241])

/-- The small products of the group with the long factor `.vertex true [1, 2, 3, 3, 2, 1] 3 0 0`. -/
label_list table242 "
28823037615171175:-64,-32 28823037615236710:128,64 28823037615236711:-128
28823037615302245:-64,-32 28823037615302246:0,-64 28823037615302247:256"
/-- The test of the group. -/
theorem group242_ok : group242.ok small = true := by decide +kernel
/-- The list has the value of the small products. -/
theorem table242_value (d : ℝ) : HasValue d table242 group242.q (group242.rest (hostPhotons 1)
    (hostDots 1) d small) :=
  Group.merged_value (small_holds d) group242_ok (by decide +kernel)

/-- The shifts and factors of the line `123*321`. -/
label_list note242_0 "
2742019228220314099976:-256,-128 2742019228220313051401:512,256 2742019228220313051400:-512
2742019228220312002826:-256,-128 2742019228220312002825:0,-256 2742019228220312002824:1024"
/-- What this source stands for. -/
theorem source242_0 (d : ℝ) : factorOf d note242_0 * labelValue d long242_0.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group242.rest (hostPhotons 1) (hostDots 1) d small *
      lineLabels (hostPhotons 1) (hostDots 1) d group242.x FactorRuns.line242_0)) :=
  line_source_list (table242_value d) (long242_0.value d) (M := [0, 1, 1, 1, 0, 0, 2, 2, 2, 0, 0, 0,
      0, 0]) (by decide +kernel)
    (o := 4) (a := 1) (by decide) (by decide +kernel) (by norm_num [group242])

/-- The small products of the group with the long factor `.vertex true [1, 2, 3, 3, 2, 1] 3 0 1`. -/
label_list table243 "
28823037615171175:-64,-32 28823037615236710:64,32 28823037615236711:-128"
/-- The test of the group. -/
theorem group243_ok : group243.ok small = true := by decide +kernel
/-- The list has the value of the small products. -/
theorem table243_value (d : ℝ) : HasValue d table243 group243.q (group243.rest (hostPhotons 1)
    (hostDots 1) d small) :=
  Group.merged_value (small_holds d) group243_ok (by decide +kernel)

/-- The shifts and factors of the line `123*32o1`. -/
label_list note243_0 "
2742019228218166616328:-256,-128 2742019228218165567753:256,128 2742019228218165567752:-512"
/-- What this source stands for. -/
theorem source243_0 (d : ℝ) : factorOf d note243_0 * labelValue d long243_0.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group243.rest (hostPhotons 1) (hostDots 1) d small *
      lineLabels (hostPhotons 1) (hostDots 1) d group243.x FactorRuns.line243_0)) :=
  line_source_list (table243_value d) (long243_0.value d) (M := [0, 1, 1, 1, 0, 0, 4, 2, 2, 0, 0, 0,
      0, 0]) (by decide +kernel)
    (o := 4) (a := 1) (by decide) (by decide +kernel) (by norm_num [group243])

/-- The shifts and factors of the line `123*3o21`. -/
label_list note243_1 "
2742019228151594623240:-256,-128 2742019228151593574665:256,128 2742019228151593574664:-512"
/-- What this source stands for. -/
theorem source243_1 (d : ℝ) : factorOf d note243_1 * labelValue d long243_1.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group243.rest (hostPhotons 1) (hostDots 1) d small *
      lineLabels (hostPhotons 1) (hostDots 1) d group243.x FactorRuns.line243_1)) :=
  line_source_list (table243_value d) (long243_1.value d) (M := [0, 1, 1, 1, 0, 0, 2, 4, 2, 0, 0, 0,
      0, 0]) (by decide +kernel)
    (o := 4) (a := 1) (by decide) (by decide +kernel) (by norm_num [group243])

/-- The shifts and factors of the line `123*o321`. -/
label_list note243_2 "
2742019210628128055560:-256,-128 2742019210628127006985:256,128 2742019210628127006984:-512"
/-- What this source stands for. -/
theorem source243_2 (d : ℝ) : factorOf d note243_2 * labelValue d long243_2.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group243.rest (hostPhotons 1) (hostDots 1) d small *
      lineLabels (hostPhotons 1) (hostDots 1) d group243.x FactorRuns.line243_2)) :=
  line_source_list (table243_value d) (long243_2.value d) (M := [0, 1, 1, 1, 0, 0, 2, 2, 4, 0, 0, 0,
      0, 0]) (by decide +kernel)
    (o := 4) (a := 1) (by decide) (by decide +kernel) (by norm_num [group243])

/-- The small products of the group with the long factor `.vertex true [1, 2, 3, 3, 2, 1] 3 1 0`. -/
label_list table244 "
28823037615171175:-64,-32 28823037615236710:64,32 28823037615236711:-128"
/-- The test of the group. -/
theorem group244_ok : group244.ok small = true := by decide +kernel
/-- The list has the value of the small products. -/
theorem table244_value (d : ℝ) : HasValue d table244 group244.q (group244.rest (hostPhotons 1)
    (hostDots 1) d small) :=
  Group.merged_value (small_holds d) group244_ok (by decide +kernel)

/-- The shifts and factors of the line `123o*321`. -/
label_list note244_0 "
2742019210628128055560:-256,-128 2742019210628127006985:256,128 2742019210628127006984:-512"
/-- What this source stands for. -/
theorem source244_0 (d : ℝ) : factorOf d note244_0 * labelValue d long244_0.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group244.rest (hostPhotons 1) (hostDots 1) d small *
      lineLabels (hostPhotons 1) (hostDots 1) d group244.x FactorRuns.line244_0)) :=
  line_source_list (table244_value d) (long244_0.value d) (M := [0, 1, 1, 1, 0, 0, 2, 2, 4, 0, 0, 0,
      0, 0]) (by decide +kernel)
    (o := 4) (a := 1) (by decide) (by decide +kernel) (by norm_num [group244])

/-- The shifts and factors of the line `12o3*321`. -/
label_list note244_1 "
2742019228151594623240:-256,-128 2742019228151593574665:256,128 2742019228151593574664:-512"
/-- What this source stands for. -/
theorem source244_1 (d : ℝ) : factorOf d note244_1 * labelValue d long244_1.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group244.rest (hostPhotons 1) (hostDots 1) d small *
      lineLabels (hostPhotons 1) (hostDots 1) d group244.x FactorRuns.line244_1)) :=
  line_source_list (table244_value d) (long244_1.value d) (M := [0, 1, 1, 1, 0, 0, 2, 4, 2, 0, 0, 0,
      0, 0]) (by decide +kernel)
    (o := 4) (a := 1) (by decide) (by decide +kernel) (by norm_num [group244])

/-- The shifts and factors of the line `1o23*321`. -/
label_list note244_2 "
2742019228218166616328:-256,-128 2742019228218165567753:256,128 2742019228218165567752:-512"
/-- What this source stands for. -/
theorem source244_2 (d : ℝ) : factorOf d note244_2 * labelValue d long244_2.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group244.rest (hostPhotons 1) (hostDots 1) d small *
      lineLabels (hostPhotons 1) (hostDots 1) d group244.x FactorRuns.line244_2)) :=
  line_source_list (table244_value d) (long244_2.value d) (M := [0, 1, 1, 1, 0, 0, 4, 2, 2, 0, 0, 0,
      0, 0]) (by decide +kernel)
    (o := 4) (a := 1) (by decide) (by decide +kernel) (by norm_num [group244])

/-- The small products of the group with the long factor `.vertex true [1, 2, 3, 3, 2, 1] 4 0 0`. -/
label_list table245 "
28823037615171175:-64,-32 28823037615236710:128,64 28823037615236711:-128
28823037615302245:-64,-32 28823037615302246:0,-64 28823037615302247:256"
/-- The test of the group. -/
theorem group245_ok : group245.ok small = true := by decide +kernel
/-- The list has the value of the small products. -/
theorem table245_value (d : ℝ) : HasValue d table245 group245.q (group245.rest (hostPhotons 1)
    (hostDots 1) d small) :=
  Group.merged_value (small_holds d) group245_ok (by decide +kernel)

/-- The shifts and factors of the line `1233*21`. -/
label_list note245_0 "
2742019228151594623240:-128,-64 2742019228151593574665:256,128 2742019228151593574664:-256
2742019228151592526090:-128,-64 2742019228151592526089:0,-128 2742019228151592526088:512"
/-- What this source stands for. -/
theorem source245_0 (d : ℝ) : factorOf d note245_0 * labelValue d long245_0.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group245.rest (hostPhotons 1) (hostDots 1) d small *
      lineLabels (hostPhotons 1) (hostDots 1) d group245.x FactorRuns.line245_0)) :=
  line_source_list (table245_value d) (long245_0.value d) (M := [0, 1, 1, 1, 0, 0, 2, 4, 2, 0, 0, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group245])

/-- The small products of the group with the long factor `.vertex true [1, 2, 3, 3, 2, 1] 4 0 1`. -/
label_list table246 "
28823037615171175:-64,-32 28823037615236710:64,32 28823037615236711:-128"
/-- The test of the group. -/
theorem group246_ok : group246.ok small = true := by decide +kernel
/-- The list has the value of the small products. -/
theorem table246_value (d : ℝ) : HasValue d table246 group246.q (group246.rest (hostPhotons 1)
    (hostDots 1) d small) :=
  Group.merged_value (small_holds d) group246_ok (by decide +kernel)

/-- The shifts and factors of the line `1233*2o1`. -/
label_list note246_0 "
2742019228149447139592:-128,-64 2742019228149446091017:128,64 2742019228149446091016:-256"
/-- What this source stands for. -/
theorem source246_0 (d : ℝ) : factorOf d note246_0 * labelValue d long246_0.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group246.rest (hostPhotons 1) (hostDots 1) d small *
      lineLabels (hostPhotons 1) (hostDots 1) d group246.x FactorRuns.line246_0)) :=
  line_source_list (table246_value d) (long246_0.value d) (M := [0, 1, 1, 1, 0, 0, 4, 4, 2, 0, 0, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group246])

/-- The shifts and factors of the line `1233*o21`. -/
label_list note246_1 "
2742019228151594623240:-256,-128 2742019228151593574665:256,128 2742019228151593574664:-512"
/-- What this source stands for. -/
theorem source246_1 (d : ℝ) : factorOf d note246_1 * labelValue d long246_1.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group246.rest (hostPhotons 1) (hostDots 1) d small *
      lineLabels (hostPhotons 1) (hostDots 1) d group246.x FactorRuns.line246_1)) :=
  line_source_list (table246_value d) (long246_1.value d) (M := [0, 1, 1, 1, 0, 0, 2, 4, 2, 0, 0, 0,
      0, 0]) (by decide +kernel)
    (o := 4) (a := 1) (by decide) (by decide +kernel) (by norm_num [group246])

/-- The small products of the group with the long factor `.vertex true [1, 2, 3, 3, 2, 1] 4 1 0`. -/
label_list table247 "
28823037615171175:-64,-32 28823037615236710:64,32 28823037615236711:-128"
/-- The test of the group. -/
theorem group247_ok : group247.ok small = true := by decide +kernel
/-- The list has the value of the small products. -/
theorem table247_value (d : ℝ) : HasValue d table247 group247.q (group247.rest (hostPhotons 1)
    (hostDots 1) d small) :=
  Group.merged_value (small_holds d) group247_ok (by decide +kernel)

/-- The shifts and factors of the line `1233o*21`. -/
label_list note247_0 "
2742019228117234884872:-256,-128 2742019228117233836297:256,128 2742019228117233836296:-512"
/-- What this source stands for. -/
theorem source247_0 (d : ℝ) : factorOf d note247_0 * labelValue d long247_0.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group247.rest (hostPhotons 1) (hostDots 1) d small *
      lineLabels (hostPhotons 1) (hostDots 1) d group247.x FactorRuns.line247_0)) :=
  line_source_list (table247_value d) (long247_0.value d) (M := [0, 1, 1, 1, 0, 0, 2, 5, 2, 0, 0, 0,
      0, 0]) (by decide +kernel)
    (o := 4) (a := 1) (by decide) (by decide +kernel) (by norm_num [group247])

/-- The shifts and factors of the line `123o3*21`. -/
label_list note247_1 "
2742019219355501601032:-256,-128 2742019219355500552457:256,128 2742019219355500552456:-512"
/-- What this source stands for. -/
theorem source247_1 (d : ℝ) : factorOf d note247_1 * labelValue d long247_1.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group247.rest (hostPhotons 1) (hostDots 1) d small *
      lineLabels (hostPhotons 1) (hostDots 1) d group247.x FactorRuns.line247_1)) :=
  line_source_list (table247_value d) (long247_1.value d) (M := [0, 1, 1, 1, 0, 0, 2, 4, 3, 0, 0, 0,
      0, 0]) (by decide +kernel)
    (o := 4) (a := 1) (by decide) (by decide +kernel) (by norm_num [group247])

/-- The shifts and factors of the line `12o33*21`. -/
label_list note247_2 "
2742019228117234884872:-256,-128 2742019228117233836297:256,128 2742019228117233836296:-512"
/-- What this source stands for. -/
theorem source247_2 (d : ℝ) : factorOf d note247_2 * labelValue d long247_2.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group247.rest (hostPhotons 1) (hostDots 1) d small *
      lineLabels (hostPhotons 1) (hostDots 1) d group247.x FactorRuns.line247_2)) :=
  line_source_list (table247_value d) (long247_2.value d) (M := [0, 1, 1, 1, 0, 0, 2, 5, 2, 0, 0, 0,
      0, 0]) (by decide +kernel)
    (o := 4) (a := 1) (by decide) (by decide +kernel) (by norm_num [group247])

/-- The shifts and factors of the line `1o233*21`. -/
label_list note247_3 "
2742019228149447139592:-128,-64 2742019228149446091017:128,64 2742019228149446091016:-256"
/-- What this source stands for. -/
theorem source247_3 (d : ℝ) : factorOf d note247_3 * labelValue d long247_3.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group247.rest (hostPhotons 1) (hostDots 1) d small *
      lineLabels (hostPhotons 1) (hostDots 1) d group247.x FactorRuns.line247_3)) :=
  line_source_list (table247_value d) (long247_3.value d) (M := [0, 1, 1, 1, 0, 0, 4, 4, 2, 0, 0, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group247])

/-- The small products of the group with the long factor `.vertex true [1, 2, 3, 3, 2, 1] 5 0 0`. -/
label_list table248 "
28823037615171175:-64,-32 28823037615236710:128,64 28823037615236711:-128
28823037615302245:-64,-32 28823037615302246:0,-64 28823037615302247:256"
/-- The test of the group. -/
theorem group248_ok : group248.ok small = true := by decide +kernel
/-- The list has the value of the small products. -/
theorem table248_value (d : ℝ) : HasValue d table248 group248.q (group248.rest (hostPhotons 1)
    (hostDots 1) d small) :=
  Group.merged_value (small_holds d) group248_ok (by decide +kernel)

/-- The shifts and factors of the line `12332*1`. -/
label_list note248_0 "
2742019228183806877960:-256,-128 2742019228183805829385:512,256 2742019228183805829384:-512
2742019228183804780810:-256,-128 2742019228183804780809:0,-256 2742019228183804780808:1024"
/-- What this source stands for. -/
theorem source248_0 (d : ℝ) : factorOf d note248_0 * labelValue d long248_0.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group248.rest (hostPhotons 1) (hostDots 1) d small *
      lineLabels (hostPhotons 1) (hostDots 1) d group248.x FactorRuns.line248_0)) :=
  line_source_list (table248_value d) (long248_0.value d) (M := [0, 1, 1, 1, 0, 0, 4, 3, 2, 0, 0, 0,
      0, 0]) (by decide +kernel)
    (o := 4) (a := 1) (by decide) (by decide +kernel) (by norm_num [group248])

/-- The small products of the group with the long factor `.vertex true [1, 2, 3, 3, 2, 1] 5 1 0`. -/
label_list table250 "
28823037615171175:-64,-32 28823037615236710:64,32 28823037615236711:-128"
/-- The test of the group. -/
theorem group250_ok : group250.ok small = true := by decide +kernel
/-- The list has the value of the small products. -/
theorem table250_value (d : ℝ) : HasValue d table250 group250.q (group250.rest (hostPhotons 1)
    (hostDots 1) d small) :=
  Group.merged_value (small_holds d) group250_ok (by decide +kernel)

/-- The shifts and factors of the line `12332o*1`. -/
label_list note250_0 "
2742019228182733136136:-256,-128 2742019228182732087561:256,128 2742019228182732087560:-512"
/-- What this source stands for. -/
theorem source250_0 (d : ℝ) : factorOf d note250_0 * labelValue d long250_0.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group250.rest (hostPhotons 1) (hostDots 1) d small *
      lineLabels (hostPhotons 1) (hostDots 1) d group250.x FactorRuns.line250_0)) :=
  line_source_list (table250_value d) (long250_0.value d) (M := [0, 1, 1, 1, 0, 0, 5, 3, 2, 0, 0, 0,
      0, 0]) (by decide +kernel)
    (o := 4) (a := 1) (by decide) (by decide +kernel) (by norm_num [group250])

/-- The shifts and factors of the line `1233o2*1`. -/
label_list note250_1 "
2742019228149447139592:-128,-64 2742019228149446091017:128,64 2742019228149446091016:-256"
/-- What this source stands for. -/
theorem source250_1 (d : ℝ) : factorOf d note250_1 * labelValue d long250_1.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group250.rest (hostPhotons 1) (hostDots 1) d small *
      lineLabels (hostPhotons 1) (hostDots 1) d group250.x FactorRuns.line250_1)) :=
  line_source_list (table250_value d) (long250_1.value d) (M := [0, 1, 1, 1, 0, 0, 4, 4, 2, 0, 0, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group250])

/-- The shifts and factors of the line `123o32*1`. -/
label_list note250_2 "
2742019219387713855752:-256,-128 2742019219387712807177:256,128 2742019219387712807176:-512"
/-- What this source stands for. -/
theorem source250_2 (d : ℝ) : factorOf d note250_2 * labelValue d long250_2.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group250.rest (hostPhotons 1) (hostDots 1) d small *
      lineLabels (hostPhotons 1) (hostDots 1) d group250.x FactorRuns.line250_2)) :=
  line_source_list (table250_value d) (long250_2.value d) (M := [0, 1, 1, 1, 0, 0, 4, 3, 3, 0, 0, 0,
      0, 0]) (by decide +kernel)
    (o := 4) (a := 1) (by decide) (by decide +kernel) (by norm_num [group250])

/-- The shifts and factors of the line `12o332*1`. -/
label_list note250_3 "
2742019228149447139592:-128,-64 2742019228149446091017:128,64 2742019228149446091016:-256"
/-- What this source stands for. -/
theorem source250_3 (d : ℝ) : factorOf d note250_3 * labelValue d long250_3.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group250.rest (hostPhotons 1) (hostDots 1) d small *
      lineLabels (hostPhotons 1) (hostDots 1) d group250.x FactorRuns.line250_3)) :=
  line_source_list (table250_value d) (long250_3.value d) (M := [0, 1, 1, 1, 0, 0, 4, 4, 2, 0, 0, 0,
      0, 0]) (by decide +kernel)
    (o := 2) (a := 1) (by decide) (by decide +kernel) (by norm_num [group250])

/-- The shifts and factors of the line `1o2332*1`. -/
label_list note250_4 "
2742019228182733136136:-256,-128 2742019228182732087561:256,128 2742019228182732087560:-512"
/-- What this source stands for. -/
theorem source250_4 (d : ℝ) : factorOf d note250_4 * labelValue d long250_4.r_1 = ((16 * (4 : ℕ) :
    ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * (group250.rest (hostPhotons 1) (hostDots 1) d small *
      lineLabels (hostPhotons 1) (hostDots 1) d group250.x FactorRuns.line250_4)) :=
  line_source_list (table250_value d) (long250_4.value d) (M := [0, 1, 1, 1, 0, 0, 5, 3, 2, 0, 0, 0,
      0, 0]) (by decide +kernel)
    (o := 4) (a := 1) (by decide) (by decide +kernel) (by norm_num [group250])
end

end QED.FourLoop.GroupV.OtherFive.Host1
