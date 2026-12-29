/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.TraceLabels.HostSources
public import QED.FourLoop.GroupV.SetFive.Runs.Terms01
public import QED.FourLoop.GroupV.SetFive.Runs.Terms02
public import QED.FourLoop.GroupV.SetFive.Runs.Terms05
public import QED.FourLoop.GroupV.SetFour.Runs.Terms01
public import QED.FourLoop.GroupV.SetFour.Runs.Terms02
public import QED.FourLoop.GroupV.SetFour.Runs.Terms03
public import QED.FourLoop.GroupV.SetOne.Runs.Terms01
public import QED.FourLoop.GroupV.SetOne.Runs.Terms02
public import QED.FourLoop.GroupV.SetOne.Runs.Terms03
public import QED.FourLoop.GroupV.SetOne.Runs.Terms06
public import QED.FourLoop.GroupV.SetOne.Runs.Terms07
public import QED.FourLoop.GroupV.SetOne.Runs.Terms08
public import QED.FourLoop.GroupV.SetTwo.Runs.Terms01
public import QED.FourLoop.GroupV.SetTwo.Runs.Terms02
public import QED.FourLoop.GroupV.SetTwo.Runs.Terms03
public import QED.FourLoop.GroupV.SetTwo.Runs.Terms04
public import QED.FourLoop.GroupV.SetTwo.Runs.Terms06
public import QED.FourLoop.GroupV.SetTwo.Runs.Terms07
public import QED.FourLoop.GroupV.OtherFive.Host3.Program
public import QED.FourLoop.GroupV.OtherFiveSetsValue
public import QED.FourLoop.GroupV.TraceLabels.Places
public import QED.FourLoop.GroupV.OtherFive.Target

/-!
# The sum over the host 3

`blocks_perm`: the words are the terms on the host; `source..`: what each source stands for;
`sum_termLabels`: **the terms on the host 3 add up to the stored target**. Written by a program.
-/

@[expose] public section

open QED.DimReg QED.DimReg.GaussCert
open QED.FourLoop.LineTrace.PackedSound QED.FourLoop.LineTrace.PackedSound.Groups
open QED.FourLoop.GroupV QED.FourLoop.GroupV.TraceLabels
open QED.FourLoop.GroupV.Word hiding Point

namespace QED.FourLoop.GroupV.OtherFive.Host3
noncomputable section

/-- The words, then the products, those with the same long factor together. -/
noncomputable def blocks : List Block := [
  .word (bare 2 [0, 1, 0, 2, 2, 3, 1, 3] 1),
  .word (bare 2 [0, 1, 0, 2, 2, 3, 3, 1] 1),
  .word (bare 2 [0, 1, 0, 2, 2, 3, 3, 1] 7),
  .word (bare 2 [0, 1, 0, 2, 3, 2, 1, 3] 1),
  .word (bare 2 [0, 1, 0, 2, 3, 2, 1, 3] 7),
  .word (bare 2 [0, 1, 0, 2, 3, 2, 3, 1] 1),
  .word (bare 2 [0, 1, 0, 2, 3, 2, 3, 1] 7),
  .word (bare 2 [1, 0, 0, 2, 2, 3, 3, 1] 1),
  .word (bare 2 [1, 0, 0, 2, 3, 2, 3, 1] 1),
  .word (bare 2 [1, 0, 0, 2, 3, 2, 3, 1] 7),
  .word (bare 2 [3, 1, 2, 3, 2, 0, 0, 1] 1),
  .word (bare 2 [3, 1, 2, 3, 2, 0, 0, 1] 7),
  .word (bare 2 [0, 1, 0, 2, 2, 3, 1, 3] 2),
  .word (bare 2 [0, 1, 0, 2, 2, 3, 3, 1] 2),
  .word (bare 2 [0, 1, 0, 2, 2, 3, 3, 1] 6),
  .word (bare 2 [0, 1, 0, 2, 3, 2, 1, 3] 2),
  .word (bare 2 [0, 1, 0, 2, 3, 2, 1, 3] 6),
  .word (bare 2 [0, 1, 0, 2, 3, 2, 3, 1] 2),
  .word (bare 2 [0, 1, 0, 2, 3, 2, 3, 1] 6),
  .word (bare 2 [1, 0, 0, 2, 2, 3, 3, 1] 2),
  .word (bare 2 [1, 0, 0, 2, 3, 2, 3, 1] 2),
  .word (bare 2 [1, 0, 0, 2, 3, 2, 3, 1] 6),
  .word (bare 2 [3, 1, 2, 3, 2, 0, 0, 1] 2),
  .word (bare 2 [3, 1, 2, 3, 2, 0, 0, 1] 6),
  .word (bare 1 [0, 1, 0, 2, 2, 3, 1, 3] 4),
  .word (bare 2 [0, 1, 0, 2, 2, 3, 3, 1] 4),
  .word (bare 2 [0, 1, 0, 2, 3, 2, 1, 3] 4),
  .word (bare 2 [0, 1, 0, 2, 3, 2, 3, 1] 4),
  .word (bare 1 [1, 0, 0, 2, 2, 3, 3, 1] 4),
  .word (bare 2 [1, 0, 0, 2, 3, 2, 3, 1] 4),
  .word (bare 2 [3, 1, 2, 3, 2, 0, 0, 1] 4),
  .word (bare 2 [0, 1, 0, 2, 3, 2, 1, 3] 5),
  .word (bare 2 [0, 1, 0, 2, 3, 2, 3, 1] 5),
  .word (bare 2 [1, 0, 0, 2, 3, 2, 3, 1] 5),
  .word (bare 2 [3, 1, 2, 3, 2, 0, 0, 1] 3)]

/-- **These are the terms of the sets 1, 2, 4, 5 and 6 on the host 3.** -/
theorem blocks_perm : ((otherFiveTerms.filter fun κ => κ.1 = 3).map Prod.snd).Perm (blocks.flatMap
    Block.terms) := by
  decide +kernel

/-- The host has words only, no product. -/
noncomputable def small : List SmallFactor := []
theorem small_holds (d : ℝ) : ∀ s ∈ small, s.Holds (hostPhotons 3) (hostDots 3) d := holds_nil

/-- The shift and the factor of the word with the run `run0428`. -/
def note0428 : List (ℕ × List ℤ) := [(2742000668462894293256, [2])]
/-- What this source stands for. -/
theorem source0428 (d : ℝ) : factorOf d note0428 * labelValue d SetOne.Runs.run0428.r_4 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 3) (hostDots 3) d (bare 2 [0, 1, 0, 2, 2, 3,
        1, 3] 1)) :=
  word_source (SetOne.Runs.term0428 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0431`. -/
def note0431 : List (ℕ × List ℤ) := [(2742018682860330033416, [2])]
/-- What this source stands for. -/
theorem source0431 (d : ℝ) : factorOf d note0431 * labelValue d SetOne.Runs.run0431.r_4 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 3) (hostDots 3) d (bare 2 [0, 1, 0, 2, 2, 3,
        3, 1] 1)) :=
  word_source (SetOne.Runs.term0431 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0413`. -/
def note0413 : List (ℕ × List ℤ) := [(2742018682859256291592, [2])]
/-- What this source stands for. -/
theorem source0413 (d : ℝ) : factorOf d note0413 * labelValue d SetOne.Runs.run0413.r_4 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 3) (hostDots 3) d (bare 2 [0, 1, 0, 2, 2, 3,
        3, 1] 7)) :=
  word_source (SetOne.Runs.term0413 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0429`. -/
def note0429 : List (ℕ × List ℤ) := [(2742000650871781990664, [2])]
/-- What this source stands for. -/
theorem source0429 (d : ℝ) : factorOf d note0429 * labelValue d SetOne.Runs.run0429.r_6 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 3) (hostDots 3) d (bare 2 [0, 1, 0, 2, 3, 2,
        1, 3] 1)) :=
  word_source (SetOne.Runs.term0429 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0391`. -/
def note0391 : List (ℕ × List ℤ) := [(2742000650871781990664, [2])]
/-- What this source stands for. -/
theorem source0391 (d : ℝ) : factorOf d note0391 * labelValue d SetOne.Runs.run0391.r_6 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 3) (hostDots 3) d (bare 2 [0, 1, 0, 2, 3, 2,
        1, 3] 7)) :=
  word_source (SetOne.Runs.term0391 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0432`. -/
def note0432 : List (ℕ × List ℤ) := [(2742018665269217730824, [2])]
/-- What this source stands for. -/
theorem source0432 (d : ℝ) : factorOf d note0432 * labelValue d SetOne.Runs.run0432.r_4 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 3) (hostDots 3) d (bare 2 [0, 1, 0, 2, 3, 2,
        3, 1] 1)) :=
  word_source (SetOne.Runs.term0432 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0416`. -/
def note0416 : List (ℕ × List ℤ) := [(2742018665268143989000, [2])]
/-- What this source stands for. -/
theorem source0416 (d : ℝ) : factorOf d note0416 * labelValue d SetOne.Runs.run0416.r_4 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 3) (hostDots 3) d (bare 2 [0, 1, 0, 2, 3, 2,
        3, 1] 7)) :=
  word_source (SetOne.Runs.term0416 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0787`. -/
def note0787 : List (ℕ × List ℤ) := [(2742018682858184646920, [2])]
/-- What this source stands for. -/
theorem source0787 (d : ℝ) : factorOf d note0787 * labelValue d SetOne.Runs.run0787.r_4 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 3) (hostDots 3) d (bare 2 [1, 0, 0, 2, 2, 3,
        3, 1] 1)) :=
  word_source (SetOne.Runs.term0787 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0788`. -/
def note0788 : List (ℕ × List ℤ) := [(2742018665267072344328, [2])]
/-- What this source stands for. -/
theorem source0788 (d : ℝ) : factorOf d note0788 * labelValue d SetOne.Runs.run0788.r_4 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 3) (hostDots 3) d (bare 2 [1, 0, 0, 2, 3, 2,
        3, 1] 1)) :=
  word_source (SetOne.Runs.term0788 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0809`. -/
def note0809 : List (ℕ × List ℤ) := [(2742018665267072344328, [2])]
/-- What this source stands for. -/
theorem source0809 (d : ℝ) : factorOf d note0809 * labelValue d SetOne.Runs.run0809.r_4 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 3) (hostDots 3) d (bare 2 [1, 0, 0, 2, 3, 2,
        3, 1] 7)) :=
  word_source (SetOne.Runs.term0809 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0491`. -/
def note0491 : List (ℕ × List ℤ) := [(2742000650870710345992, [2])]
/-- What this source stands for. -/
theorem source0491 (d : ℝ) : factorOf d note0491 * labelValue d SetOne.Runs.run0491.r_4 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 3) (hostDots 3) d (bare 2 [3, 1, 2, 3, 2, 0,
        0, 1] 1)) :=
  word_source (SetOne.Runs.term0491 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0473`. -/
def note0473 : List (ℕ × List ℤ) := [(2742000650869636604168, [2])]
/-- What this source stands for. -/
theorem source0473 (d : ℝ) : factorOf d note0473 * labelValue d SetOne.Runs.run0473.r_4 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 3) (hostDots 3) d (bare 2 [3, 1, 2, 3, 2, 0,
        0, 1] 7)) :=
  word_source (SetOne.Runs.term0473 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0457`. -/
def note0457 : List (ℕ × List ℤ) := [(2742000668462894293256, [2])]
/-- What this source stands for. -/
theorem source0457 (d : ℝ) : factorOf d note0457 * labelValue d SetTwo.Runs.run0457.r_4 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 3) (hostDots 3) d (bare 2 [0, 1, 0, 2, 2, 3,
        1, 3] 2)) :=
  word_source (SetTwo.Runs.term0457 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0469`. -/
def note0469 : List (ℕ × List ℤ) := [(2742018682860330033416, [2])]
/-- What this source stands for. -/
theorem source0469 (d : ℝ) : factorOf d note0469 * labelValue d SetTwo.Runs.run0469.r_4 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 3) (hostDots 3) d (bare 2 [0, 1, 0, 2, 2, 3,
        3, 1] 2)) :=
  word_source (SetTwo.Runs.term0469 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0414`. -/
def note0414 : List (ℕ × List ℤ) := [(2742018682860330033416, [2])]
/-- What this source stands for. -/
theorem source0414 (d : ℝ) : factorOf d note0414 * labelValue d SetTwo.Runs.run0414.r_4 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 3) (hostDots 3) d (bare 2 [0, 1, 0, 2, 2, 3,
        3, 1] 6)) :=
  word_source (SetTwo.Runs.term0414 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0458`. -/
def note0458 : List (ℕ × List ℤ) := [(2742000650871781990664, [2])]
/-- What this source stands for. -/
theorem source0458 (d : ℝ) : factorOf d note0458 * labelValue d SetTwo.Runs.run0458.r_8 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 3) (hostDots 3) d (bare 2 [0, 1, 0, 2, 3, 2,
        1, 3] 2)) :=
  word_source (SetTwo.Runs.term0458 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0403`. -/
def note0403 : List (ℕ × List ℤ) := [(2742000650871781990664, [2])]
/-- What this source stands for. -/
theorem source0403 (d : ℝ) : factorOf d note0403 * labelValue d SetTwo.Runs.run0403.r_11 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 3) (hostDots 3) d (bare 2 [0, 1, 0, 2, 3, 2,
        1, 3] 6)) :=
  word_source (SetTwo.Runs.term0403 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0470`. -/
def note0470 : List (ℕ × List ℤ) := [(2742018665269217730824, [2])]
/-- What this source stands for. -/
theorem source0470 (d : ℝ) : factorOf d note0470 * labelValue d SetTwo.Runs.run0470.r_4 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 3) (hostDots 3) d (bare 2 [0, 1, 0, 2, 3, 2,
        3, 1] 2)) :=
  word_source (SetTwo.Runs.term0470 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0417`. -/
def note0417 : List (ℕ × List ℤ) := [(2742018665270291472648, [2])]
/-- What this source stands for. -/
theorem source0417 (d : ℝ) : factorOf d note0417 * labelValue d SetTwo.Runs.run0417.r_6 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 3) (hostDots 3) d (bare 2 [0, 1, 0, 2, 3, 2,
        3, 1] 6)) :=
  word_source (SetTwo.Runs.term0417 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0817`. -/
def note0817 : List (ℕ × List ℤ) := [(2742018682859258388744, [2])]
/-- What this source stands for. -/
theorem source0817 (d : ℝ) : factorOf d note0817 * labelValue d SetTwo.Runs.run0817.r_4 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 3) (hostDots 3) d (bare 2 [1, 0, 0, 2, 2, 3,
        3, 1] 2)) :=
  word_source (SetTwo.Runs.term0817 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0818`. -/
def note0818 : List (ℕ × List ℤ) := [(2742018665268146086152, [2])]
/-- What this source stands for. -/
theorem source0818 (d : ℝ) : factorOf d note0818 * labelValue d SetTwo.Runs.run0818.r_4 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 3) (hostDots 3) d (bare 2 [1, 0, 0, 2, 3, 2,
        3, 1] 2)) :=
  word_source (SetTwo.Runs.term0818 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0810`. -/
def note0810 : List (ℕ × List ℤ) := [(2742018665268146086152, [2])]
/-- What this source stands for. -/
theorem source0810 (d : ℝ) : factorOf d note0810 * labelValue d SetTwo.Runs.run0810.r_4 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 3) (hostDots 3) d (bare 2 [1, 0, 0, 2, 3, 2,
        3, 1] 6)) :=
  word_source (SetTwo.Runs.term0810 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0535`. -/
def note0535 : List (ℕ × List ℤ) := [(2742000650870710345992, [2])]
/-- What this source stands for. -/
theorem source0535 (d : ℝ) : factorOf d note0535 * labelValue d SetTwo.Runs.run0535.r_4 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 3) (hostDots 3) d (bare 2 [3, 1, 2, 3, 2, 0,
        0, 1] 2)) :=
  word_source (SetTwo.Runs.term0535 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0474`. -/
def note0474 : List (ℕ × List ℤ) := [(2742000650871784087816, [2])]
/-- What this source stands for. -/
theorem source0474 (d : ℝ) : factorOf d note0474 * labelValue d SetTwo.Runs.run0474.r_6 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 3) (hostDots 3) d (bare 2 [3, 1, 2, 3, 2, 0,
        0, 1] 6)) :=
  word_source (SetTwo.Runs.term0474 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0402`. -/
def note0402 : List (ℕ × List ℤ) := [(2742000668463968035080, [1])]
/-- What this source stands for. -/
theorem source0402 (d : ℝ) : factorOf d note0402 * labelValue d SetFour.Runs.run0402.r_6 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 3) (hostDots 3) d (bare 1 [0, 1, 0, 2, 2, 3,
        1, 3] 4)) :=
  word_source (SetFour.Runs.term0402 d) (by decide +kernel) (c := 1) (by norm_num)

/-- The shift and the factor of the word with the run `run0415`. -/
def note0415 : List (ℕ × List ℤ) := [(2742018682860330033416, [2])]
/-- What this source stands for. -/
theorem source0415 (d : ℝ) : factorOf d note0415 * labelValue d SetFour.Runs.run0415.r_4 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 3) (hostDots 3) d (bare 2 [0, 1, 0, 2, 2, 3,
        3, 1] 4)) :=
  word_source (SetFour.Runs.term0415 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0404`. -/
def note0404 : List (ℕ × List ℤ) := [(2742000650871781990664, [2])]
/-- What this source stands for. -/
theorem source0404 (d : ℝ) : factorOf d note0404 * labelValue d SetFour.Runs.run0404.r_12 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 3) (hostDots 3) d (bare 2 [0, 1, 0, 2, 3, 2,
        1, 3] 4)) :=
  word_source (SetFour.Runs.term0404 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0418`. -/
def note0418 : List (ℕ × List ℤ) := [(2742018665270291472648, [2])]
/-- What this source stands for. -/
theorem source0418 (d : ℝ) : factorOf d note0418 * labelValue d SetFour.Runs.run0418.r_6 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 3) (hostDots 3) d (bare 2 [0, 1, 0, 2, 3, 2,
        3, 1] 4)) :=
  word_source (SetFour.Runs.term0418 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0808`. -/
def note0808 : List (ℕ × List ℤ) := [(2742018682860332130568, [1])]
/-- What this source stands for. -/
theorem source0808 (d : ℝ) : factorOf d note0808 * labelValue d SetFour.Runs.run0808.r_4 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 3) (hostDots 3) d (bare 1 [1, 0, 0, 2, 2, 3,
        3, 1] 4)) :=
  word_source (SetFour.Runs.term0808 d) (by decide +kernel) (c := 1) (by norm_num)

/-- The shift and the factor of the word with the run `run0811`. -/
def note0811 : List (ℕ × List ℤ) := [(2742018665268146086152, [2])]
/-- What this source stands for. -/
theorem source0811 (d : ℝ) : factorOf d note0811 * labelValue d SetFour.Runs.run0811.r_4 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 3) (hostDots 3) d (bare 2 [1, 0, 0, 2, 3, 2,
        3, 1] 4)) :=
  word_source (SetFour.Runs.term0811 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0475`. -/
def note0475 : List (ℕ × List ℤ) := [(2742000650870710345992, [2])]
/-- What this source stands for. -/
theorem source0475 (d : ℝ) : factorOf d note0475 * labelValue d SetFour.Runs.run0475.r_6 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 3) (hostDots 3) d (bare 2 [3, 1, 2, 3, 2, 0,
        0, 1] 4)) :=
  word_source (SetFour.Runs.term0475 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0405`. -/
def note0405 : List (ℕ × List ℤ) := [(2742000650871781990664, [2])]
/-- What this source stands for. -/
theorem source0405 (d : ℝ) : factorOf d note0405 * labelValue d SetFive.Runs.run0405.r_14 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 3) (hostDots 3) d (bare 2 [0, 1, 0, 2, 3, 2,
        1, 3] 5)) :=
  word_source (SetFive.Runs.term0405 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0420`. -/
def note0420 : List (ℕ × List ℤ) := [(2742018665270291472648, [2])]
/-- What this source stands for. -/
theorem source0420 (d : ℝ) : factorOf d note0420 * labelValue d SetFive.Runs.run0420.r_8 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 3) (hostDots 3) d (bare 2 [0, 1, 0, 2, 3, 2,
        3, 1] 5)) :=
  word_source (SetFive.Runs.term0420 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0813`. -/
def note0813 : List (ℕ × List ℤ) := [(2742018665268146086152, [2])]
/-- What this source stands for. -/
theorem source0813 (d : ℝ) : factorOf d note0813 * labelValue d SetFive.Runs.run0813.r_6 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 3) (hostDots 3) d (bare 2 [1, 0, 0, 2, 3, 2,
        3, 1] 5)) :=
  word_source (SetFive.Runs.term0813 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0541`. -/
def note0541 : List (ℕ × List ℤ) := [(2742000650870710345992, [2])]
/-- What this source stands for. -/
theorem source0541 (d : ℝ) : factorOf d note0541 * labelValue d SetFive.Runs.run0541.r_6 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 3) (hostDots 3) d (bare 2 [3, 1, 2, 3, 2, 0,
        0, 1] 3)) :=
  word_source (SetFive.Runs.term0541 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The registers with their shifts and factors, in the order of the blocks. -/
noncomputable def sources : Sources :=
  (0, note0428) ::
  (1, note0431) ::
  (2, note0413) ::
  (3, note0429) ::
  (4, note0391) ::
  (5, note0432) ::
  (6, note0416) ::
  (7, note0787) ::
  (8, note0788) ::
  (9, note0809) ::
  (10, note0491) ::
  (11, note0473) ::
  (12, note0457) ::
  (13, note0469) ::
  (14, note0414) ::
  (15, note0458) ::
  (16, note0403) ::
  (17, note0470) ::
  (18, note0417) ::
  (19, note0817) ::
  (20, note0818) ::
  (21, note0810) ::
  (22, note0535) ::
  (23, note0474) ::
  (24, note0402) ::
  (25, note0415) ::
  (26, note0404) ::
  (27, note0418) ::
  (28, note0808) ::
  (29, note0811) ::
  (30, note0475) ::
  (31, note0405) ::
  (32, note0420) ::
  (33, note0813) ::
  (34, note0541) :: []
/-- The claims of the registers hold. -/
theorem registers_ok : ((List.range 35).all fun j => okReg 32768 (sum.table.reg j)) = true := by
  decide +kernel
/-- The stored target has the right form. -/
theorem rows_ok : QED.FourLoop.LineTrace.PackedTest.okRows 17 102809 places targetChunks3 = true :=
    by decide +kernel
/-- The program adds the sources and subtracts the target. -/
theorem sum_ok : okHost (35 :: List.range 35) sum.parts 36
    (sources ++ [(35, [(0, [-((4 : ℕ) : ℤ)])])]) = true := by decide +kernel
/-- The blocks pass their tests. -/
theorem blocks_ok : blocks.all (Block.ok small) = true :=
  ok_word <|
  ok_word <|
  ok_word <|
  ok_word <|
  ok_word <|
  ok_word <|
  ok_word <|
  ok_word <|
  ok_word <|
  ok_word <|
  ok_word <|
  ok_word <|
  ok_word <|
  ok_word <|
  ok_word <|
  ok_word <|
  ok_word <|
  ok_word <|
  ok_word <|
  ok_word <|
  ok_word <|
  ok_word <|
  ok_word <|
  ok_word <|
  ok_word <|
  ok_word <|
  ok_word <|
  ok_word <|
  ok_word <|
  ok_word <|
  ok_word <|
  ok_word <|
  ok_word <|
  ok_word <|
  ok_word <| ok_nil
/-- What the sources stand for: a word, or a line of a long factor with the small products. -/
theorem sources_says (d : ℝ) : List.Forall₂ (Says d sum.table (16 * (4 : ℕ) : ℚ)) sources
    (blocks.flatMap (Block.values (hostPhotons 3) (hostDots 3) d small)) :=
  says_word (source0428 d) <|
  says_word (source0431 d) <|
  says_word (source0413 d) <|
  says_word (source0429 d) <|
  says_word (source0391 d) <|
  says_word (source0432 d) <|
  says_word (source0416 d) <|
  says_word (source0787 d) <|
  says_word (source0788 d) <|
  says_word (source0809 d) <|
  says_word (source0491 d) <|
  says_word (source0473 d) <|
  says_word (source0457 d) <|
  says_word (source0469 d) <|
  says_word (source0414 d) <|
  says_word (source0458 d) <|
  says_word (source0403 d) <|
  says_word (source0470 d) <|
  says_word (source0417 d) <|
  says_word (source0817 d) <|
  says_word (source0818 d) <|
  says_word (source0810 d) <|
  says_word (source0535 d) <|
  says_word (source0474 d) <|
  says_word (source0402 d) <|
  says_word (source0415 d) <|
  says_word (source0404 d) <|
  says_word (source0418 d) <|
  says_word (source0808 d) <|
  says_word (source0811 d) <|
  says_word (source0475 d) <|
  says_word (source0405 d) <|
  says_word (source0420 d) <|
  says_word (source0813 d) <|
  says_word (source0541 d) <| says_nil
/-- **The terms on the host 3 add up to the stored target.** -/
theorem sum_termLabels (d : ℝ) :
    ((otherFiveTerms.filter fun κ => κ.1 = 3).map fun κ => termLabels (hostPhotons κ.1)
        (hostDots κ.1) d κ.2).sum =
      targetOnHost hostLabels otherFiveTarget.coefficientsOf (fun _ => [1]) 3 d :=
  host_sum_blocks (B := otherFiveTarget) registers_ok (by norm_num) (t := 35) rfl rows_ok (e := 36)
      rfl
    sum.tested (m := 4) (by norm_num) sum_ok blocks_ok blocks_perm (sources_says d)
end

end QED.FourLoop.GroupV.OtherFive.Host3
