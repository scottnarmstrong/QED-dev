/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.TraceLabels.HostSources
public import QED.FourLoop.GroupV.SetFive.Runs.Terms03
public import QED.FourLoop.GroupV.SetFive.Runs.Terms04
public import QED.FourLoop.GroupV.SetFive.Runs.Terms05
public import QED.FourLoop.GroupV.SetFive.Runs.Terms06
public import QED.FourLoop.GroupV.SetOne.Runs.Terms04
public import QED.FourLoop.GroupV.SetOne.Runs.Terms05
public import QED.FourLoop.GroupV.SetOne.Runs.Terms06
public import QED.FourLoop.GroupV.SetOne.Runs.Terms07
public import QED.FourLoop.GroupV.SetOne.Runs.Terms08
public import QED.FourLoop.GroupV.SetSix.Runs.Terms01
public import QED.FourLoop.GroupV.SetSix.Runs.Terms02
public import QED.FourLoop.GroupV.SetTwo.Runs.Terms04
public import QED.FourLoop.GroupV.SetTwo.Runs.Terms05
public import QED.FourLoop.GroupV.SetTwo.Runs.Terms06
public import QED.FourLoop.GroupV.SetTwo.Runs.Terms07
public import QED.FourLoop.GroupV.SetTwo.Runs.Terms08
public import QED.FourLoop.GroupV.OtherFive.Host13.Program
public import QED.FourLoop.GroupV.OtherFiveSetsValue
public import QED.FourLoop.GroupV.TraceLabels.Places
public import QED.FourLoop.GroupV.OtherFive.Target

/-!
# The sum over the host 13

`blocks_perm`: the words are the terms on the host; `source..`: what each source stands for;
`sum_termLabels`: **the terms on the host 13 add up to the stored target**. Written by a program.
-/

@[expose] public section

open QED.DimReg QED.DimReg.GaussCert
open QED.FourLoop.LineTrace.PackedSound QED.FourLoop.LineTrace.PackedSound.Groups
open QED.FourLoop.GroupV QED.FourLoop.GroupV.TraceLabels
open QED.FourLoop.GroupV.Word hiding Point

namespace QED.FourLoop.GroupV.OtherFive.Host13
noncomputable section

/-- The words, then the products, those with the same long factor together. -/
noncomputable def blocks : List Block := [
  .word (bare 2 [0, 1, 2, 3, 0, 3, 2, 1] 1),
  .word (bare 2 [0, 1, 2, 3, 0, 3, 2, 1] 7),
  .word (bare 2 [1, 0, 2, 3, 0, 3, 2, 1] 1),
  .word (bare 2 [1, 0, 2, 3, 0, 3, 2, 1] 7),
  .word (bare 2 [0, 1, 2, 3, 3, 0, 2, 1] 1),
  .word (bare 2 [0, 1, 2, 3, 3, 0, 2, 1] 7),
  .word (bare 2 [1, 0, 2, 3, 3, 0, 2, 1] 1),
  .word (bare 2 [0, 1, 2, 3, 0, 3, 2, 1] 2),
  .word (bare 2 [0, 1, 2, 3, 0, 3, 2, 1] 6),
  .word (bare 2 [1, 0, 2, 3, 0, 3, 2, 1] 2),
  .word (bare 2 [1, 0, 2, 3, 0, 3, 2, 1] 6),
  .word (bare 2 [0, 1, 2, 3, 3, 0, 2, 1] 2),
  .word (bare 2 [0, 1, 2, 3, 3, 0, 2, 1] 6),
  .word (bare 2 [1, 0, 2, 3, 3, 0, 2, 1] 2),
  .word (bare 2 [0, 1, 2, 3, 0, 3, 2, 1] 3),
  .word (bare 2 [0, 1, 2, 3, 0, 3, 2, 1] 5),
  .word (bare 2 [1, 0, 2, 3, 0, 3, 2, 1] 3),
  .word (bare 2 [1, 0, 2, 3, 0, 3, 2, 1] 5),
  .word (bare 2 [0, 1, 2, 3, 3, 0, 2, 1] 3),
  .word (bare 2 [0, 1, 2, 3, 3, 0, 2, 1] 5),
  .word (bare 2 [1, 0, 2, 3, 3, 0, 2, 1] 3),
  .word (bare 2 [0, 1, 2, 3, 0, 3, 2, 1] 4),
  .word (bare 2 [1, 0, 2, 3, 0, 3, 2, 1] 4),
  .word (bare 2 [0, 1, 2, 3, 3, 0, 2, 1] 4),
  .word (bare 1 [1, 0, 2, 3, 3, 0, 2, 1] 4)]

/-- **These are the terms of the sets 1, 2, 4, 5 and 6 on the host 13.** -/
theorem blocks_perm : ((otherFiveTerms.filter fun κ => κ.1 = 13).map Prod.snd).Perm (blocks.flatMap
    Block.terms) := by
  decide +kernel

/-- The host has words only, no product. -/
noncomputable def small : List SmallFactor := []
theorem small_holds (d : ℝ) : ∀ s ∈ small, s.Holds (hostPhotons 13) (hostDots 13) d := holds_nil

/-- The shift and the factor of the word with the run `run0561`. -/
def note0561 : List (ℕ × List ℤ) := [(2742000650871781990664, [2])]
/-- What this source stands for. -/
theorem source0561 (d : ℝ) : factorOf d note0561 * labelValue d SetOne.Runs.run0561.r_8 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 13) (hostDots 13) d (bare 2 [0, 1, 2, 3, 0, 3,
        2, 1] 1)) :=
  word_source (SetOne.Runs.term0561 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0545`. -/
def note0545 : List (ℕ × List ℤ) := [(2742000650871781990664, [2])]
/-- What this source stands for. -/
theorem source0545 (d : ℝ) : factorOf d note0545 * labelValue d SetOne.Runs.run0545.r_9 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 13) (hostDots 13) d (bare 2 [0, 1, 2, 3, 0, 3,
        2, 1] 7)) :=
  word_source (SetOne.Runs.term0545 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0795`. -/
def note0795 : List (ℕ × List ℤ) := [(2741982636473274605832, [2])]
/-- What this source stands for. -/
theorem source0795 (d : ℝ) : factorOf d note0795 * labelValue d SetOne.Runs.run0795.r_6 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 13) (hostDots 13) d (bare 2 [1, 0, 2, 3, 0, 3,
        2, 1] 1)) :=
  word_source (SetOne.Runs.term0795 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0842`. -/
def note0842 : List (ℕ × List ℤ) := [(2741982636473274605832, [2])]
/-- What this source stands for. -/
theorem source0842 (d : ℝ) : factorOf d note0842 * labelValue d SetOne.Runs.run0842.r_6 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 13) (hostDots 13) d (bare 2 [1, 0, 2, 3, 0, 3,
        2, 1] 7)) :=
  word_source (SetOne.Runs.term0842 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0633`. -/
def note0633 : List (ℕ × List ℤ) := [(2742000668462894293256, [2])]
/-- What this source stands for. -/
theorem source0633 (d : ℝ) : factorOf d note0633 * labelValue d SetOne.Runs.run0633.r_4 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 13) (hostDots 13) d (bare 2 [0, 1, 2, 3, 3, 0,
        2, 1] 1)) :=
  word_source (SetOne.Runs.term0633 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0617`. -/
def note0617 : List (ℕ × List ℤ) := [(2742000668462894293256, [2])]
/-- What this source stands for. -/
theorem source0617 (d : ℝ) : factorOf d note0617 * labelValue d SetOne.Runs.run0617.r_4 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 13) (hostDots 13) d (bare 2 [0, 1, 2, 3, 3, 0,
        2, 1] 7)) :=
  word_source (SetOne.Runs.term0617 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0798`. -/
def note0798 : List (ℕ × List ℤ) := [(2741982654064386908424, [2])]
/-- What this source stands for. -/
theorem source0798 (d : ℝ) : factorOf d note0798 * labelValue d SetOne.Runs.run0798.r_4 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 13) (hostDots 13) d (bare 2 [1, 0, 2, 3, 3, 0,
        2, 1] 1)) :=
  word_source (SetOne.Runs.term0798 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0609`. -/
def note0609 : List (ℕ × List ℤ) := [(2742000650871781990664, [2])]
/-- What this source stands for. -/
theorem source0609 (d : ℝ) : factorOf d note0609 * labelValue d SetTwo.Runs.run0609.r_13 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 13) (hostDots 13) d (bare 2 [0, 1, 2, 3, 0, 3,
        2, 1] 2)) :=
  word_source (SetTwo.Runs.term0609 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0548`. -/
def note0548 : List (ℕ × List ℤ) := [(2742000650871781990664, [2])]
/-- What this source stands for. -/
theorem source0548 (d : ℝ) : factorOf d note0548 * labelValue d SetTwo.Runs.run0548.r_14 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 13) (hostDots 13) d (bare 2 [0, 1, 2, 3, 0, 3,
        2, 1] 6)) :=
  word_source (SetTwo.Runs.term0548 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0849`. -/
def note0849 : List (ℕ × List ℤ) := [(2742000650871784087816, [2])]
/-- What this source stands for. -/
theorem source0849 (d : ℝ) : factorOf d note0849 * labelValue d SetTwo.Runs.run0849.r_11 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 13) (hostDots 13) d (bare 2 [1, 0, 2, 3, 0, 3,
        2, 1] 2)) :=
  word_source (SetTwo.Runs.term0849 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0845`. -/
def note0845 : List (ℕ × List ℤ) := [(2742000650871784087816, [2])]
/-- What this source stands for. -/
theorem source0845 (d : ℝ) : factorOf d note0845 * labelValue d SetTwo.Runs.run0845.r_8 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 13) (hostDots 13) d (bare 2 [1, 0, 2, 3, 0, 3,
        2, 1] 6)) :=
  word_source (SetTwo.Runs.term0845 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0684`. -/
def note0684 : List (ℕ × List ℤ) := [(2742000668462894293256, [2])]
/-- What this source stands for. -/
theorem source0684 (d : ℝ) : factorOf d note0684 * labelValue d SetTwo.Runs.run0684.r_6 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 13) (hostDots 13) d (bare 2 [0, 1, 2, 3, 3, 0,
        2, 1] 2)) :=
  word_source (SetTwo.Runs.term0684 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0620`. -/
def note0620 : List (ℕ × List ℤ) := [(2742000668462894293256, [2])]
/-- What this source stands for. -/
theorem source0620 (d : ℝ) : factorOf d note0620 * labelValue d SetTwo.Runs.run0620.r_8 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 13) (hostDots 13) d (bare 2 [0, 1, 2, 3, 3, 0,
        2, 1] 6)) :=
  word_source (SetTwo.Runs.term0620 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0864`. -/
def note0864 : List (ℕ × List ℤ) := [(2742000668462896390408, [2])]
/-- What this source stands for. -/
theorem source0864 (d : ℝ) : factorOf d note0864 * labelValue d SetTwo.Runs.run0864.r_4 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 13) (hostDots 13) d (bare 2 [1, 0, 2, 3, 3, 0,
        2, 1] 2)) :=
  word_source (SetTwo.Runs.term0864 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0619`. -/
def note0619 : List (ℕ × List ℤ) := [(2742000650871781990664, [2])]
/-- What this source stands for. -/
theorem source0619 (d : ℝ) : factorOf d note0619 * labelValue d SetFive.Runs.run0619.r_14 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 13) (hostDots 13) d (bare 2 [0, 1, 2, 3, 0, 3,
        2, 1] 3)) :=
  word_source (SetFive.Runs.term0619 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0549`. -/
def note0549 : List (ℕ × List ℤ) := [(2742000650871781990664, [2])]
/-- What this source stands for. -/
theorem source0549 (d : ℝ) : factorOf d note0549 * labelValue d SetFive.Runs.run0549.r_18 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 13) (hostDots 13) d (bare 2 [0, 1, 2, 3, 0, 3,
        2, 1] 5)) :=
  word_source (SetFive.Runs.term0549 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0859`. -/
def note0859 : List (ℕ × List ℤ) := [(2742000650871784087816, [2])]
/-- What this source stands for. -/
theorem source0859 (d : ℝ) : factorOf d note0859 * labelValue d SetFive.Runs.run0859.r_13 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 13) (hostDots 13) d (bare 2 [1, 0, 2, 3, 0, 3,
        2, 1] 3)) :=
  word_source (SetFive.Runs.term0859 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0846`. -/
def note0846 : List (ℕ × List ℤ) := [(2742000650871784087816, [2])]
/-- What this source stands for. -/
theorem source0846 (d : ℝ) : factorOf d note0846 * labelValue d SetFive.Runs.run0846.r_12 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 13) (hostDots 13) d (bare 2 [1, 0, 2, 3, 0, 3,
        2, 1] 5)) :=
  word_source (SetFive.Runs.term0846 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0694`. -/
def note0694 : List (ℕ × List ℤ) := [(2742000668461820551432, [2])]
/-- What this source stands for. -/
theorem source0694 (d : ℝ) : factorOf d note0694 * labelValue d SetFive.Runs.run0694.r_6 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 13) (hostDots 13) d (bare 2 [0, 1, 2, 3, 3, 0,
        2, 1] 3)) :=
  word_source (SetFive.Runs.term0694 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0695`. -/
def note0695 : List (ℕ × List ℤ) := [(2742000668461820551432, [2])]
/-- What this source stands for. -/
theorem source0695 (d : ℝ) : factorOf d note0695 * labelValue d SetFive.Runs.run0695.r_6 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 13) (hostDots 13) d (bare 2 [0, 1, 2, 3, 3, 0,
        2, 1] 5)) :=
  word_source (SetFive.Runs.term0695 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0874`. -/
def note0874 : List (ℕ × List ℤ) := [(2742000668461822648584, [2])]
/-- What this source stands for. -/
theorem source0874 (d : ℝ) : factorOf d note0874 * labelValue d SetFive.Runs.run0874.r_6 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 13) (hostDots 13) d (bare 2 [1, 0, 2, 3, 3, 0,
        2, 1] 3)) :=
  word_source (SetFive.Runs.term0874 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0621`. -/
def note0621 : List (ℕ × List ℤ) := [(2742000650871781990664, [2])]
/-- What this source stands for. -/
theorem source0621 (d : ℝ) : factorOf d note0621 * labelValue d SetSix.Runs.run0621.r_17 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 13) (hostDots 13) d (bare 2 [0, 1, 2, 3, 0, 3,
        2, 1] 4)) :=
  word_source (SetSix.Runs.term0621 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0861`. -/
def note0861 : List (ℕ × List ℤ) := [(2742000650871784087816, [2])]
/-- What this source stands for. -/
theorem source0861 (d : ℝ) : factorOf d note0861 * labelValue d SetSix.Runs.run0861.r_14 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 13) (hostDots 13) d (bare 2 [1, 0, 2, 3, 0, 3,
        2, 1] 4)) :=
  word_source (SetSix.Runs.term0861 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0696`. -/
def note0696 : List (ℕ × List ℤ) := [(2742000668463968035080, [2])]
/-- What this source stands for. -/
theorem source0696 (d : ℝ) : factorOf d note0696 * labelValue d SetSix.Runs.run0696.r_13 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 13) (hostDots 13) d (bare 2 [0, 1, 2, 3, 3, 0,
        2, 1] 4)) :=
  word_source (SetSix.Runs.term0696 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0876`. -/
def note0876 : List (ℕ × List ℤ) := [(2742000668463970132232, [1])]
/-- What this source stands for. -/
theorem source0876 (d : ℝ) : factorOf d note0876 * labelValue d SetSix.Runs.run0876.r_10 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 13) (hostDots 13) d (bare 1 [1, 0, 2, 3, 3, 0,
        2, 1] 4)) :=
  word_source (SetSix.Runs.term0876 d) (by decide +kernel) (c := 1) (by norm_num)

/-- The registers with their shifts and factors, in the order of the blocks. -/
noncomputable def sources : Sources :=
  (0, note0561) ::
  (1, note0545) ::
  (2, note0795) ::
  (3, note0842) ::
  (4, note0633) ::
  (5, note0617) ::
  (6, note0798) ::
  (7, note0609) ::
  (8, note0548) ::
  (9, note0849) ::
  (10, note0845) ::
  (11, note0684) ::
  (12, note0620) ::
  (13, note0864) ::
  (14, note0619) ::
  (15, note0549) ::
  (16, note0859) ::
  (17, note0846) ::
  (18, note0694) ::
  (19, note0695) ::
  (20, note0874) ::
  (21, note0621) ::
  (22, note0861) ::
  (23, note0696) ::
  (24, note0876) :: []
/-- The claims of the registers hold. -/
theorem registers_ok : ((List.range 25).all fun j => okReg 65536 (sum.table.reg j)) = true := by
  decide +kernel
/-- The stored target has the right form. -/
theorem rows_ok : QED.FourLoop.LineTrace.PackedTest.okRows 17 116664 places targetChunks13 = true :=
    by decide +kernel
/-- The program adds the sources and subtracts the target. -/
theorem sum_ok : okHost (25 :: List.range 25) sum.parts 26
    (sources ++ [(25, [(0, [-((4 : ℕ) : ℤ)])])]) = true := by decide +kernel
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
  ok_word <| ok_nil
/-- What the sources stand for: a word, or a line of a long factor with the small products. -/
theorem sources_says (d : ℝ) : List.Forall₂ (Says d sum.table (16 * (4 : ℕ) : ℚ)) sources
    (blocks.flatMap (Block.values (hostPhotons 13) (hostDots 13) d small)) :=
  says_word (source0561 d) <|
  says_word (source0545 d) <|
  says_word (source0795 d) <|
  says_word (source0842 d) <|
  says_word (source0633 d) <|
  says_word (source0617 d) <|
  says_word (source0798 d) <|
  says_word (source0609 d) <|
  says_word (source0548 d) <|
  says_word (source0849 d) <|
  says_word (source0845 d) <|
  says_word (source0684 d) <|
  says_word (source0620 d) <|
  says_word (source0864 d) <|
  says_word (source0619 d) <|
  says_word (source0549 d) <|
  says_word (source0859 d) <|
  says_word (source0846 d) <|
  says_word (source0694 d) <|
  says_word (source0695 d) <|
  says_word (source0874 d) <|
  says_word (source0621 d) <|
  says_word (source0861 d) <|
  says_word (source0696 d) <|
  says_word (source0876 d) <| says_nil
/-- **The terms on the host 13 add up to the stored target.** -/
theorem sum_termLabels (d : ℝ) :
    ((otherFiveTerms.filter fun κ => κ.1 = 13).map fun κ => termLabels (hostPhotons κ.1)
        (hostDots κ.1) d κ.2).sum =
      targetOnHost hostLabels otherFiveTarget.coefficientsOf (fun _ => [1]) 13 d :=
  host_sum_blocks (B := otherFiveTarget) registers_ok (by norm_num) (t := 25) rfl rows_ok (e := 26)
      rfl
    sum.tested (m := 4) (by norm_num) sum_ok blocks_ok blocks_perm (sources_says d)
end

end QED.FourLoop.GroupV.OtherFive.Host13
