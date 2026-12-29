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
public import QED.FourLoop.GroupV.SetFive.Runs.Terms06
public import QED.FourLoop.GroupV.SetFour.Runs.Terms02
public import QED.FourLoop.GroupV.SetFour.Runs.Terms03
public import QED.FourLoop.GroupV.SetOne.Runs.Terms02
public import QED.FourLoop.GroupV.SetOne.Runs.Terms03
public import QED.FourLoop.GroupV.SetOne.Runs.Terms07
public import QED.FourLoop.GroupV.SetOne.Runs.Terms08
public import QED.FourLoop.GroupV.SetTwo.Runs.Terms02
public import QED.FourLoop.GroupV.SetTwo.Runs.Terms03
public import QED.FourLoop.GroupV.SetTwo.Runs.Terms04
public import QED.FourLoop.GroupV.SetTwo.Runs.Terms07
public import QED.FourLoop.GroupV.SetTwo.Runs.Terms08
public import QED.FourLoop.GroupV.OtherFive.Host5.Program
public import QED.FourLoop.GroupV.OtherFiveSetsValue
public import QED.FourLoop.GroupV.TraceLabels.Places
public import QED.FourLoop.GroupV.OtherFive.Target

/-!
# The sum over the host 5

`blocks_perm`: the words are the terms on the host; `source..`: what each source stands for;
`sum_termLabels`: **the terms on the host 5 add up to the stored target**. Written by a program.
-/

@[expose] public section

open QED.DimReg QED.DimReg.GaussCert
open QED.FourLoop.LineTrace.PackedSound QED.FourLoop.LineTrace.PackedSound.Groups
open QED.FourLoop.GroupV QED.FourLoop.GroupV.TraceLabels
open QED.FourLoop.GroupV.Word hiding Point

namespace QED.FourLoop.GroupV.OtherFive.Host5
noncomputable section

/-- The words, then the products, those with the same long factor together. -/
noncomputable def blocks : List Block := [
  .word (bare 2 [0, 1, 2, 0, 3, 1, 3, 2] 1),
  .word (bare 2 [0, 1, 2, 0, 3, 1, 3, 2] 7),
  .word (bare 2 [0, 1, 2, 0, 3, 3, 1, 2] 1),
  .word (bare 2 [0, 1, 2, 0, 3, 3, 1, 2] 7),
  .word (bare 2 [2, 3, 1, 3, 0, 0, 1, 2] 1),
  .word (bare 2 [2, 3, 1, 3, 0, 0, 1, 2] 7),
  .word (bare 2 [2, 1, 0, 0, 3, 3, 1, 2] 1),
  .word (bare 2 [0, 1, 2, 0, 3, 1, 3, 2] 2),
  .word (bare 2 [0, 1, 2, 0, 3, 1, 3, 2] 6),
  .word (bare 2 [0, 1, 2, 0, 3, 3, 1, 2] 2),
  .word (bare 2 [0, 1, 2, 0, 3, 3, 1, 2] 6),
  .word (bare 2 [2, 3, 1, 3, 0, 0, 1, 2] 2),
  .word (bare 2 [2, 3, 1, 3, 0, 0, 1, 2] 6),
  .word (bare 2 [2, 1, 0, 0, 3, 3, 1, 2] 2),
  .word (bare 2 [0, 1, 2, 0, 3, 1, 3, 2] 4),
  .word (bare 2 [0, 1, 2, 0, 3, 3, 1, 2] 4),
  .word (bare 2 [2, 3, 1, 3, 0, 0, 1, 2] 4),
  .word (bare 1 [2, 1, 0, 0, 3, 3, 1, 2] 4),
  .word (bare 2 [0, 1, 2, 0, 3, 1, 3, 2] 3),
  .word (bare 2 [0, 1, 2, 0, 3, 1, 3, 2] 5),
  .word (bare 2 [0, 1, 2, 0, 3, 3, 1, 2] 3),
  .word (bare 2 [0, 1, 2, 0, 3, 3, 1, 2] 5),
  .word (bare 2 [2, 3, 1, 3, 0, 0, 1, 2] 3),
  .word (bare 2 [2, 3, 1, 3, 0, 0, 1, 2] 5),
  .word (bare 2 [2, 1, 0, 0, 3, 3, 1, 2] 3)]

/-- **These are the terms of the sets 1, 2, 4, 5 and 6 on the host 5.** -/
theorem blocks_perm : ((otherFiveTerms.filter fun κ => κ.1 = 5).map Prod.snd).Perm (blocks.flatMap
    Block.terms) := by
  decide +kernel

/-- The host has words only, no product. -/
noncomputable def small : List SmallFactor := []
theorem small_holds (d : ℝ) : ∀ s ∈ small, s.Holds (hostPhotons 5) (hostDots 5) d := holds_nil

/-- The shift and the factor of the word with the run `run0487`. -/
def note0487 : List (ℕ × List ℤ) := [(2742000650871781990664, [2])]
/-- What this source stands for. -/
theorem source0487 (d : ℝ) : factorOf d note0487 * labelValue d SetOne.Runs.run0487.r_12 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 5) (hostDots 5) d (bare 2 [0, 1, 2, 0, 3, 1,
        3, 2] 1)) :=
  word_source (SetOne.Runs.term0487 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0446`. -/
def note0446 : List (ℕ × List ℤ) := [(2742000650871781990664, [2])]
/-- What this source stands for. -/
theorem source0446 (d : ℝ) : factorOf d note0446 * labelValue d SetOne.Runs.run0446.r_11 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 5) (hostDots 5) d (bare 2 [0, 1, 2, 0, 3, 1,
        3, 2] 7)) :=
  word_source (SetOne.Runs.term0446 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0490`. -/
def note0490 : List (ℕ × List ℤ) := [(2742001213787375673608, [2])]
/-- What this source stands for. -/
theorem source0490 (d : ℝ) : factorOf d note0490 * labelValue d SetOne.Runs.run0490.r_4 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 5) (hostDots 5) d (bare 2 [0, 1, 2, 0, 3, 3,
        1, 2] 1)) :=
  word_source (SetOne.Runs.term0490 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0455`. -/
def note0455 : List (ℕ × List ℤ) := [(2742001213787375673608, [2])]
/-- What this source stands for. -/
theorem source0455 (d : ℝ) : factorOf d note0455 * labelValue d SetOne.Runs.run0455.r_4 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 5) (hostDots 5) d (bare 2 [0, 1, 2, 0, 3, 3,
        1, 2] 7)) :=
  word_source (SetOne.Runs.term0455 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0792`. -/
def note0792 : List (ℕ × List ℤ) := [(2741982636438981976328, [2])]
/-- What this source stands for. -/
theorem source0792 (d : ℝ) : factorOf d note0792 * labelValue d SetOne.Runs.run0792.r_4 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 5) (hostDots 5) d (bare 2 [2, 3, 1, 3, 0, 0,
        1, 2] 1)) :=
  word_source (SetOne.Runs.term0792 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0827`. -/
def note0827 : List (ℕ × List ℤ) := [(2741982636438981976328, [2])]
/-- What this source stands for. -/
theorem source0827 (d : ℝ) : factorOf d note0827 * labelValue d SetOne.Runs.run0827.r_4 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 5) (hostDots 5) d (bare 2 [2, 3, 1, 3, 0, 0,
        1, 2] 7)) :=
  word_source (SetOne.Runs.term0827 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0799`. -/
def note0799 : List (ℕ × List ℤ) := [(2741983199354575659272, [2])]
/-- What this source stands for. -/
theorem source0799 (d : ℝ) : factorOf d note0799 * labelValue d SetOne.Runs.run0799.r_4 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 5) (hostDots 5) d (bare 2 [2, 1, 0, 0, 3, 3,
        1, 2] 1)) :=
  word_source (SetOne.Runs.term0799 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0515`. -/
def note0515 : List (ℕ × List ℤ) := [(2742000650871781990664, [2])]
/-- What this source stands for. -/
theorem source0515 (d : ℝ) : factorOf d note0515 * labelValue d SetTwo.Runs.run0515.r_14 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 5) (hostDots 5) d (bare 2 [0, 1, 2, 0, 3, 1,
        3, 2] 2)) :=
  word_source (SetTwo.Runs.term0515 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0447`. -/
def note0447 : List (ℕ × List ℤ) := [(2742000650871781990664, [2])]
/-- What this source stands for. -/
theorem source0447 (d : ℝ) : factorOf d note0447 * labelValue d SetTwo.Runs.run0447.r_18 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 5) (hostDots 5) d (bare 2 [0, 1, 2, 0, 3, 1,
        3, 2] 6)) :=
  word_source (SetTwo.Runs.term0447 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0525`. -/
def note0525 : List (ℕ × List ℤ) := [(2742001213787375673608, [2])]
/-- What this source stands for. -/
theorem source0525 (d : ℝ) : factorOf d note0525 * labelValue d SetTwo.Runs.run0525.r_6 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 5) (hostDots 5) d (bare 2 [0, 1, 2, 0, 3, 3,
        1, 2] 2)) :=
  word_source (SetTwo.Runs.term0525 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0467`. -/
def note0467 : List (ℕ × List ℤ) := [(2742001213753015935240, [2])]
/-- What this source stands for. -/
theorem source0467 (d : ℝ) : factorOf d note0467 * labelValue d SetTwo.Runs.run0467.r_6 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 5) (hostDots 5) d (bare 2 [0, 1, 2, 0, 3, 3,
        1, 2] 6)) :=
  word_source (SetTwo.Runs.term0467 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0834`. -/
def note0834 : List (ℕ × List ℤ) := [(2742000650837491458312, [2])]
/-- What this source stands for. -/
theorem source0834 (d : ℝ) : factorOf d note0834 * labelValue d SetTwo.Runs.run0834.r_4 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 5) (hostDots 5) d (bare 2 [2, 3, 1, 3, 0, 0,
        1, 2] 2)) :=
  word_source (SetTwo.Runs.term0834 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0830`. -/
def note0830 : List (ℕ × List ℤ) := [(2742000650803131719944, [2])]
/-- What this source stands for. -/
theorem source0830 (d : ℝ) : factorOf d note0830 * labelValue d SetTwo.Runs.run0830.r_4 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 5) (hostDots 5) d (bare 2 [2, 3, 1, 3, 0, 0,
        1, 2] 6)) :=
  word_source (SetTwo.Runs.term0830 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0877`. -/
def note0877 : List (ℕ × List ℤ) := [(2742001213718725402888, [2])]
/-- What this source stands for. -/
theorem source0877 (d : ℝ) : factorOf d note0877 * labelValue d SetTwo.Runs.run0877.r_4 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 5) (hostDots 5) d (bare 2 [2, 1, 0, 0, 3, 3,
        1, 2] 2)) :=
  word_source (SetTwo.Runs.term0877 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0454`. -/
def note0454 : List (ℕ × List ℤ) := [(2742000650871781990664, [2])]
/-- What this source stands for. -/
theorem source0454 (d : ℝ) : factorOf d note0454 * labelValue d SetFour.Runs.run0454.r_15 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 5) (hostDots 5) d (bare 2 [0, 1, 2, 0, 3, 1,
        3, 2] 4)) :=
  word_source (SetFour.Runs.term0454 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0466`. -/
def note0466 : List (ℕ × List ℤ) := [(2742001213753015935240, [2])]
/-- What this source stands for. -/
theorem source0466 (d : ℝ) : factorOf d note0466 * labelValue d SetFour.Runs.run0466.r_6 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 5) (hostDots 5) d (bare 2 [0, 1, 2, 0, 3, 3,
        1, 2] 4)) :=
  word_source (SetFour.Runs.term0466 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0829`. -/
def note0829 : List (ℕ × List ℤ) := [(2742000650803131719944, [2])]
/-- What this source stands for. -/
theorem source0829 (d : ℝ) : factorOf d note0829 * labelValue d SetFour.Runs.run0829.r_4 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 5) (hostDots 5) d (bare 2 [2, 3, 1, 3, 0, 0,
        1, 2] 4)) :=
  word_source (SetFour.Runs.term0829 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0880`. -/
def note0880 : List (ℕ × List ℤ) := [(2742001213753085141256, [1])]
/-- What this source stands for. -/
theorem source0880 (d : ℝ) : factorOf d note0880 * labelValue d SetFour.Runs.run0880.r_4 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 5) (hostDots 5) d (bare 1 [2, 1, 0, 0, 3, 3,
        1, 2] 4)) :=
  word_source (SetFour.Runs.term0880 d) (by decide +kernel) (c := 1) (by norm_num)

/-- The shift and the factor of the word with the run `run0520`. -/
def note0520 : List (ℕ × List ℤ) := [(2742000650871781990664, [2])]
/-- What this source stands for. -/
theorem source0520 (d : ℝ) : factorOf d note0520 * labelValue d SetFive.Runs.run0520.r_15 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 5) (hostDots 5) d (bare 2 [0, 1, 2, 0, 3, 1,
        3, 2] 3)) :=
  word_source (SetFive.Runs.term0520 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0456`. -/
def note0456 : List (ℕ × List ℤ) := [(2742000650871781990664, [2])]
/-- What this source stands for. -/
theorem source0456 (d : ℝ) : factorOf d note0456 * labelValue d SetFive.Runs.run0456.r_20 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 5) (hostDots 5) d (bare 2 [0, 1, 2, 0, 3, 1,
        3, 2] 5)) :=
  word_source (SetFive.Runs.term0456 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0532`. -/
def note0532 : List (ℕ × List ℤ) := [(2742001213787375673608, [2])]
/-- What this source stands for. -/
theorem source0532 (d : ℝ) : factorOf d note0532 * labelValue d SetFive.Runs.run0532.r_8 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 5) (hostDots 5) d (bare 2 [0, 1, 2, 0, 3, 3,
        1, 2] 3)) :=
  word_source (SetFive.Runs.term0532 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0468`. -/
def note0468 : List (ℕ × List ℤ) := [(2742001213821735411976, [2])]
/-- What this source stands for. -/
theorem source0468 (d : ℝ) : factorOf d note0468 * labelValue d SetFive.Runs.run0468.r_13 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 5) (hostDots 5) d (bare 2 [0, 1, 2, 0, 3, 3,
        1, 2] 5)) :=
  word_source (SetFive.Runs.term0468 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0844`. -/
def note0844 : List (ℕ × List ℤ) := [(2742000650837491458312, [2])]
/-- What this source stands for. -/
theorem source0844 (d : ℝ) : factorOf d note0844 * labelValue d SetFive.Runs.run0844.r_6 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 5) (hostDots 5) d (bare 2 [2, 3, 1, 3, 0, 0,
        1, 2] 3)) :=
  word_source (SetFive.Runs.term0844 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0831`. -/
def note0831 : List (ℕ × List ℤ) := [(2742000650871851196680, [2])]
/-- What this source stands for. -/
theorem source0831 (d : ℝ) : factorOf d note0831 * labelValue d SetFive.Runs.run0831.r_8 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 5) (hostDots 5) d (bare 2 [2, 3, 1, 3, 0, 0,
        1, 2] 5)) :=
  word_source (SetFive.Runs.term0831 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0883`. -/
def note0883 : List (ℕ × List ℤ) := [(2742001213753085141256, [2])]
/-- What this source stands for. -/
theorem source0883 (d : ℝ) : factorOf d note0883 * labelValue d SetFive.Runs.run0883.r_4 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 5) (hostDots 5) d (bare 2 [2, 1, 0, 0, 3, 3,
        1, 2] 3)) :=
  word_source (SetFive.Runs.term0883 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The registers with their shifts and factors, in the order of the blocks. -/
noncomputable def sources : Sources :=
  (0, note0487) ::
  (1, note0446) ::
  (2, note0490) ::
  (3, note0455) ::
  (4, note0792) ::
  (5, note0827) ::
  (6, note0799) ::
  (7, note0515) ::
  (8, note0447) ::
  (9, note0525) ::
  (10, note0467) ::
  (11, note0834) ::
  (12, note0830) ::
  (13, note0877) ::
  (14, note0454) ::
  (15, note0466) ::
  (16, note0829) ::
  (17, note0880) ::
  (18, note0520) ::
  (19, note0456) ::
  (20, note0532) ::
  (21, note0468) ::
  (22, note0844) ::
  (23, note0831) ::
  (24, note0883) :: []
/-- The claims of the registers hold. -/
theorem registers_ok : ((List.range 25).all fun j => okReg 65536 (sum.table.reg j)) = true := by
  decide +kernel
/-- The stored target has the right form. -/
theorem rows_ok : QED.FourLoop.LineTrace.PackedTest.okRows 18 142274 places targetChunks5 = true :=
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
    (blocks.flatMap (Block.values (hostPhotons 5) (hostDots 5) d small)) :=
  says_word (source0487 d) <|
  says_word (source0446 d) <|
  says_word (source0490 d) <|
  says_word (source0455 d) <|
  says_word (source0792 d) <|
  says_word (source0827 d) <|
  says_word (source0799 d) <|
  says_word (source0515 d) <|
  says_word (source0447 d) <|
  says_word (source0525 d) <|
  says_word (source0467 d) <|
  says_word (source0834 d) <|
  says_word (source0830 d) <|
  says_word (source0877 d) <|
  says_word (source0454 d) <|
  says_word (source0466 d) <|
  says_word (source0829 d) <|
  says_word (source0880 d) <|
  says_word (source0520 d) <|
  says_word (source0456 d) <|
  says_word (source0532 d) <|
  says_word (source0468 d) <|
  says_word (source0844 d) <|
  says_word (source0831 d) <|
  says_word (source0883 d) <| says_nil
/-- **The terms on the host 5 add up to the stored target.** -/
theorem sum_termLabels (d : ℝ) :
    ((otherFiveTerms.filter fun κ => κ.1 = 5).map fun κ => termLabels (hostPhotons κ.1)
        (hostDots κ.1) d κ.2).sum =
      targetOnHost hostLabels otherFiveTarget.coefficientsOf (fun _ => [1]) 5 d :=
  host_sum_blocks (B := otherFiveTarget) registers_ok (by norm_num) (t := 25) rfl rows_ok (e := 26)
      rfl
    sum.tested (m := 4) (by norm_num) sum_ok blocks_ok blocks_perm (sources_says d)
end

end QED.FourLoop.GroupV.OtherFive.Host5
