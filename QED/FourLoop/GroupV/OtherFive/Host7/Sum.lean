/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.TraceLabels.HostSources
public import QED.FourLoop.GroupV.SetFive.Runs.Terms01
public import QED.FourLoop.GroupV.SetFive.Runs.Terms02
public import QED.FourLoop.GroupV.SetFive.Runs.Terms03
public import QED.FourLoop.GroupV.SetFive.Runs.Terms05
public import QED.FourLoop.GroupV.SetFour.Runs.Terms02
public import QED.FourLoop.GroupV.SetFour.Runs.Terms03
public import QED.FourLoop.GroupV.SetOne.Runs.Terms03
public import QED.FourLoop.GroupV.SetOne.Runs.Terms04
public import QED.FourLoop.GroupV.SetOne.Runs.Terms07
public import QED.FourLoop.GroupV.SetTwo.Runs.Terms03
public import QED.FourLoop.GroupV.SetTwo.Runs.Terms04
public import QED.FourLoop.GroupV.SetTwo.Runs.Terms07
public import QED.FourLoop.GroupV.OtherFive.Host7.Program
public import QED.FourLoop.GroupV.OtherFiveSetsValue
public import QED.FourLoop.GroupV.TraceLabels.Places
public import QED.FourLoop.GroupV.OtherFive.Target

/-!
# The sum over the host 7

`blocks_perm`: the words are the terms on the host; `source..`: what each source stands for;
`sum_termLabels`: **the terms on the host 7 add up to the stored target**. Written by a program.
-/

@[expose] public section

open QED.DimReg QED.DimReg.GaussCert
open QED.FourLoop.LineTrace.PackedSound QED.FourLoop.LineTrace.PackedSound.Groups
open QED.FourLoop.GroupV QED.FourLoop.GroupV.TraceLabels
open QED.FourLoop.GroupV.Word hiding Point

namespace QED.FourLoop.GroupV.OtherFive.Host7
noncomputable section

/-- The words, then the products, those with the same long factor together. -/
noncomputable def blocks : List Block := [
  .word (bare 2 [0, 1, 2, 0, 3, 2, 3, 1] 1),
  .word (bare 2 [0, 1, 2, 0, 3, 2, 3, 1] 7),
  .word (bare 2 [0, 1, 2, 0, 3, 3, 2, 1] 1),
  .word (bare 2 [0, 1, 2, 0, 3, 3, 2, 1] 7),
  .word (bare 2 [1, 0, 2, 0, 3, 2, 3, 1] 1),
  .word (bare 2 [0, 1, 2, 0, 3, 2, 3, 1] 2),
  .word (bare 2 [0, 1, 2, 0, 3, 2, 3, 1] 6),
  .word (bare 2 [0, 1, 2, 0, 3, 3, 2, 1] 2),
  .word (bare 2 [0, 1, 2, 0, 3, 3, 2, 1] 6),
  .word (bare 2 [1, 0, 2, 0, 3, 2, 3, 1] 2),
  .word (bare 2 [0, 1, 2, 0, 3, 2, 3, 1] 4),
  .word (bare 2 [0, 1, 2, 0, 3, 3, 2, 1] 4),
  .word (bare 1 [1, 0, 2, 0, 3, 2, 3, 1] 4),
  .word (bare 2 [0, 1, 2, 0, 3, 2, 3, 1] 3),
  .word (bare 2 [0, 1, 2, 0, 3, 2, 3, 1] 5),
  .word (bare 2 [0, 1, 2, 0, 3, 3, 2, 1] 3),
  .word (bare 2 [0, 1, 2, 0, 3, 3, 2, 1] 5),
  .word (bare 2 [1, 0, 2, 0, 3, 2, 3, 1] 3)]

/-- **These are the terms of the sets 1, 2, 4, 5 and 6 on the host 7.** -/
theorem blocks_perm : ((otherFiveTerms.filter fun κ => κ.1 = 7).map Prod.snd).Perm (blocks.flatMap
    Block.terms) := by
  decide +kernel

/-- The host has words only, no product. -/
noncomputable def small : List SmallFactor := []
theorem small_holds (d : ℝ) : ∀ s ∈ small, s.Holds (hostPhotons 7) (hostDots 7) d := holds_nil

/-- The shift and the factor of the word with the run `run0492`. -/
def note0492 : List (ℕ × List ℤ) := [(2742000650871781990664, [2])]
/-- What this source stands for. -/
theorem source0492 (d : ℝ) : factorOf d note0492 * labelValue d SetOne.Runs.run0492.r_8 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 7) (hostDots 7) d (bare 2 [0, 1, 2, 0, 3, 2,
        3, 1] 1)) :=
  word_source (SetOne.Runs.term0492 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0476`. -/
def note0476 : List (ℕ × List ℤ) := [(2742000650871781990664, [2])]
/-- What this source stands for. -/
theorem source0476 (d : ℝ) : factorOf d note0476 * labelValue d SetOne.Runs.run0476.r_8 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 7) (hostDots 7) d (bare 2 [0, 1, 2, 0, 3, 2,
        3, 1] 7)) :=
  word_source (SetOne.Runs.term0476 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0493`. -/
def note0493 : List (ℕ × List ℤ) := [(2742001213787375673608, [2])]
/-- What this source stands for. -/
theorem source0493 (d : ℝ) : factorOf d note0493 * labelValue d SetOne.Runs.run0493.r_4 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 7) (hostDots 7) d (bare 2 [0, 1, 2, 0, 3, 3,
        2, 1] 1)) :=
  word_source (SetOne.Runs.term0493 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0479`. -/
def note0479 : List (ℕ × List ℤ) := [(2742001213787375673608, [2])]
/-- What this source stands for. -/
theorem source0479 (d : ℝ) : factorOf d note0479 * labelValue d SetOne.Runs.run0479.r_4 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 7) (hostDots 7) d (bare 2 [0, 1, 2, 0, 3, 3,
        2, 1] 7)) :=
  word_source (SetOne.Runs.term0479 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0791`. -/
def note0791 : List (ℕ × List ℤ) := [(2741982636473274605832, [2])]
/-- What this source stands for. -/
theorem source0791 (d : ℝ) : factorOf d note0791 * labelValue d SetOne.Runs.run0791.r_4 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 7) (hostDots 7) d (bare 2 [1, 0, 2, 0, 3, 2,
        3, 1] 1)) :=
  word_source (SetOne.Runs.term0791 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0536`. -/
def note0536 : List (ℕ × List ℤ) := [(2742000650871781990664, [2])]
/-- What this source stands for. -/
theorem source0536 (d : ℝ) : factorOf d note0536 * labelValue d SetTwo.Runs.run0536.r_11 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 7) (hostDots 7) d (bare 2 [0, 1, 2, 0, 3, 2,
        3, 1] 2)) :=
  word_source (SetTwo.Runs.term0536 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0477`. -/
def note0477 : List (ℕ × List ℤ) := [(2742000650871781990664, [2])]
/-- What this source stands for. -/
theorem source0477 (d : ℝ) : factorOf d note0477 * labelValue d SetTwo.Runs.run0477.r_15 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 7) (hostDots 7) d (bare 2 [0, 1, 2, 0, 3, 2,
        3, 1] 6)) :=
  word_source (SetTwo.Runs.term0477 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0537`. -/
def note0537 : List (ℕ × List ℤ) := [(2742001213787375673608, [2])]
/-- What this source stands for. -/
theorem source0537 (d : ℝ) : factorOf d note0537 * labelValue d SetTwo.Runs.run0537.r_6 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 7) (hostDots 7) d (bare 2 [0, 1, 2, 0, 3, 3,
        2, 1] 2)) :=
  word_source (SetTwo.Runs.term0537 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0482`. -/
def note0482 : List (ℕ × List ℤ) := [(2742001213753015935240, [2])]
/-- What this source stands for. -/
theorem source0482 (d : ℝ) : factorOf d note0482 * labelValue d SetTwo.Runs.run0482.r_6 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 7) (hostDots 7) d (bare 2 [0, 1, 2, 0, 3, 3,
        2, 1] 6)) :=
  word_source (SetTwo.Runs.term0482 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0833`. -/
def note0833 : List (ℕ × List ℤ) := [(2742000650871784087816, [2])]
/-- What this source stands for. -/
theorem source0833 (d : ℝ) : factorOf d note0833 * labelValue d SetTwo.Runs.run0833.r_8 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 7) (hostDots 7) d (bare 2 [1, 0, 2, 0, 3, 2,
        3, 1] 2)) :=
  word_source (SetTwo.Runs.term0833 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0478`. -/
def note0478 : List (ℕ × List ℤ) := [(2742000650871781990664, [2])]
/-- What this source stands for. -/
theorem source0478 (d : ℝ) : factorOf d note0478 * labelValue d SetFour.Runs.run0478.r_16 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 7) (hostDots 7) d (bare 2 [0, 1, 2, 0, 3, 2,
        3, 1] 4)) :=
  word_source (SetFour.Runs.term0478 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0481`. -/
def note0481 : List (ℕ × List ℤ) := [(2742001213753015935240, [2])]
/-- What this source stands for. -/
theorem source0481 (d : ℝ) : factorOf d note0481 * labelValue d SetFour.Runs.run0481.r_6 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 7) (hostDots 7) d (bare 2 [0, 1, 2, 0, 3, 3,
        2, 1] 4)) :=
  word_source (SetFour.Runs.term0481 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0826`. -/
def note0826 : List (ℕ × List ℤ) := [(2742000650871784087816, [1])]
/-- What this source stands for. -/
theorem source0826 (d : ℝ) : factorOf d note0826 * labelValue d SetFour.Runs.run0826.r_7 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 7) (hostDots 7) d (bare 1 [1, 0, 2, 0, 3, 2,
        3, 1] 4)) :=
  word_source (SetFour.Runs.term0826 d) (by decide +kernel) (c := 1) (by norm_num)

/-- The shift and the factor of the word with the run `run0544`. -/
def note0544 : List (ℕ × List ℤ) := [(2742000650871781990664, [2])]
/-- What this source stands for. -/
theorem source0544 (d : ℝ) : factorOf d note0544 * labelValue d SetFive.Runs.run0544.r_13 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 7) (hostDots 7) d (bare 2 [0, 1, 2, 0, 3, 2,
        3, 1] 3)) :=
  word_source (SetFive.Runs.term0544 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0480`. -/
def note0480 : List (ℕ × List ℤ) := [(2742000650871781990664, [2])]
/-- What this source stands for. -/
theorem source0480 (d : ℝ) : factorOf d note0480 * labelValue d SetFive.Runs.run0480.r_15 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 7) (hostDots 7) d (bare 2 [0, 1, 2, 0, 3, 2,
        3, 1] 5)) :=
  word_source (SetFive.Runs.term0480 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0547`. -/
def note0547 : List (ℕ × List ℤ) := [(2742001213787375673608, [2])]
/-- What this source stands for. -/
theorem source0547 (d : ℝ) : factorOf d note0547 * labelValue d SetFive.Runs.run0547.r_8 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 7) (hostDots 7) d (bare 2 [0, 1, 2, 0, 3, 3,
        2, 1] 3)) :=
  word_source (SetFive.Runs.term0547 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0483`. -/
def note0483 : List (ℕ × List ℤ) := [(2742001213821735411976, [2])]
/-- What this source stands for. -/
theorem source0483 (d : ℝ) : factorOf d note0483 * labelValue d SetFive.Runs.run0483.r_11 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 7) (hostDots 7) d (bare 2 [0, 1, 2, 0, 3, 3,
        2, 1] 5)) :=
  word_source (SetFive.Runs.term0483 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0841`. -/
def note0841 : List (ℕ × List ℤ) := [(2742000650871784087816, [2])]
/-- What this source stands for. -/
theorem source0841 (d : ℝ) : factorOf d note0841 * labelValue d SetFive.Runs.run0841.r_10 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 7) (hostDots 7) d (bare 2 [1, 0, 2, 0, 3, 2,
        3, 1] 3)) :=
  word_source (SetFive.Runs.term0841 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The registers with their shifts and factors, in the order of the blocks. -/
noncomputable def sources : Sources :=
  (0, note0492) ::
  (1, note0476) ::
  (2, note0493) ::
  (3, note0479) ::
  (4, note0791) ::
  (5, note0536) ::
  (6, note0477) ::
  (7, note0537) ::
  (8, note0482) ::
  (9, note0833) ::
  (10, note0478) ::
  (11, note0481) ::
  (12, note0826) ::
  (13, note0544) ::
  (14, note0480) ::
  (15, note0547) ::
  (16, note0483) ::
  (17, note0841) :: []
/-- The claims of the registers hold. -/
theorem registers_ok : ((List.range 18).all fun j => okReg 65536 (sum.table.reg j)) = true := by
  decide +kernel
/-- The stored target has the right form. -/
theorem rows_ok : QED.FourLoop.LineTrace.PackedTest.okRows 17 111939 places targetChunks7 = true :=
    by decide +kernel
/-- The program adds the sources and subtracts the target. -/
theorem sum_ok : okHost (18 :: List.range 18) sum.parts 19
    (sources ++ [(18, [(0, [-((4 : ℕ) : ℤ)])])]) = true := by decide +kernel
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
  ok_word <| ok_nil
/-- What the sources stand for: a word, or a line of a long factor with the small products. -/
theorem sources_says (d : ℝ) : List.Forall₂ (Says d sum.table (16 * (4 : ℕ) : ℚ)) sources
    (blocks.flatMap (Block.values (hostPhotons 7) (hostDots 7) d small)) :=
  says_word (source0492 d) <|
  says_word (source0476 d) <|
  says_word (source0493 d) <|
  says_word (source0479 d) <|
  says_word (source0791 d) <|
  says_word (source0536 d) <|
  says_word (source0477 d) <|
  says_word (source0537 d) <|
  says_word (source0482 d) <|
  says_word (source0833 d) <|
  says_word (source0478 d) <|
  says_word (source0481 d) <|
  says_word (source0826 d) <|
  says_word (source0544 d) <|
  says_word (source0480 d) <|
  says_word (source0547 d) <|
  says_word (source0483 d) <|
  says_word (source0841 d) <| says_nil
/-- **The terms on the host 7 add up to the stored target.** -/
theorem sum_termLabels (d : ℝ) :
    ((otherFiveTerms.filter fun κ => κ.1 = 7).map fun κ => termLabels (hostPhotons κ.1)
        (hostDots κ.1) d κ.2).sum =
      targetOnHost hostLabels otherFiveTarget.coefficientsOf (fun _ => [1]) 7 d :=
  host_sum_blocks (B := otherFiveTarget) registers_ok (by norm_num) (t := 18) rfl rows_ok (e := 19)
      rfl
    sum.tested (m := 4) (by norm_num) sum_ok blocks_ok blocks_perm (sources_says d)
end

end QED.FourLoop.GroupV.OtherFive.Host7
