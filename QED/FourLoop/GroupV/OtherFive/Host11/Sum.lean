/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.TraceLabels.HostSources
public import QED.FourLoop.GroupV.SetFive.Runs.Terms02
public import QED.FourLoop.GroupV.SetFive.Runs.Terms03
public import QED.FourLoop.GroupV.SetFive.Runs.Terms04
public import QED.FourLoop.GroupV.SetFive.Runs.Terms06
public import QED.FourLoop.GroupV.SetOne.Runs.Terms04
public import QED.FourLoop.GroupV.SetOne.Runs.Terms05
public import QED.FourLoop.GroupV.SetOne.Runs.Terms06
public import QED.FourLoop.GroupV.SetOne.Runs.Terms07
public import QED.FourLoop.GroupV.SetSix.Runs.Terms01
public import QED.FourLoop.GroupV.SetSix.Runs.Terms02
public import QED.FourLoop.GroupV.SetTwo.Runs.Terms04
public import QED.FourLoop.GroupV.SetTwo.Runs.Terms05
public import QED.FourLoop.GroupV.SetTwo.Runs.Terms06
public import QED.FourLoop.GroupV.SetTwo.Runs.Terms08
public import QED.FourLoop.GroupV.OtherFive.Host11.Program
public import QED.FourLoop.GroupV.OtherFiveSetsValue
public import QED.FourLoop.GroupV.TraceLabels.Places
public import QED.FourLoop.GroupV.OtherFive.Target

/-!
# The sum over the host 11

`blocks_perm`: the words are the terms on the host; `source..`: what each source stands for;
`sum_termLabels`: **the terms on the host 11 add up to the stored target**. Written by a program.
-/

@[expose] public section

open QED.DimReg QED.DimReg.GaussCert
open QED.FourLoop.LineTrace.PackedSound QED.FourLoop.LineTrace.PackedSound.Groups
open QED.FourLoop.GroupV QED.FourLoop.GroupV.TraceLabels
open QED.FourLoop.GroupV.Word hiding Point

namespace QED.FourLoop.GroupV.OtherFive.Host11
noncomputable section

/-- The words, then the products, those with the same long factor together. -/
noncomputable def blocks : List Block := [
  .word (bare 2 [0, 1, 2, 3, 0, 3, 1, 2] 1),
  .word (bare 2 [0, 1, 2, 3, 0, 3, 1, 2] 7),
  .word (bare 2 [2, 1, 0, 3, 0, 3, 1, 2] 1),
  .word (bare 2 [0, 1, 2, 3, 3, 0, 1, 2] 1),
  .word (bare 2 [0, 1, 2, 3, 0, 3, 1, 2] 2),
  .word (bare 2 [0, 1, 2, 3, 0, 3, 1, 2] 6),
  .word (bare 2 [2, 1, 0, 3, 0, 3, 1, 2] 2),
  .word (bare 2 [0, 1, 2, 3, 3, 0, 1, 2] 2),
  .word (bare 2 [0, 1, 2, 3, 0, 3, 1, 2] 3),
  .word (bare 2 [0, 1, 2, 3, 0, 3, 1, 2] 5),
  .word (bare 2 [2, 1, 0, 3, 0, 3, 1, 2] 3),
  .word (bare 2 [0, 1, 2, 3, 3, 0, 1, 2] 3),
  .word (bare 2 [0, 1, 2, 3, 0, 3, 1, 2] 4),
  .word (bare 1 [2, 1, 0, 3, 0, 3, 1, 2] 4),
  .word (bare 1 [0, 1, 2, 3, 3, 0, 1, 2] 4)]

/-- **These are the terms of the sets 1, 2, 4, 5 and 6 on the host 11.** -/
theorem blocks_perm : ((otherFiveTerms.filter fun κ => κ.1 = 11).map Prod.snd).Perm (blocks.flatMap
    Block.terms) := by
  decide +kernel

/-- The host has words only, no product. -/
noncomputable def small : List SmallFactor := []
theorem small_holds (d : ℝ) : ∀ s ∈ small, s.Holds (hostPhotons 11) (hostDots 11) d := holds_nil

/-- The shift and the factor of the word with the run `run0558`. -/
def note0558 : List (ℕ × List ℤ) := [(2742000650871781990664, [2])]
/-- What this source stands for. -/
theorem source0558 (d : ℝ) : factorOf d note0558 * labelValue d SetOne.Runs.run0558.r_13 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 11) (hostDots 11) d (bare 2 [0, 1, 2, 3, 0, 3,
        1, 2] 1)) :=
  word_source (SetOne.Runs.term0558 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0521`. -/
def note0521 : List (ℕ × List ℤ) := [(2742000650871781990664, [2])]
/-- What this source stands for. -/
theorem source0521 (d : ℝ) : factorOf d note0521 * labelValue d SetOne.Runs.run0521.r_11 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 11) (hostDots 11) d (bare 2 [0, 1, 2, 3, 0, 3,
        1, 2] 7)) :=
  word_source (SetOne.Runs.term0521 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0800`. -/
def note0800 : List (ℕ × List ℤ) := [(2741982354998365004040, [2])]
/-- What this source stands for. -/
theorem source0800 (d : ℝ) : factorOf d note0800 * labelValue d SetOne.Runs.run0800.r_4 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 11) (hostDots 11) d (bare 2 [2, 1, 0, 3, 0, 3,
        1, 2] 1)) :=
  word_source (SetOne.Runs.term0800 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0630`. -/
def note0630 : List (ℕ × List ℤ) := [(2742000668462894293256, [2])]
/-- What this source stands for. -/
theorem source0630 (d : ℝ) : factorOf d note0630 * labelValue d SetOne.Runs.run0630.r_6 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 11) (hostDots 11) d (bare 2 [0, 1, 2, 3, 3, 0,
        1, 2] 1)) :=
  word_source (SetOne.Runs.term0630 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0597`. -/
def note0597 : List (ℕ × List ℤ) := [(2742000650871781990664, [2])]
/-- What this source stands for. -/
theorem source0597 (d : ℝ) : factorOf d note0597 * labelValue d SetTwo.Runs.run0597.r_14 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 11) (hostDots 11) d (bare 2 [0, 1, 2, 3, 0, 3,
        1, 2] 2)) :=
  word_source (SetTwo.Runs.term0597 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0533`. -/
def note0533 : List (ℕ × List ℤ) := [(2742000650871781990664, [2])]
/-- What this source stands for. -/
theorem source0533 (d : ℝ) : factorOf d note0533 * labelValue d SetTwo.Runs.run0533.r_15 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 11) (hostDots 11) d (bare 2 [0, 1, 2, 3, 0, 3,
        1, 2] 6)) :=
  word_source (SetTwo.Runs.term0533 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0878`. -/
def note0878 : List (ℕ × List ℤ) := [(2742000087921897775368, [2])]
/-- What this source stands for. -/
theorem source0878 (d : ℝ) : factorOf d note0878 * labelValue d SetTwo.Runs.run0878.r_4 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 11) (hostDots 11) d (bare 2 [2, 1, 0, 3, 0, 3,
        1, 2] 2)) :=
  word_source (SetTwo.Runs.term0878 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0672`. -/
def note0672 : List (ℕ × List ℤ) := [(2742000668462894293256, [2])]
/-- What this source stands for. -/
theorem source0672 (d : ℝ) : factorOf d note0672 * labelValue d SetTwo.Runs.run0672.r_10 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 11) (hostDots 11) d (bare 2 [0, 1, 2, 3, 3, 0,
        1, 2] 2)) :=
  word_source (SetTwo.Runs.term0672 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0604`. -/
def note0604 : List (ℕ × List ℤ) := [(2742000650871781990664, [2])]
/-- What this source stands for. -/
theorem source0604 (d : ℝ) : factorOf d note0604 * labelValue d SetFive.Runs.run0604.r_14 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 11) (hostDots 11) d (bare 2 [0, 1, 2, 3, 0, 3,
        1, 2] 3)) :=
  word_source (SetFive.Runs.term0604 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0534`. -/
def note0534 : List (ℕ × List ℤ) := [(2742000650871781990664, [2])]
/-- What this source stands for. -/
theorem source0534 (d : ℝ) : factorOf d note0534 * labelValue d SetFive.Runs.run0534.r_20 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 11) (hostDots 11) d (bare 2 [0, 1, 2, 3, 0, 3,
        1, 2] 5)) :=
  word_source (SetFive.Runs.term0534 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0886`. -/
def note0886 : List (ℕ × List ℤ) := [(2742000650871851196680, [2])]
/-- What this source stands for. -/
theorem source0886 (d : ℝ) : factorOf d note0886 * labelValue d SetFive.Runs.run0886.r_6 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 11) (hostDots 11) d (bare 2 [2, 1, 0, 3, 0, 3,
        1, 2] 3)) :=
  word_source (SetFive.Runs.term0886 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0679`. -/
def note0679 : List (ℕ × List ℤ) := [(2742000668461820551432, [2])]
/-- What this source stands for. -/
theorem source0679 (d : ℝ) : factorOf d note0679 * labelValue d SetFive.Runs.run0679.r_8 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 11) (hostDots 11) d (bare 2 [0, 1, 2, 3, 3, 0,
        1, 2] 3)) :=
  word_source (SetFive.Runs.term0679 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0606`. -/
def note0606 : List (ℕ × List ℤ) := [(2742000650871781990664, [2])]
/-- What this source stands for. -/
theorem source0606 (d : ℝ) : factorOf d note0606 * labelValue d SetSix.Runs.run0606.r_21 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 11) (hostDots 11) d (bare 2 [0, 1, 2, 3, 0, 3,
        1, 2] 4)) :=
  word_source (SetSix.Runs.term0606 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0888`. -/
def note0888 : List (ℕ × List ℤ) := [(2742000650871851196680, [1])]
/-- What this source stands for. -/
theorem source0888 (d : ℝ) : factorOf d note0888 * labelValue d SetSix.Runs.run0888.r_9 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 11) (hostDots 11) d (bare 1 [2, 1, 0, 3, 0, 3,
        1, 2] 4)) :=
  word_source (SetSix.Runs.term0888 d) (by decide +kernel) (c := 1) (by norm_num)

/-- The shift and the factor of the word with the run `run0681`. -/
def note0681 : List (ℕ × List ℤ) := [(2742000668463968035080, [1])]
/-- What this source stands for. -/
theorem source0681 (d : ℝ) : factorOf d note0681 * labelValue d SetSix.Runs.run0681.r_13 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 11) (hostDots 11) d (bare 1 [0, 1, 2, 3, 3, 0,
        1, 2] 4)) :=
  word_source (SetSix.Runs.term0681 d) (by decide +kernel) (c := 1) (by norm_num)

/-- The registers with their shifts and factors, in the order of the blocks. -/
noncomputable def sources : Sources :=
  (0, note0558) ::
  (1, note0521) ::
  (2, note0800) ::
  (3, note0630) ::
  (4, note0597) ::
  (5, note0533) ::
  (6, note0878) ::
  (7, note0672) ::
  (8, note0604) ::
  (9, note0534) ::
  (10, note0886) ::
  (11, note0679) ::
  (12, note0606) ::
  (13, note0888) ::
  (14, note0681) :: []
/-- The claims of the registers hold. -/
theorem registers_ok : ((List.range 15).all fun j => okReg 65536 (sum.table.reg j)) = true := by
  decide +kernel
/-- The stored target has the right form. -/
theorem rows_ok : QED.FourLoop.LineTrace.PackedTest.okRows 18 144671 places targetChunks11 = true :=
    by decide +kernel
/-- The program adds the sources and subtracts the target. -/
theorem sum_ok : okHost (15 :: List.range 15) sum.parts 16
    (sources ++ [(15, [(0, [-((4 : ℕ) : ℤ)])])]) = true := by decide +kernel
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
  ok_word <| ok_nil
/-- What the sources stand for: a word, or a line of a long factor with the small products. -/
theorem sources_says (d : ℝ) : List.Forall₂ (Says d sum.table (16 * (4 : ℕ) : ℚ)) sources
    (blocks.flatMap (Block.values (hostPhotons 11) (hostDots 11) d small)) :=
  says_word (source0558 d) <|
  says_word (source0521 d) <|
  says_word (source0800 d) <|
  says_word (source0630 d) <|
  says_word (source0597 d) <|
  says_word (source0533 d) <|
  says_word (source0878 d) <|
  says_word (source0672 d) <|
  says_word (source0604 d) <|
  says_word (source0534 d) <|
  says_word (source0886 d) <|
  says_word (source0679 d) <|
  says_word (source0606 d) <|
  says_word (source0888 d) <|
  says_word (source0681 d) <| says_nil
/-- **The terms on the host 11 add up to the stored target.** -/
theorem sum_termLabels (d : ℝ) :
    ((otherFiveTerms.filter fun κ => κ.1 = 11).map fun κ => termLabels (hostPhotons κ.1)
        (hostDots κ.1) d κ.2).sum =
      targetOnHost hostLabels otherFiveTarget.coefficientsOf (fun _ => [1]) 11 d :=
  host_sum_blocks (B := otherFiveTarget) registers_ok (by norm_num) (t := 15) rfl rows_ok (e := 16)
      rfl
    sum.tested (m := 4) (by norm_num) sum_ok blocks_ok blocks_perm (sources_says d)
end

end QED.FourLoop.GroupV.OtherFive.Host11
