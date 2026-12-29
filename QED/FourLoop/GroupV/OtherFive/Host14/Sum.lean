/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.TraceLabels.HostSources
public import QED.FourLoop.GroupV.SetFive.Runs.Terms04
public import QED.FourLoop.GroupV.SetFour.Runs.Terms03
public import QED.FourLoop.GroupV.SetOne.Runs.Terms05
public import QED.FourLoop.GroupV.SetOne.Runs.Terms06
public import QED.FourLoop.GroupV.SetTwo.Runs.Terms05
public import QED.FourLoop.GroupV.SetTwo.Runs.Terms06
public import QED.FourLoop.GroupV.OtherFive.Host14.Program
public import QED.FourLoop.GroupV.OtherFiveSetsValue
public import QED.FourLoop.GroupV.TraceLabels.Places
public import QED.FourLoop.GroupV.OtherFive.Target

/-!
# The sum over the host 14

`blocks_perm`: the words are the terms on the host; `source..`: what each source stands for;
`sum_termLabels`: **the terms on the host 14 add up to the stored target**. Written by a program.
-/

@[expose] public section

open QED.DimReg QED.DimReg.GaussCert
open QED.FourLoop.LineTrace.PackedSound QED.FourLoop.LineTrace.PackedSound.Groups
open QED.FourLoop.GroupV QED.FourLoop.GroupV.TraceLabels
open QED.FourLoop.GroupV.Word hiding Point

namespace QED.FourLoop.GroupV.OtherFive.Host14
noncomputable section

/-- The words, then the products, those with the same long factor together. -/
noncomputable def blocks : List Block := [
  .word (bare 2 [0, 1, 2, 1, 3, 0, 3, 2] 1),
  .word (bare 2 [0, 2, 1, 1, 3, 0, 3, 2] 1),
  .word (bare 2 [0, 2, 1, 1, 3, 0, 3, 2] 7),
  .word (bare 2 [0, 2, 1, 1, 3, 3, 0, 2] 1),
  .word (bare 2 [0, 1, 2, 1, 3, 0, 3, 2] 2),
  .word (bare 2 [0, 2, 1, 1, 3, 0, 3, 2] 2),
  .word (bare 2 [0, 2, 1, 1, 3, 0, 3, 2] 6),
  .word (bare 2 [0, 2, 1, 1, 3, 3, 0, 2] 2),
  .word (bare 1 [0, 1, 2, 1, 3, 0, 3, 2] 4),
  .word (bare 2 [0, 2, 1, 1, 3, 0, 3, 2] 4),
  .word (bare 1 [0, 2, 1, 1, 3, 3, 0, 2] 4),
  .word (bare 2 [0, 1, 2, 1, 3, 0, 3, 2] 3),
  .word (bare 2 [0, 2, 1, 1, 3, 0, 3, 2] 3),
  .word (bare 2 [0, 2, 1, 1, 3, 0, 3, 2] 5),
  .word (bare 2 [0, 2, 1, 1, 3, 3, 0, 2] 3)]

/-- **These are the terms of the sets 1, 2, 4, 5 and 6 on the host 14.** -/
theorem blocks_perm : ((otherFiveTerms.filter fun κ => κ.1 = 14).map Prod.snd).Perm (blocks.flatMap
    Block.terms) := by
  decide +kernel

/-- The host has words only, no product. -/
noncomputable def small : List SmallFactor := []
theorem small_holds (d : ℝ) : ∀ s ∈ small, s.Holds (hostPhotons 14) (hostDots 14) d := holds_nil

/-- The shift and the factor of the word with the run `run0625`. -/
def note0625 : List (ℕ × List ℤ) := [(2742000650871781990664, [2])]
/-- What this source stands for. -/
theorem source0625 (d : ℝ) : factorOf d note0625 * labelValue d SetOne.Runs.run0625.r_9 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 14) (hostDots 14) d (bare 2 [0, 1, 2, 1, 3, 0,
        3, 2] 1)) :=
  word_source (SetOne.Runs.term0625 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0631`. -/
def note0631 : List (ℕ × List ℤ) := [(2742000650837489361160, [2])]
/-- What this source stands for. -/
theorem source0631 (d : ℝ) : factorOf d note0631 * labelValue d SetOne.Runs.run0631.r_4 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 14) (hostDots 14) d (bare 2 [0, 2, 1, 1, 3, 0,
        3, 2] 1)) :=
  word_source (SetOne.Runs.term0631 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0611`. -/
def note0611 : List (ℕ × List ℤ) := [(2742000650837489361160, [2])]
/-- What this source stands for. -/
theorem source0611 (d : ℝ) : factorOf d note0611 * labelValue d SetOne.Runs.run0611.r_4 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 14) (hostDots 14) d (bare 2 [0, 2, 1, 1, 3, 0,
        3, 2] 7)) :=
  word_source (SetOne.Runs.term0611 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0709`. -/
def note0709 : List (ℕ × List ℤ) := [(2742001213753083044104, [2])]
/-- What this source stands for. -/
theorem source0709 (d : ℝ) : factorOf d note0709 * labelValue d SetOne.Runs.run0709.r_4 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 14) (hostDots 14) d (bare 2 [0, 2, 1, 1, 3, 3,
        0, 2] 1)) :=
  word_source (SetOne.Runs.term0709 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0653`. -/
def note0653 : List (ℕ × List ℤ) := [(2742000650871781990664, [2])]
/-- What this source stands for. -/
theorem source0653 (d : ℝ) : factorOf d note0653 * labelValue d SetTwo.Runs.run0653.r_14 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 14) (hostDots 14) d (bare 2 [0, 1, 2, 1, 3, 0,
        3, 2] 2)) :=
  word_source (SetTwo.Runs.term0653 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0682`. -/
def note0682 : List (ℕ × List ℤ) := [(2742000650803129622792, [2])]
/-- What this source stands for. -/
theorem source0682 (d : ℝ) : factorOf d note0682 * labelValue d SetTwo.Runs.run0682.r_6 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 14) (hostDots 14) d (bare 2 [0, 2, 1, 1, 3, 0,
        3, 2] 2)) :=
  word_source (SetTwo.Runs.term0682 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0612`. -/
def note0612 : List (ℕ × List ℤ) := [(2742000650837489361160, [2])]
/-- What this source stands for. -/
theorem source0612 (d : ℝ) : factorOf d note0612 * labelValue d SetTwo.Runs.run0612.r_6 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 14) (hostDots 14) d (bare 2 [0, 2, 1, 1, 3, 0,
        3, 2] 6)) :=
  word_source (SetTwo.Runs.term0612 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0772`. -/
def note0772 : List (ℕ × List ℤ) := [(2742001213718723305736, [2])]
/-- What this source stands for. -/
theorem source0772 (d : ℝ) : factorOf d note0772 * labelValue d SetTwo.Runs.run0772.r_4 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 14) (hostDots 14) d (bare 2 [0, 2, 1, 1, 3, 3,
        0, 2] 2)) :=
  word_source (SetTwo.Runs.term0772 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0649`. -/
def note0649 : List (ℕ × List ℤ) := [(2742000650871781990664, [1])]
/-- What this source stands for. -/
theorem source0649 (d : ℝ) : factorOf d note0649 * labelValue d SetFour.Runs.run0649.r_12 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 14) (hostDots 14) d (bare 1 [0, 1, 2, 1, 3, 0,
        3, 2] 4)) :=
  word_source (SetFour.Runs.term0649 d) (by decide +kernel) (c := 1) (by norm_num)

/-- The shift and the factor of the word with the run `run0685`. -/
def note0685 : List (ℕ × List ℤ) := [(2742000650803129622792, [2])]
/-- What this source stands for. -/
theorem source0685 (d : ℝ) : factorOf d note0685 * labelValue d SetFour.Runs.run0685.r_6 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 14) (hostDots 14) d (bare 2 [0, 2, 1, 1, 3, 0,
        3, 2] 4)) :=
  word_source (SetFour.Runs.term0685 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0775`. -/
def note0775 : List (ℕ × List ℤ) := [(2742001213753083044104, [1])]
/-- What this source stands for. -/
theorem source0775 (d : ℝ) : factorOf d note0775 * labelValue d SetFour.Runs.run0775.r_4 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 14) (hostDots 14) d (bare 1 [0, 2, 1, 1, 3, 3,
        0, 2] 4)) :=
  word_source (SetFour.Runs.term0775 d) (by decide +kernel) (c := 1) (by norm_num)

/-- The shift and the factor of the word with the run `run0658`. -/
def note0658 : List (ℕ × List ℤ) := [(2742000650871781990664, [2])]
/-- What this source stands for. -/
theorem source0658 (d : ℝ) : factorOf d note0658 * labelValue d SetFive.Runs.run0658.r_17 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 14) (hostDots 14) d (bare 2 [0, 1, 2, 1, 3, 0,
        3, 2] 3)) :=
  word_source (SetFive.Runs.term0658 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0688`. -/
def note0688 : List (ℕ × List ℤ) := [(2742000650871849099528, [2])]
/-- What this source stands for. -/
theorem source0688 (d : ℝ) : factorOf d note0688 * labelValue d SetFive.Runs.run0688.r_11 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 14) (hostDots 14) d (bare 2 [0, 2, 1, 1, 3, 0,
        3, 2] 3)) :=
  word_source (SetFive.Runs.term0688 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0687`. -/
def note0687 : List (ℕ × List ℤ) := [(2742000650837489361160, [2])]
/-- What this source stands for. -/
theorem source0687 (d : ℝ) : factorOf d note0687 * labelValue d SetFive.Runs.run0687.r_7 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 14) (hostDots 14) d (bare 2 [0, 2, 1, 1, 3, 0,
        3, 2] 5)) :=
  word_source (SetFive.Runs.term0687 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0778`. -/
def note0778 : List (ℕ × List ℤ) := [(2742001213753083044104, [2])]
/-- What this source stands for. -/
theorem source0778 (d : ℝ) : factorOf d note0778 * labelValue d SetFive.Runs.run0778.r_6 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 14) (hostDots 14) d (bare 2 [0, 2, 1, 1, 3, 3,
        0, 2] 3)) :=
  word_source (SetFive.Runs.term0778 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The registers with their shifts and factors, in the order of the blocks. -/
noncomputable def sources : Sources :=
  (0, note0625) ::
  (1, note0631) ::
  (2, note0611) ::
  (3, note0709) ::
  (4, note0653) ::
  (5, note0682) ::
  (6, note0612) ::
  (7, note0772) ::
  (8, note0649) ::
  (9, note0685) ::
  (10, note0775) ::
  (11, note0658) ::
  (12, note0688) ::
  (13, note0687) ::
  (14, note0778) :: []
/-- The claims of the registers hold. -/
theorem registers_ok : ((List.range 15).all fun j => okReg 32768 (sum.table.reg j)) = true := by
  decide +kernel
/-- The stored target has the right form. -/
theorem rows_ok : QED.FourLoop.LineTrace.PackedTest.okRows 17 85014 places targetChunks14 = true :=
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
    (blocks.flatMap (Block.values (hostPhotons 14) (hostDots 14) d small)) :=
  says_word (source0625 d) <|
  says_word (source0631 d) <|
  says_word (source0611 d) <|
  says_word (source0709 d) <|
  says_word (source0653 d) <|
  says_word (source0682 d) <|
  says_word (source0612 d) <|
  says_word (source0772 d) <|
  says_word (source0649 d) <|
  says_word (source0685 d) <|
  says_word (source0775 d) <|
  says_word (source0658 d) <|
  says_word (source0688 d) <|
  says_word (source0687 d) <|
  says_word (source0778 d) <| says_nil
/-- **The terms on the host 14 add up to the stored target.** -/
theorem sum_termLabels (d : ℝ) :
    ((otherFiveTerms.filter fun κ => κ.1 = 14).map fun κ => termLabels (hostPhotons κ.1)
        (hostDots κ.1) d κ.2).sum =
      targetOnHost hostLabels otherFiveTarget.coefficientsOf (fun _ => [1]) 14 d :=
  host_sum_blocks (B := otherFiveTarget) registers_ok (by norm_num) (t := 15) rfl rows_ok (e := 16)
      rfl
    sum.tested (m := 4) (by norm_num) sum_ok blocks_ok blocks_perm (sources_says d)
end

end QED.FourLoop.GroupV.OtherFive.Host14
