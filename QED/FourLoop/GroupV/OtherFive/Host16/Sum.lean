/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.TraceLabels.HostSources
public import QED.FourLoop.GroupV.SetFive.Runs.Terms04
public import QED.FourLoop.GroupV.SetFive.Runs.Terms05
public import QED.FourLoop.GroupV.SetOne.Runs.Terms05
public import QED.FourLoop.GroupV.SetOne.Runs.Terms06
public import QED.FourLoop.GroupV.SetSix.Runs.Terms01
public import QED.FourLoop.GroupV.SetSix.Runs.Terms02
public import QED.FourLoop.GroupV.SetTwo.Runs.Terms05
public import QED.FourLoop.GroupV.SetTwo.Runs.Terms06
public import QED.FourLoop.GroupV.OtherFive.Host16.Program
public import QED.FourLoop.GroupV.OtherFiveSetsValue
public import QED.FourLoop.GroupV.TraceLabels.Places
public import QED.FourLoop.GroupV.OtherFive.Target

/-!
# The sum over the host 16

`blocks_perm`: the words are the terms on the host; `source..`: what each source stands for;
`sum_termLabels`: **the terms on the host 16 add up to the stored target**. Written by a program.
-/

@[expose] public section

open QED.DimReg QED.DimReg.GaussCert
open QED.FourLoop.LineTrace.PackedSound QED.FourLoop.LineTrace.PackedSound.Groups
open QED.FourLoop.GroupV QED.FourLoop.GroupV.TraceLabels
open QED.FourLoop.GroupV.Word hiding Point

namespace QED.FourLoop.GroupV.OtherFive.Host16
noncomputable section

/-- The words, then the products, those with the same long factor together. -/
noncomputable def blocks : List Block := [
  .word (bare 2 [0, 1, 2, 3, 2, 0, 3, 1] 1),
  .word (bare 2 [0, 1, 2, 3, 2, 0, 3, 1] 7),
  .word (bare 2 [0, 1, 2, 3, 2, 3, 0, 1] 1),
  .word (bare 2 [0, 1, 2, 3, 2, 0, 3, 1] 2),
  .word (bare 2 [0, 1, 2, 3, 2, 0, 3, 1] 6),
  .word (bare 2 [0, 1, 2, 3, 2, 3, 0, 1] 2),
  .word (bare 2 [0, 1, 2, 3, 2, 0, 3, 1] 3),
  .word (bare 2 [0, 1, 2, 3, 2, 0, 3, 1] 5),
  .word (bare 2 [0, 1, 2, 3, 2, 3, 0, 1] 3),
  .word (bare 2 [0, 1, 2, 3, 2, 0, 3, 1] 4),
  .word (bare 1 [0, 1, 2, 3, 2, 3, 0, 1] 4)]

/-- **These are the terms of the sets 1, 2, 4, 5 and 6 on the host 16.** -/
theorem blocks_perm : ((otherFiveTerms.filter fun κ => κ.1 = 16).map Prod.snd).Perm (blocks.flatMap
    Block.terms) := by
  decide +kernel

/-- The host has words only, no product. -/
noncomputable def small : List SmallFactor := []
theorem small_holds (d : ℝ) : ∀ s ∈ small, s.Holds (hostPhotons 16) (hostDots 16) d := holds_nil

/-- The shift and the factor of the word with the run `run0632`. -/
def note0632 : List (ℕ × List ℤ) := [(2742000650871781990664, [2])]
/-- What this source stands for. -/
theorem source0632 (d : ℝ) : factorOf d note0632 * labelValue d SetOne.Runs.run0632.r_12 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 16) (hostDots 16) d (bare 2 [0, 1, 2, 3, 2, 0,
        3, 1] 1)) :=
  word_source (SetOne.Runs.term0632 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0614`. -/
def note0614 : List (ℕ × List ℤ) := [(2742000650871781990664, [2])]
/-- What this source stands for. -/
theorem source0614 (d : ℝ) : factorOf d note0614 * labelValue d SetOne.Runs.run0614.r_9 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 16) (hostDots 16) d (bare 2 [0, 1, 2, 3, 2, 0,
        3, 1] 7)) :=
  word_source (SetOne.Runs.term0614 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0710`. -/
def note0710 : List (ℕ × List ℤ) := [(2742001213821701857544, [2])]
/-- What this source stands for. -/
theorem source0710 (d : ℝ) : factorOf d note0710 * labelValue d SetOne.Runs.run0710.r_4 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 16) (hostDots 16) d (bare 2 [0, 1, 2, 3, 2, 3,
        0, 1] 1)) :=
  word_source (SetOne.Runs.term0710 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0683`. -/
def note0683 : List (ℕ × List ℤ) := [(2742000650871781990664, [2])]
/-- What this source stands for. -/
theorem source0683 (d : ℝ) : factorOf d note0683 * labelValue d SetTwo.Runs.run0683.r_11 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 16) (hostDots 16) d (bare 2 [0, 1, 2, 3, 2, 0,
        3, 1] 2)) :=
  word_source (SetTwo.Runs.term0683 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0615`. -/
def note0615 : List (ℕ × List ℤ) := [(2742000650871781990664, [2])]
/-- What this source stands for. -/
theorem source0615 (d : ℝ) : factorOf d note0615 * labelValue d SetTwo.Runs.run0615.r_15 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 16) (hostDots 16) d (bare 2 [0, 1, 2, 3, 2, 0,
        3, 1] 6)) :=
  word_source (SetTwo.Runs.term0615 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0773`. -/
def note0773 : List (ℕ × List ℤ) := [(2742001213821668303112, [2])]
/-- What this source stands for. -/
theorem source0773 (d : ℝ) : factorOf d note0773 * labelValue d SetTwo.Runs.run0773.r_6 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 16) (hostDots 16) d (bare 2 [0, 1, 2, 3, 2, 3,
        0, 1] 2)) :=
  word_source (SetTwo.Runs.term0773 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0691`. -/
def note0691 : List (ℕ × List ℤ) := [(2742000650871781990664, [2])]
/-- What this source stands for. -/
theorem source0691 (d : ℝ) : factorOf d note0691 * labelValue d SetFive.Runs.run0691.r_16 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 16) (hostDots 16) d (bare 2 [0, 1, 2, 3, 2, 0,
        3, 1] 3)) :=
  word_source (SetFive.Runs.term0691 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0690`. -/
def note0690 : List (ℕ × List ℤ) := [(2742000650871781990664, [2])]
/-- What this source stands for. -/
theorem source0690 (d : ℝ) : factorOf d note0690 * labelValue d SetFive.Runs.run0690.r_16 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 16) (hostDots 16) d (bare 2 [0, 1, 2, 3, 2, 0,
        3, 1] 5)) :=
  word_source (SetFive.Runs.term0690 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0781`. -/
def note0781 : List (ℕ × List ℤ) := [(2742001213821735411976, [2])]
/-- What this source stands for. -/
theorem source0781 (d : ℝ) : factorOf d note0781 * labelValue d SetFive.Runs.run0781.r_9 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 16) (hostDots 16) d (bare 2 [0, 1, 2, 3, 2, 3,
        0, 1] 3)) :=
  word_source (SetFive.Runs.term0781 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0693`. -/
def note0693 : List (ℕ × List ℤ) := [(2742000650871781990664, [2])]
/-- What this source stands for. -/
theorem source0693 (d : ℝ) : factorOf d note0693 * labelValue d SetSix.Runs.run0693.r_16 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 16) (hostDots 16) d (bare 2 [0, 1, 2, 3, 2, 0,
        3, 1] 4)) :=
  word_source (SetSix.Runs.term0693 d) (by decide +kernel) (c := 2) (by norm_num)

/-- The shift and the factor of the word with the run `run0783`. -/
def note0783 : List (ℕ × List ℤ) := [(2742001213821735411976, [1])]
/-- What this source stands for. -/
theorem source0783 (d : ℝ) : factorOf d note0783 * labelValue d SetSix.Runs.run0783.r_11 = ((16 *
    (4 : ℕ) : ℚ) : ℝ) •
    ((nine⁻¹ : HostLabelsˣ) * termLabels (hostPhotons 16) (hostDots 16) d (bare 1 [0, 1, 2, 3, 2, 3,
        0, 1] 4)) :=
  word_source (SetSix.Runs.term0783 d) (by decide +kernel) (c := 1) (by norm_num)

/-- The registers with their shifts and factors, in the order of the blocks. -/
noncomputable def sources : Sources :=
  (0, note0632) ::
  (1, note0614) ::
  (2, note0710) ::
  (3, note0683) ::
  (4, note0615) ::
  (5, note0773) ::
  (6, note0691) ::
  (7, note0690) ::
  (8, note0781) ::
  (9, note0693) ::
  (10, note0783) :: []
/-- The claims of the registers hold. -/
theorem registers_ok : ((List.range 11).all fun j => okReg 65536 (sum.table.reg j)) = true := by
  decide +kernel
/-- The stored target has the right form. -/
theorem rows_ok : QED.FourLoop.LineTrace.PackedTest.okRows 17 99940 places targetChunks16 = true :=
    by decide +kernel
/-- The program adds the sources and subtracts the target. -/
theorem sum_ok : okHost (11 :: List.range 11) sum.parts 12
    (sources ++ [(11, [(0, [-((4 : ℕ) : ℤ)])])]) = true := by decide +kernel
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
  ok_word <| ok_nil
/-- What the sources stand for: a word, or a line of a long factor with the small products. -/
theorem sources_says (d : ℝ) : List.Forall₂ (Says d sum.table (16 * (4 : ℕ) : ℚ)) sources
    (blocks.flatMap (Block.values (hostPhotons 16) (hostDots 16) d small)) :=
  says_word (source0632 d) <|
  says_word (source0614 d) <|
  says_word (source0710 d) <|
  says_word (source0683 d) <|
  says_word (source0615 d) <|
  says_word (source0773 d) <|
  says_word (source0691 d) <|
  says_word (source0690 d) <|
  says_word (source0781 d) <|
  says_word (source0693 d) <|
  says_word (source0783 d) <| says_nil
/-- **The terms on the host 16 add up to the stored target.** -/
theorem sum_termLabels (d : ℝ) :
    ((otherFiveTerms.filter fun κ => κ.1 = 16).map fun κ => termLabels (hostPhotons κ.1)
        (hostDots κ.1) d κ.2).sum =
      targetOnHost hostLabels otherFiveTarget.coefficientsOf (fun _ => [1]) 16 d :=
  host_sum_blocks (B := otherFiveTarget) registers_ok (by norm_num) (t := 11) rfl rows_ok (e := 12)
      rfl
    sum.tested (m := 4) (by norm_num) sum_ok blocks_ok blocks_perm (sources_says d)
end

end QED.FourLoop.GroupV.OtherFive.Host16
